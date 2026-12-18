(cl:in-package :iffi)


;;; Darwin's `aligned_alloc' requires the alignment to be at least one word.
(defconstant minimum-allocation
  #+Darwin (ceiling (integer-length most-positive-fixnum) 8)
  #-Darwin 1)

(defun intricate-alloc (name &optional (count 1))
  (if-let ((intricate (find-intricate-record name)))
    (aligned-alloc (max (intricate-alignment name) minimum-allocation)
		   (max (* (intricate-size name) count) minimum-allocation))
    (aligned-alloc (max (cffi:foreign-type-size name) minimum-allocation)
		   (max (* (cffi:foreign-type-alignment name) count) minimum-allocation))))


(define-compiler-macro intricate-alloc (&whole whole name &optional (count 1))
  (if-let ((quoted (find-quoted name)))
    (if-let ((intricate (find-intricate-record quoted)))
      `(aligned-alloc (max (intricate-alignment ,name) minimum-allocation)
		      (max (* (intricate-size ,name) ,count) minimum-allocation))
      (if-let ((type-alignment (ignore-errors (cffi:foreign-type-alignment quoted)))
               (type-size (ignore-errors (cffi:foreign-type-size quoted))))
        `(aligned-alloc (max ,type-alignment minimum-allocation)
			(max (* ,type-size ,count) minimum-allocation))
        whole))
    whole))


(defmacro with-intricate-alloc (bindings &body body)
  (let* ((bindings (if (listp (first bindings))
                       bindings
                       (list bindings))))
    `(let (,@(loop for binding in bindings
                   collect (destructuring-bind (name type &optional count) binding
                             `(,name (intricate-alloc ',type ,@(when count `(,count)))))))
       (unwind-protect
            (progn ,@body)
         ,@(loop for name in (mapcar #'first bindings)
                 collect `(intricate-free ,name))))))


(defmacro with-intricate-allocs (bindings &body body)
  `(with-intricate-alloc ,bindings ,@body))


(declaim (inline intricate-free))
(defun intricate-free (ptr)
  (aligned-free ptr))


(define-compiler-macro intricate-free (ptr)
  `(aligned-free ,ptr))






;;;
;;; INSTANCE
;;;
(defun make-intricate-instance (name &rest args)
  (let* ((record (find-intricate-record name)))
    (unless record
      (error "Record with name ~A not found" name))
    (let ((ptr (intricate-alloc name)))
      (if-let ((ctor (constructor-of record)))
        (handler-case
            (apply (constructor-of record) `(:pointer ,name) ptr args)
          (serious-condition (condi) (intricate-free ptr) (error condi)))
        (error "Constructor not found for record ~A" name))
      ptr)))


(define-compiler-macro make-intricate-instance (&whole whole name &rest args)
  (let* ((quoted-name (find-quoted name))
         (record (find-intricate-record quoted-name))
         (ctor (and record (constructor-of record))))
    (when quoted-name
      (cond
        ((not record) (warn "Record with name ~A not found" quoted-name))
        ((not ctor) (warn "Constructor not found for record ~A" quoted-name))))
    (if ctor
        (with-gensyms (ptr)
          (let ((arg-bindings (mapcar (lambda (arg)
                                        (if (and (consp arg) (not (eq (car arg) 'quote)))
                                            (list :bind (gensym "ARG-") arg)
                                          (list :nobind arg)))
                                      args)))
            ;; Evaluate the argument expressions first, to prevent a leak
            ;; if one takes a nonlocal exit.
            `(let (,@(mapcar #'cdr (remove-if-not (lambda (b) (eq (car b) :bind))
                                                  arg-bindings))
                   (,ptr (intricate-alloc ',quoted-name)))
               (,ctor '(:pointer ,quoted-name) ,ptr
                      ,@(mapcar #'cadr arg-bindings))
               ,ptr)))
        whole)))


(defun destroy-intricate-instance (name instance)
  (let ((record (find-intricate-record name)))
    (unless record
      (error "Record with name ~A not found" name))
    (if-let ((dtor (destructor-of record)))
      ;; This used to signal an error if the class had no destructor, but trivial destructors
      ;; are omitted from wrapping in some cases involving templates; I've seen this in a few
      ;; instantiations of `std::optional' (but not all).
      (funcall dtor `(:pointer ,name) instance)))
  (intricate-free instance))


(define-compiler-macro destroy-intricate-instance (&whole whole name instance)
  (let* ((quoted-name (find-quoted name))
         (record (find-intricate-record quoted-name)))
    ;; This used to return `whole' if the record type had no destructor, but then we'd have
    ;; to do the record name lookup at runtime, only to discover the destructor was trivial.
    ;; So now, it returns `whole' only when it can't find the record type at all.
    (if record
	(let ((dtor (destructor-of record)))
	  (once-only (instance)
            `(progn
	       ,@(and dtor `((,dtor '(:pointer ,quoted-name) ,instance)))
	       (intricate-free ,instance))))
      whole)))


(defmacro with-intricate-instance ((var name &rest constructor-args) &body body)
  `(let ((,var (make-intricate-instance ',name ,@constructor-args)))
     (unwind-protect
          (progn ,@body)
       (destroy-intricate-instance ',name ,var))))


(defmacro with-intricate-instances ((&rest declarations) &body body)
  (labels ((expand-with-intricate-instances (declarations body)
             (if declarations
                 `((with-intricate-instance ,(first declarations)
                     ,@(expand-with-intricate-instances (rest declarations) body)))
                 `(,@body))))
    `(progn ,@(expand-with-intricate-instances declarations body))))


(defun initialize-intricate-instance (name ptr &rest args)
  "Initializes an instance of type `name' at `ptr' by calling a constructor.
Use very carefully -- the allocation at `ptr' must be large enough to hold
an instance of type `name'."
  (let* ((record (find-intricate-record name)))
    (unless record
      (error "Record with name ~A not found" name))
    (if-let ((ctor (constructor-of record)))
      (handler-case
          (apply (constructor-of record) `(:pointer ,name) ptr args)
        (serious-condition (condi) (intricate-free ptr) (error condi)))
      (error "Constructor not found for record ~A" name))
    ptr))

(define-compiler-macro initialize-intricate-instance (&whole whole name ptr &rest args)
  (let* ((quoted-name (find-quoted name))
         (record (find-intricate-record quoted-name))
         (ctor (and record (constructor-of record))))
    (when quoted-name
      (cond
        ((not record) (warn "Record with name ~A not found" quoted-name))
        ((not ctor) (warn "Constructor not found for record ~A" quoted-name))))
    (if ctor
        `(,ctor '(:pointer ,quoted-name) ,ptr ,@args)
        whole)))
