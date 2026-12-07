pub struct Slot<T>(pub T);

impl<T> Slot<*mut T> {
    pub fn get_mut(self) -> *mut T {
        self.0
    }
}

impl<T> Slot<*const T> {
    pub fn get_const(self) -> *const T {
        self.0
    }
}

impl<T> Slot<*mut *const T> {
    pub fn get_nested(self) -> *mut *const T {
        self.0
    }
}

pub struct Pair<A, B>(pub A, pub B);

impl<A, B> Pair<*mut A, *const B> {
    pub fn first(self) -> *mut A {
        self.0
    }
}

pub mod sub {
    pub struct Inner<T>(pub T);

    impl<T> Inner<*mut T> {
        pub fn get(self) -> *mut T {
            self.0
        }
    }
}
