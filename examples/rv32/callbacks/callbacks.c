// RV32 closed-set example. No global callback table or runtime setup.
typedef unsigned (*Reader)(const unsigned *);
typedef unsigned (*Transform)(const unsigned *, Reader);

__attribute__((section(".reader"), noinline))
unsigned read_word(const unsigned *p) {
    return *p;
}

__attribute__((section(".transform"), noinline))
unsigned increment(const unsigned *p, Reader read) {
    return read(p) + 1;
}

__attribute__((noinline))
unsigned dispatch(const unsigned *p, Reader read, Transform transform) {
    return transform(p, read);
}

unsigned run(const unsigned *p) {
    return dispatch(p, read_word, increment);
}
