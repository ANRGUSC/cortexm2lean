/* Boats in a paint shop: a writable global and a loop over at most 20 planks, for the order of the attempts (tests/test_prove.py). */
unsigned char shade = 0x2c;
/* reads the start value of `shade`: true for the start data of the ELF only */
void paint_planks(unsigned char *plank, unsigned n) {
    unsigned char s = shade;
    for (unsigned i = 0; i < n; i++) plank[i] ^= s;
}
/* looks at `shade` and does not use it: true for any start data */
void sand_planks(unsigned char *plank, unsigned n) {
    (void)*(volatile unsigned char *)&shade;
    for (unsigned i = 0; i < n; i++) plank[i] ^= 0x11;
}
