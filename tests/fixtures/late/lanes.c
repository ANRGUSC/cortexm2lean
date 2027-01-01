/* Two copies of one loop, chosen by a bit, so the ended paths are more than one unrolled loop. */
void lanes(unsigned char *row, unsigned n, unsigned tag) {
    unsigned m = n < 40 ? n : 40;
    if (tag & 1u) {
        for (unsigned i = 0; i < m; i++) row[i] = (unsigned char)(row[i] + 1);
    } else {
        for (unsigned i = 0; i < m; i++) row[i] = (unsigned char)(row[i] + 2);
    }
}
