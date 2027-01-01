#include <stdint.h>

/* Knitting: each row's stitch is the xor of its two neighbours in the row
   below; stop at the first row whose pattern touches an edge of the scarf. */
uint64_t scarf_rows(uint64_t row)
{
    while ((row & 0x8000000000000001ull) == 0)
        row = (row << 1) ^ (row >> 1);
    return row;
}
