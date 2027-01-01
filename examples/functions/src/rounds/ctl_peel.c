#include <stdint.h>

/* Control: peel set bits off the low end. */
uint32_t ctl_peel(uint32_t x)
{
    while (x & 1u)
        x >>= 1;
    return x;
}
