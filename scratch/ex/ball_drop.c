#include <stdint.h>

/* Ball over a cliff edge: height h and upward speed v, both two's complement;
   return the speed at the first tick where the height is negative. */
uint32_t ball_drop(uint32_t h, uint32_t v)
{
    while ((h >> 31) == 0) {
        v -= 10u;
        h += v;
    }
    return v;
}
