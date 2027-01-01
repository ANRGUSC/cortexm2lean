#include <stdint.h>

/* Cave echo: loudness is scaled by gain/256 at each return; count the
   returns until the loudness is below the hearing floor. */
uint32_t echo_count(uint32_t loud, uint32_t gain, uint32_t floor_)
{
    uint32_t n = 0;
    while (loud >= floor_) {
        loud = (loud * gain) >> 8;
        n++;
    }
    return n;
}
