#include <stdint.h>

/* Car park: first of 59 bays whose sensor reads below the limit, else 59. */
uint32_t ctl_parking(const uint16_t *bay, uint32_t limit)
{
    for (uint32_t i = 0; i < 59u; i++)
        if (bay[i] < limit)
            return i;
    return 59;
}
