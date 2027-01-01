#include <stdint.h>

/* Cycling: sum over the way points of the height still missing to the top.
   The second loop stops at the index where the first one stopped. */
uint32_t climb_gap(const uint16_t *height, uint32_t n)
{
    uint32_t top = 0, gap = 0, i, j;
    for (i = 0; i < n; i++)
        if (height[i] > top)
            top = height[i];
    for (j = 0; j != i; j++)
        gap += top - height[j];
    return gap;
}
