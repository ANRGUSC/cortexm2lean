#include <stdint.h>

/* Tiling: cut the largest square off a w by h floor until a square is left. */
uint32_t tile_square(uint32_t w, uint32_t h)
{
    while (w != h) {
        if (w > h)
            w -= h;
        else
            h -= w;
    }
    return w;
}
