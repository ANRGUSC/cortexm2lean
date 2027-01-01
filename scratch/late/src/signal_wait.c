#include <stdint.h>

/* Traffic: cycle offset of a junction. Junction numbers step by 4; the low two
   bits would select a special program and are always 0 in a valid number. */
uint32_t signal_wait(uint32_t junction, uint32_t sec)
{
    switch (junction & 3u) {
    case 0:  return (junction >> 2) + 5u * sec;
    case 1:  return junction ^ (sec << 3);
    case 2:  return junction - sec * sec;
    default: return sec > 20u ? junction * sec : sec + 9u;
    }
}
