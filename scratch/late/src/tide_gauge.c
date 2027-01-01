#include <stdint.h>

/* Tide gauge: one bit per hour; the low three bits are a fault number, 0 when
   the gauge is healthy. Healthy: hour + 1 if the hour's bit is set, else 0. */
uint32_t tide_gauge(uint32_t log, uint32_t hour)
{
    switch (log & 7u) {
    case 0:  return ((log >> hour) & 1u) ? hour + 1u : 0u;
    case 1:  return log + hour;
    case 2:  return log * hour;
    case 3:  return log ^ (hour << 5);
    case 4:  return hour * hour + 7u;
    case 5:  return (log >> 9) - hour;
    case 6:  return hour > 11u ? log : 77u;
    default: return ~log | hour;
    }
}
