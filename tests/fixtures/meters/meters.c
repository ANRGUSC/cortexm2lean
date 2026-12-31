/* Gauges in memory that a loop moves until they show a value. The first one always gets there. The others step over the value for some inputs, and
   then the loop never ends: their contracts (meters.py) are false, and nothing may prove them. */
#include <stdint.h>
/* The height of a lift in millimetres, a word: sinks one at a time to the floor asked for. Returns the height it reads at the end. */
uint32_t sink(volatile uint32_t *height, uint32_t floor) {
  do *height = *height - 1; while (*height != floor);
  return *height;
}
/* A climber takes two stairs at a time: an odd stair is stepped over. Returns the strides. */
uint32_t stairs(volatile uint8_t *stair, uint8_t goal) {
  uint32_t strides = 0;
  do { *stair = *stair + 2; strides++; } while (*stair != goal);
  return strides;
}
/* A leaky bucket: three cups in and one out, two stores in every round. An odd mark is never the level at the end of a round. */
uint32_t bucket(volatile uint8_t *cups, uint8_t mark) {
  uint32_t trips = 0;
  do { *cups = *cups + 3; *cups = *cups - 1; trips++; } while (*cups != mark);
  return trips;
}
/* Two candles, one burning three times as fast as the other: they are of one length only if the difference at the start is even. */
uint32_t candles(volatile uint8_t *thin, volatile uint8_t *thick) {
  do { *thin = *thin - 3; *thick = *thick - 1; } while (*thin != *thick);
  return *thin;
}
