/* Loops that wait for a counter in memory. The counter of the first one always meets its end. That of the others misses it for some
   inputs, and then the loop never ends: their contracts (waits.py) are false, and nothing may prove them. */
#include <stdint.h>
/* a word that is stepped by 1: always meets n */
uint32_t up_word(volatile uint32_t *t, volatile uint8_t *done, uint32_t n) {
  do { *t = *t + 1; if (*t == n) *done = 1; } while (*done == 0);
  return 5;
}
/* stepped by 2: misses an odd n */
uint32_t by_two(volatile uint8_t *t, volatile uint8_t *done, uint8_t n) {
  do { *t = *t + 2; if (*t == n) *done = 1; } while (*done == 0);
  return 5;
}
/* a second store to the counter in the same round: misses an even n */
uint32_t two_stores(volatile uint8_t *t, volatile uint8_t *done, uint8_t n) {
  do { *t = *t + 1; if (*t == n) *done = 1; *t = *t + 1; } while (*done == 0);
  return 5;
}
/* the end, in a region of its own, moves towards the counter: they pass each other when it starts at an even number */
uint32_t moving_end(volatile uint8_t *t, volatile uint8_t *done, volatile uint8_t *end) {
  do { *t = *t + 1; if (*t == *end) *done = 1; *end = *end - 1; } while (*done == 0);
  return 5;
}
