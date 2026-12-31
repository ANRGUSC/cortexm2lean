/* Reviewer's own functions for pull request 23. NOT FOR MERGING. */
#include <stdint.h>
/* A scratch buffer on the stack is filled up to an index that is not known; then two bytes are stored over and above the filled part.
   r4 to r6 are saved above the buffer and read back at the end. */
#define KEEP __asm__ volatile("" ::: "r4", "r5", "r6")
uint32_t stamp(uint32_t n, uint8_t v) {
  volatile uint8_t b[96];
  if (n > 96) return 0;
  KEEP;
  b[5] = 1;
  for (uint32_t i = 0; i < n; i++) b[i] = v;
  b[2] = 7; b[90] = 9;
  return b[5];
}
/* As stamp, but one store goes past the buffer, into the place of a saved register. */
uint32_t spill(uint32_t n, uint8_t v) {
  volatile uint8_t b[96];
  if (n > 96) return 0;
  KEEP;
  volatile uint8_t *q = b;
  __asm__ volatile("" : "+r"(q));
  b[5] = 1;
  for (uint32_t i = 0; i < n; i++) b[i] = v;
  b[2] = 7; q[96] = 9;
  return b[5];
}
/* As stamp, but the loop may store one byte too many, into the place of a saved register. */
uint32_t overrun(uint32_t n, uint8_t v) {
  volatile uint8_t b[96];
  if (n > 97) return 0;
  KEEP;
  volatile uint8_t *q = b;
  __asm__ volatile("" : "+r"(q));
  b[5] = 1;
  for (uint32_t i = 0; i < n; i++) q[i] = v;
  b[2] = 7; b[90] = 9;
  return b[5];
}
/* The same on a buffer of the caller: the byte at 2 lies over the filled part if n > 2, the one at 90 if n > 90. */
void band(volatile uint8_t *p, uint32_t n, uint8_t v) {
  for (uint32_t i = 0; i < n; i++) p[i] = v;
  p[2] = 7; p[90] = 9;
}
