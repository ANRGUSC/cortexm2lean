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
/* Second set. A word of four single bytes is stored above the part that the loop fills (n up to 64), then bytes are stored on both sides of
   it, and the word is read as one. The loop's length is not known. */
#define WORD(name, LAST) uint32_t name(uint32_t n, uint8_t v) { \
  volatile uint8_t b[96] __attribute__((aligned(8))); \
  if (n > 64) return 0; \
  KEEP; \
  b[80] = 1; b[81] = 2; b[82] = 3; b[83] = v; \
  for (uint32_t i = 0; i < n; i++) b[i] = v; \
  b[2] = 7; b[90] = 9; LAST \
  return *(volatile uint32_t *)(b + 80); }
WORD(word, )
WORD(wover, b[81] = 5;)
/* No value is read back: only the saved registers. The loop may fill the whole buffer (keep) or one byte more (past). */
void keep(uint32_t n, uint8_t v) {
  volatile uint8_t b[96];
  if (n > 96) return;
  KEEP;
  for (uint32_t i = 0; i < n; i++) b[i] = v;
  b[2] = 7; b[90] = 9;
}
void past(uint32_t n, uint8_t v) {
  volatile uint8_t b[96];
  if (n > 97) return;
  KEEP;
  volatile uint8_t *q = b;
  __asm__ volatile("" : "+r"(q));
  for (uint32_t i = 0; i < n; i++) q[i] = v;
  b[2] = 7; b[90] = 9;
}
