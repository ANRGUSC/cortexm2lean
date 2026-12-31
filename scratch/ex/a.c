/* Review of pull request 24: attack and control functions, written from scratch. Not for merging. */
#include <stdint.h>
/* count of leading zeros for a word below 8 */
__asm__(".syntax unified\n.thumb\n.section .text.tri,\"ax\",%progbits\n.p2align 2\n.thumb_func\n.type tri,%function\ntri:\n"
 " cmp r0,#4\n bhs 1f\n cmp r0,#2\n bhs 2f\n cmp r0,#1\n bhs 3f\n movs r0,#32\n bx lr\n1: movs r0,#29\n bx lr\n2: movs r0,#30\n bx lr\n3: movs r0,#31\n bx lr\n");
/* the same with a wrong count for zero */
__asm__(".section .text.triw,\"ax\",%progbits\n.p2align 2\n.thumb_func\n.type triw,%function\ntriw:\n"
 " cmp r0,#4\n bhs 1f\n cmp r0,#2\n bhs 2f\n movs r0,#31\n bx lr\n1: movs r0,#29\n bx lr\n2: movs r0,#30\n bx lr\n");
/* one result, but one path writes r1 */
__asm__(".section .text.scr1,\"ax\",%progbits\n.p2align 2\n.thumb_func\n.type scr1,%function\nscr1:\n"
 " cmp r0,#9\n bhs 1f\n movs r0,#5\n bx lr\n1: movs r1,#77\n movs r0,#5\n bx lr\n");
/* one result, but one path writes r4 without saving it */
__asm__(".section .text.scr4,\"ax\",%progbits\n.p2align 2\n.thumb_func\n.type scr4,%function\nscr4:\n"
 " cmp r0,#9\n bhs 1f\n movs r0,#5\n bx lr\n1: movs r4,#77\n movs r0,#5\n bx lr\n");
/* callers in assembly: keep the second argument in r1 / r4 over the call and return it */
#define CALLER(n, body) __asm__(".section .text." #n ",\"ax\",%progbits\n.p2align 2\n.globl " #n "\n.thumb_func\n.type " #n ",%function\n" #n ":\n" body);
CALLER(keep1, " push {r4,lr}\n bl scr1\n mov r0,r1\n pop {r4,pc}\n")
CALLER(keep4, " push {r4,lr}\n movs r4,r1\n bl scr4\n movs r0,r4\n pop {r4,pc}\n")
/* the caller branches on the flags that the routine left: set by the last movs (a count is never 0), so the branch is not taken */
extern uint32_t tri(uint32_t), triw(uint32_t);
uint32_t cnt_ok(uint32_t a, uint32_t b) { return tri(a & 7) + tri(b & 7); }
uint32_t cnt_bad(uint32_t a, uint32_t b) { return tri(a & 7) + tri(b & 7); }
uint32_t cntw_ok(uint32_t a, uint32_t b) { return triw(a & 7) + triw(b & 7); }
uint32_t cntw_bad(uint32_t a, uint32_t b) { return triw(a & 7) + triw(b & 7); }
/* a 64-bit result: the low word is the same on both paths, the high word is not */
__attribute__((noinline)) static uint64_t wide(uint32_t x) { uint32_t h = 3; if (x >= 100) h = x ^ 21; return ((uint64_t)h << 32) | 6; }
uint32_t high_ok(uint32_t x) { uint64_t v = wide(x); return (uint32_t)(v >> 32) + (uint32_t)v; }
uint32_t high_bad(uint32_t x) { uint64_t v = wide(x); return (uint32_t)(v >> 32) + (uint32_t)v; }
/* a leaf that writes memory on one path and returns one value */
__attribute__((noinline)) static uint32_t poke(uint32_t x, uint8_t *p) { if (x >= 50) p[1] = 9; return 2; }
uint32_t poke_ok(uint8_t *p, uint32_t x) { return poke(x, p) + 1; }
uint32_t poke_bad(uint8_t *p, uint32_t x) { return poke(x, p) + 1; }
/* a joined call inside loops: a literal count, and an unknown count */
uint32_t loop3_ok(uint32_t a) { uint32_t s = 0; for (uint32_t i = 0; i < 3; i++) { s += tri(a & 7); a >>= 3; __asm__ volatile("" : "+r"(s)); } return s; }
uint32_t loop3_bad(uint32_t a) { uint32_t s = 0; for (uint32_t i = 0; i < 3; i++) { s += tri(a & 7); a >>= 3; __asm__ volatile("" : "+r"(s)); } return s; }
uint32_t loopn_ok(uint32_t a, uint32_t n) { uint32_t s = 0; for (uint32_t i = 0; i != n; i++) s = tri((a ^ i) & 7); return s; }
uint32_t loopn_bad(uint32_t a, uint32_t n) { uint32_t s = 0; for (uint32_t i = 0; i != n; i++) s = tri((a ^ i) & 7); return s; }
