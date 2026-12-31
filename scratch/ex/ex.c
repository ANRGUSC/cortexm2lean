typedef unsigned int u32; typedef unsigned long long u64;
struct water { u64 v; } __attribute__((packed));
/* A leaky tank: every minute one part in 32 of the water is lost and the pump adds its share. Pump until the mark is reached. */
u32 tank_fill(struct water *t, u32 pump) {
  u64 v = t->v;
  do v = v - (v >> 5) + ((u64)pump << 9); while ((u32)(v >> 32) < 900u);
  t->v = v;
  return (u32)(v >> 40);
}
/* Interest at 3 percent and a deposit every year, amounts in 1/2^32 crowns, until the goal of 1000 crowns is reached. */
u32 save_up(struct water *t, u32 deposit) {
  u64 b = t->v;
  do b = b + (b >> 32) * 128849019u + (((b & 0xffffffffu) * 128849019u) >> 32) + ((u64)deposit << 8); while ((u32)(b >> 32) < 1000u);
  t->v = b;
  return (u32)(b >> 40);
}
/* Two pendulums: the first takes three times its place and that of the second one, until they differ enough in the low half. */
struct two { u64 a, b; } __attribute__((packed));
u32 swing(struct two *t) {
  u64 a = t->a, b = t->b;
  do { u64 c = 3 * a + b; b = a; a = c; } while ((u32)(a ^ b) * 7u < 5000u);
  t->a = a; t->b = b;
  return (u32)(((u64)(u32)(a ^ b) * 7u) >> 32);
}
