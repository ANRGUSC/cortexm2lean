typedef unsigned int u32; typedef unsigned long long u64;
struct water { u64 v; } __attribute__((packed));
/* A leaky tank: every minute one part in 32 of the water is lost and the pump adds its share. Pump until the mark is reached. */
u32 tank_fill(struct water *t, u32 pump) {
  u64 v = t->v;
  do v = v - (v >> 5) + ((u64)pump << 9); while ((u32)(v >> 32) < 900u);
  t->v = v;
  return (u32)(v >> 40);
}
