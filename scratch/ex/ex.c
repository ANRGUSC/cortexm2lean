typedef unsigned int u32; typedef unsigned long long u64; typedef unsigned char u8;
/* A leaky tank: every minute one part in 32 of the water is lost and the pump adds its share. Pump until the mark is reached. */
u32 tank_fill(u32 *level, u32 pump) {
  u64 v = level[0] | (u64)level[1] << 32;
  do v = v - (v >> 5) + ((u64)pump << 9); while ((u32)(v >> 32) < 900u);
  level[0] = (u32)v; level[1] = (u32)(v >> 32);
  return (u32)(v >> 40);
}
