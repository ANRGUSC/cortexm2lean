cd scratch/ex
for p in armv7m:thumbv7m armv6m:thumbv6m; do T=${p#*:}-none-eabi; P=${p%:*}; for f in tile_square scarf_rows ball_drop echo_count pond_days ctl_peel ctl_coins; do clang -Os -ffreestanding -fno-builtin -ffunction-sections --target=$T -c $f.c -o /tmp/ex.o && ld.lld -static --gc-sections --build-id=none -T ../../bench/image.ld -e $f -u $f /tmp/ex.o -o $f-$P.elf; [ -n "$1" ] && llvm-objdump -d --no-show-raw-insn --triple=${T} $f-$P.elf | tail -n +6; done
cp tile_square-$P.elf wrong_tile_bound-$P.elf; cp pond_days-$P.elf wrong_pond_late-$P.elf; done
