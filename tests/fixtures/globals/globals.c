/* Two functions with a writable global, for tests/test_prove.py. Built with
   clang -Os -ffreestanding -ffunction-sections --target=thumbv7m-none-eabi -c globals.c -o globals.o
   ld.lld -static --gc-sections --build-id=none -T bench/image.ld -e NAME -u NAME globals.o -o NAME.elf */
unsigned once = 5;
unsigned once_at_start(void) { unsigned r = once; once = 7; return r; }
unsigned writes_first(void) { *(volatile unsigned *)&once = 5; return *(volatile unsigned *)&once; }
