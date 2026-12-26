#!/bin/sh
# clang/lld 18. The source is unchanged; -Dnaked= -isystem src/libc empties the attribute name because clang does not
# accept C statements in a naked function (a prologue on the valid reset stack is harmless).
# src/libc/inttypes.h is a one-line stand-in that includes the compiler's stdint.h.
set -e; cd "$(dirname "$0")"; mkdir -p build
clang-18 --target=thumbv7m-none-eabi -mfloat-abi=soft -Os -std=gnu11 -ffreestanding -ffunction-sections -fdata-sections -fno-common -fno-unwind-tables -fno-asynchronous-unwind-tables -Dnaked= -isystem src/libc -w -c src/main.c -o build/main.o
ld.lld-18 -Tsrc/link.ld --gc-sections --build-id=none -static build/main.o -o build/systick.elf
