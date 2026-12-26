/* Memory layout of every cohort image: code and constants in flash, writable data in RAM. */
ENTRY(entry)
SECTIONS {
  . = 0x08000000;
  .text : { *(.text .text.*) } :text
  .rodata : { *(.rodata .rodata.*) } :text
  . = 0x20000000;
  .data : { *(.data .data.*) } :data
  .bss : { *(.bss .bss.*) *(COMMON) } :data
  /DISCARD/ : { *(.ARM.exidx .ARM.exidx.* .ARM.extab .ARM.extab.* .comment .llvm_addrsig .note .note.*) }
}
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }
