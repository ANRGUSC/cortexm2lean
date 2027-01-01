SECTIONS {
  . = 0x08000000; .text : { *(.text .text.*) } :text
  . = 0x20000000; .data : { *(.data .data.*) } :data
  .vault : { *(.vault) } :data
  .init_array : { KEEP(*(.init_array)) } :data
  .bss : { *(.bss .bss.*) } :data
  . = 0x50001000; .park (NOLOAD) : { *(.park) } :park
  /DISCARD/ : { *(.ARM.exidx* .ARM.extab* .comment .llvm_addrsig .note*) }
}
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); park PT_LOAD FLAGS(6); }
