import CortexM.Embedded.Tactic
import blinky.Image
/-!
The instructions of the image, printed by `tools/embedded/Listing.lean`. Each line says that these
bytes of flash decode to this instruction, and the kernel checks it.
-/
namespace Blinky
open CortexM.Machine

variable {p : Profile} {flash : Mem} (h : Holds flash image)

include h

theorem i1bc : instrAt (stm32f4 p flash) 0x080001bc#32 =
    some (Instr.addSp 0xfffffff8#32, 2#32) := by cases p <;> code h
theorem i1be : instrAt (stm32f4 p flash) 0x080001be#32 =
    some (Instr.ldr (Size.w) false 0 (Addr.lit 0x00000048#32), 2#32) := by cases p <;> code h
theorem i1c0 : instrAt (stm32f4 p flash) 0x080001c0#32 =
    some (Instr.ldr (Size.w) false 1 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1c2 : instrAt (stm32f4 p flash) 0x080001c2#32 =
    some (Instr.mov true 2 (Opnd.imm 0x00000002#32 none), 2#32) := by cases p <;> code h
theorem i1c4 : instrAt (stm32f4 p flash) 0x080001c4#32 =
    some (Instr.alu (Alu.orr) true 2 2 (Opnd.r 1), 2#32) := by cases p <;> code h
theorem i1c6 : instrAt (stm32f4 p flash) 0x080001c6#32 =
    some (Instr.str (Size.w) 2 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1c8 : instrAt (stm32f4 p flash) 0x080001c8#32 =
    some (Instr.mov true 0 (Opnd.imm 0x00000003#32 none), 2#32) := by cases p <;> code h
theorem i1ca : instrAt (stm32f4 p flash) 0x080001ca#32 =
    some (Instr.mov true 1 (Opnd.sh 0 (Sh.lsl) 14), 2#32) := by cases p <;> code h
theorem i1cc : instrAt (stm32f4 p flash) 0x080001cc#32 =
    some (Instr.ldr (Size.w) false 0 (Addr.lit 0x0000003c#32), 2#32) := by cases p <;> code h
theorem i1ce : instrAt (stm32f4 p flash) 0x080001ce#32 =
    some (Instr.ldr (Size.w) false 2 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1d0 : instrAt (stm32f4 p flash) 0x080001d0#32 =
    some (Instr.alu (Alu.bic) true 2 2 (Opnd.r 1), 2#32) := by cases p <;> code h
theorem i1d2 : instrAt (stm32f4 p flash) 0x080001d2#32 =
    some (Instr.str (Size.w) 2 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1d4 : instrAt (stm32f4 p flash) 0x080001d4#32 =
    some (Instr.mov true 1 (Opnd.imm 0x00000001#32 none), 2#32) := by cases p <;> code h
theorem i1d6 : instrAt (stm32f4 p flash) 0x080001d6#32 =
    some (Instr.mov true 2 (Opnd.sh 1 (Sh.lsl) 14), 2#32) := by cases p <;> code h
theorem i1d8 : instrAt (stm32f4 p flash) 0x080001d8#32 =
    some (Instr.ldr (Size.w) false 3 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1da : instrAt (stm32f4 p flash) 0x080001da#32 =
    some (Instr.alu (Alu.orr) true 3 3 (Opnd.r 2), 2#32) := by cases p <;> code h
theorem i1dc : instrAt (stm32f4 p flash) 0x080001dc#32 =
    some (Instr.str (Size.w) 3 (Addr.off 0 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1de : instrAt (stm32f4 p flash) 0x080001de#32 =
    some (Instr.ldr (Size.w) false 2 (Addr.lit 0x00000030#32), 2#32) := by cases p <;> code h
theorem i1e0 : instrAt (stm32f4 p flash) 0x080001e0#32 =
    some (Instr.mov true 3 (Opnd.imm 0x00000080#32 none), 2#32) := by cases p <;> code h
theorem i1e2 : instrAt (stm32f4 p flash) 0x080001e2#32 =
    some (Instr.str (Size.w) 3 (Addr.off 0 0x00000018#32), 2#32) := by cases p <;> code h
theorem i1e4 : instrAt (stm32f4 p flash) 0x080001e4#32 =
    some (Instr.str (Size.w) 2 (Addr.off 13 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1e6 : instrAt (stm32f4 p flash) 0x080001e6#32 =
    some (Instr.ldr (Size.w) false 3 (Addr.off 13 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1e8 : instrAt (stm32f4 p flash) 0x080001e8#32 =
    some (Instr.alu (Alu.sub) true 4 3 (Opnd.imm 0x00000001#32 none), 2#32) := by cases p <;> code h
theorem i1ea : instrAt (stm32f4 p flash) 0x080001ea#32 =
    some (Instr.str (Size.w) 4 (Addr.off 13 0x00000000#32), 2#32) := by cases p <;> code h
theorem i1ec : instrAt (stm32f4 p flash) 0x080001ec#32 =
    some (Instr.test (Alu.sub) 3 (Opnd.imm 0x00000000#32 none), 2#32) := by cases p <;> code h
theorem i1ee : instrAt (stm32f4 p flash) 0x080001ee#32 =
    some (Instr.b (Cond.eq) 0x00000002#32, 2#32) := by cases p <;> code h
theorem i1f0 : instrAt (stm32f4 p flash) 0x080001f0#32 =
    some (Instr.nop, 2#32) := by cases p <;> code h
theorem i1f2 : instrAt (stm32f4 p flash) 0x080001f2#32 =
    some (Instr.b (Cond.al) 0xfffffff0#32, 2#32) := by cases p <;> code h
theorem i1f4 : instrAt (stm32f4 p flash) 0x080001f4#32 =
    some (Instr.mov true 3 (Opnd.sh 1 (Sh.lsl) 23), 2#32) := by cases p <;> code h
theorem i1f6 : instrAt (stm32f4 p flash) 0x080001f6#32 =
    some (Instr.str (Size.w) 3 (Addr.off 0 0x00000018#32), 2#32) := by cases p <;> code h
theorem i1f8 : instrAt (stm32f4 p flash) 0x080001f8#32 =
    some (Instr.str (Size.w) 2 (Addr.off 13 0x00000004#32), 2#32) := by cases p <;> code h
theorem i1fa : instrAt (stm32f4 p flash) 0x080001fa#32 =
    some (Instr.ldr (Size.w) false 3 (Addr.off 13 0x00000004#32), 2#32) := by cases p <;> code h
theorem i1fc : instrAt (stm32f4 p flash) 0x080001fc#32 =
    some (Instr.alu (Alu.sub) true 4 3 (Opnd.imm 0x00000001#32 none), 2#32) := by cases p <;> code h
theorem i1fe : instrAt (stm32f4 p flash) 0x080001fe#32 =
    some (Instr.str (Size.w) 4 (Addr.off 13 0x00000004#32), 2#32) := by cases p <;> code h
theorem i200 : instrAt (stm32f4 p flash) 0x08000200#32 =
    some (Instr.test (Alu.sub) 3 (Opnd.imm 0x00000000#32 none), 2#32) := by cases p <;> code h
theorem i202 : instrAt (stm32f4 p flash) 0x08000202#32 =
    some (Instr.b (Cond.eq) 0xffffffda#32, 2#32) := by cases p <;> code h
theorem i204 : instrAt (stm32f4 p flash) 0x08000204#32 =
    some (Instr.nop, 2#32) := by cases p <;> code h
theorem i206 : instrAt (stm32f4 p flash) 0x08000206#32 =
    some (Instr.b (Cond.al) 0xfffffff0#32, 2#32) := by cases p <;> code h
theorem i214 : instrAt (stm32f4 p flash) 0x08000214#32 =
    some (Instr.stm 13 true true [7, 14], 2#32) := by cases p <;> code h
theorem i216 : instrAt (stm32f4 p flash) 0x08000216#32 =
    some (Instr.alu (Alu.add) false 7 13 (Opnd.imm 0x00000000#32 none), 2#32) := by cases p <;> code h
theorem i218 : instrAt (stm32f4 p flash) 0x08000218#32 =
    some (Instr.ldr (Size.w) false 0 (Addr.lit 0x00000020#32), 2#32) := by cases p <;> code h
theorem i21a : instrAt (stm32f4 p flash) 0x0800021a#32 =
    some (Instr.ldr (Size.w) false 1 (Addr.lit 0x00000024#32), 2#32) := by cases p <;> code h
theorem i21c : instrAt (stm32f4 p flash) 0x0800021c#32 =
    some (Instr.test (Alu.sub) 1 (Opnd.r 0), 2#32) := by cases p <;> code h
theorem i21e : instrAt (stm32f4 p flash) 0x0800021e#32 =
    some (Instr.b (Cond.cs) 0x00000004#32, 2#32) := by cases p <;> code h
theorem i220 : instrAt (stm32f4 p flash) 0x08000220#32 =
    some (Instr.mov true 2 (Opnd.imm 0x00000000#32 none), 2#32) := by cases p <;> code h
theorem i222 : instrAt (stm32f4 p flash) 0x08000222#32 =
    some (Instr.stm 1 true false [2], 2#32) := by cases p <;> code h
theorem i224 : instrAt (stm32f4 p flash) 0x08000224#32 =
    some (Instr.b (Cond.al) 0xfffffff4#32, 2#32) := by cases p <;> code h
theorem i226 : instrAt (stm32f4 p flash) 0x08000226#32 =
    some (Instr.ldr (Size.w) false 0 (Addr.lit 0x0000001c#32), 2#32) := by cases p <;> code h
theorem i228 : instrAt (stm32f4 p flash) 0x08000228#32 =
    some (Instr.ldr (Size.w) false 1 (Addr.lit 0x0000001c#32), 2#32) := by cases p <;> code h
theorem i22a : instrAt (stm32f4 p flash) 0x0800022a#32 =
    some (Instr.test (Alu.sub) 1 (Opnd.r 0), 2#32) := by cases p <;> code h
theorem i22c : instrAt (stm32f4 p flash) 0x0800022c#32 =
    some (Instr.b (Cond.cs) 0x00000008#32, 2#32) := by cases p <;> code h
theorem i22e : instrAt (stm32f4 p flash) 0x0800022e#32 =
    some (Instr.ldr (Size.w) false 2 (Addr.lit 0x0000001c#32), 2#32) := by cases p <;> code h
theorem i230 : instrAt (stm32f4 p flash) 0x08000230#32 =
    some (Instr.ldm 2 true false [3] false, 2#32) := by cases p <;> code h
theorem i232 : instrAt (stm32f4 p flash) 0x08000232#32 =
    some (Instr.stm 1 true false [3], 2#32) := by cases p <;> code h
theorem i234 : instrAt (stm32f4 p flash) 0x08000234#32 =
    some (Instr.test (Alu.sub) 1 (Opnd.r 0), 2#32) := by cases p <;> code h
theorem i236 : instrAt (stm32f4 p flash) 0x08000236#32 =
    some (Instr.b (Cond.cc) 0xfffffff6#32, 2#32) := by cases p <;> code h
theorem i238 : instrAt (stm32f4 p flash) 0x08000238#32 =
    some (Instr.bl 0xffffff80#32, 4#32) := by cases p <;> code h

end Blinky
