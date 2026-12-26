import CortexM.Machine.Aapcs
/-!
The stronger claim: the function meets its contract whatever its image's writable globals hold at the call.

`MeetsContract` starts with the values that the ELF gives to `.data` and `.bss`, so by itself it speaks about a first
call. `MeetsContractAnyData` drops that condition and keeps the rest word for word. A theorem of the first form about an
image with writable data is labelled `conditional`, one of the second form `unconditional`.
-/
namespace CortexM.Machine
open CC2Lean

/-- `Entry` without its last clause: writable data of the image can hold any bytes. -/
structure EntryAnyData (img : Image) (g : Signature) (i : In) (l : Layout) (s : State) : Prop where
  pc : s.pc = img.entry
  it : s.it = 0
  thread : s.sys.ipsr = 0
  sp : s.r 13 = l.sp
  lr : s.r 14 = l.ret + 1
  args : ∀ w ∈ place g.params i.scalars l.addrs 0, holds s l.sp w
  regions : ∀ x ∈ l.addrs.zip i.regions, bytesAt s.mem x.1 x.2

theorem entry_iff {img g i l s} : Entry img g i l s ↔
    EntryAnyData img g i l s ∧ ∀ c ∈ img.data, ∀ j < c.size, s.mem (c.base + BitVec.ofNat 32 j) = c.byte j :=
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, d, e, f, g⟩, h⟩, fun ⟨⟨a, b, c, d, e, f, g⟩, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- `MeetsContract` for every start value of the image's writable data. -/
def MeetsContractAnyData (img : Image) (g : Signature) (c : Contract) : Prop :=
  ∀ (i : In) (l : Layout) (s : State), c.pre i = true → Fits img g i l → EntryAnyData img g i l s →
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s'

theorem MeetsContractAnyData.meets {img g c} (h : MeetsContractAnyData img g c) : MeetsContract img g c :=
  fun i l s hp hf he => h i l s hp hf (entry_iff.1 he).1

/-- Without writable data the two claims are the same. -/
theorem MeetsContract.anyData {img g c} (hd : img.data = []) (h : MeetsContract img g c) : MeetsContractAnyData img g c :=
  fun i l s hp hf he => h i l s hp hf (entry_iff.2 ⟨he, by simp [hd]⟩)

end CortexM.Machine
