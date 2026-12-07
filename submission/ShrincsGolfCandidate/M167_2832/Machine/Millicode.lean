import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Shared register save / restore millicode (`Millicode.lean`)

Frame layout shared by every routine that uses it: `ra` at `sp + 0`, `s0` at `sp + 8`, `s1` at `sp + 16`,
`s2..s11` at `sp + 24 .. sp + 96`.

* `CODE_msave` (14 insns): `sd s11,96(sp); ...; sd s0,8(sp); sd ra,0(sp); jalr x0,0(t0)`.
  A routine saving `ra, s0..s(n-1)` enters at index `12 - n` with `jal t0, ...` after its own `addi sp,sp,-F`.
* `CODE_mrest` (15 insns): `ld s11,96(sp); ...; ld ra,0(sp); add sp,sp,t0; ret`.
  A routine enters at index `12 - n` with `t0 = F` (`addi t0,zero,F; j ...`), returning to its caller.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Millicode

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000

def CODE_msave : List (BitVec 32) := [
  0x07b13023#32, 0x05a13c23#32, 0x05913823#32, 0x05813423#32, 0x05713023#32, 0x03613c23#32, 0x03513823#32,
  0x03413423#32, 0x03313023#32, 0x01213c23#32, 0x00913823#32, 0x00813423#32, 0x00113023#32, 0x00028067#32
]

def CODE_mrest : List (BitVec 32) := [
  0x06013d83#32, 0x05813d03#32, 0x05013c83#32, 0x04813c03#32, 0x04013b83#32, 0x03813b03#32, 0x03013a83#32,
  0x02813a03#32, 0x02013983#32, 0x01813903#32, 0x01013483#32, 0x00813403#32, 0x00013083#32, 0x00510133#32,
  0x00008067#32
]

/-- Register saved in frame slot `i` (`sp + 8 * i`). -/
def savedReg : Nat → Reg
  | 0 => .x1 | 1 => .x8 | 2 => .x9 | 3 => .x18 | 4 => .x19 | 5 => .x20 | 6 => .x21 | 7 => .x22
  | 8 => .x23 | 9 => .x24 | 10 => .x25 | 11 => .x26 | _ => .x27

theorem savedReg_ne_x0 (i : Nat) : savedReg i ≠ .x0 := by
  unfold savedReg; split <;> decide
theorem savedReg_ne_x2 (i : Nat) : savedReg i ≠ .x2 := by
  unfold savedReg; split <;> decide
theorem savedReg_ne_x5 (i : Nat) : savedReg i ≠ .x5 := by
  unfold savedReg; split <;> decide
theorem savedReg_inj {i j : Nat} (hi : i ≤ 12) (hj : j ≤ 12) (h : savedReg i = savedReg j) : i = j := by
  interval_cases i <;> interval_cases j <;> first | rfl | (simp [savedReg] at h)

private theorem msave_word (n : Nat) (hn : n ≤ 12) :
    ∃ w, CODE_msave[12 - n]? = some w ∧
      decodeInstruction w = some (.base (.SD .x2 (savedReg n) (BitVec.ofNat 12 (8 * n)))) := by
  interval_cases n <;> exact ⟨_, rfl, rfl⟩

private theorem mrest_word (n : Nat) (hn : n ≤ 12) :
    ∃ w, CODE_mrest[12 - n]? = some w ∧
      decodeInstruction w = some (.base (.LD (savedReg n) .x2 (BitVec.ofNat 12 (8 * n)))) := by
  interval_cases n <;> exact ⟨_, rfl, rfl⟩

private theorem sext_off (n : Nat) (hn : n ≤ 12) :
    signExtend12 (BitVec.ofNat 12 (8 * n)) = BitVec.ofNat 64 (8 * n) := by
  interval_cases n <;> rfl

private theorem slot_toNat (sp : Word) (n : Nat) (hsp : sp.toNat + 8 * n < 2 ^ 64) :
    (sp + BitVec.ofNat 64 (8 * n)).toNat = sp.toNat + 8 * n := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hsp]

private theorem slot_ne (sp : Word) (i j : Nat) (hij : i ≠ j) (hi : i ≤ 12) (hj : j ≤ 12)
    (hsp : sp.toNat + 96 < 2 ^ 64) :
    sp + BitVec.ofNat 64 (8 * i) ≠ sp + BitVec.ofNat 64 (8 * j) := by
  intro h; have := congrArg BitVec.toNat h
  rw [slot_toNat sp i (by omega), slot_toNat sp j (by omega)] at this; omega

private theorem pc_step (B : Word) (n : Nat) (hn : n < 12) :
    B + BitVec.ofNat 64 (4 * (12 - (n + 1))) + 4#64 = B + BitVec.ofNat 64 (4 * (12 - n)) := by
  rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
  congr 2; omega

private theorem Steps.of_sd' {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_ld' {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_jalr0 {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_add' {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.ADD rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADD rd rs1 rs2)) =
      some ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem slot_valid (sp : Word) (n : Nat) (hn : n ≤ 12) (h8 : sp.toNat % 8 = 0)
    (hhi : sp.toNat + 8 * n + 8 ≤ 0x1000000) :
    accessValid (sp + signExtend12 (BitVec.ofNat 12 (8 * n))) 8 = true := by
  rw [sext_off n hn]
  apply accessValid_of_nat
  · rw [slot_toNat sp n (by omega)]; unfold MEMORY_BYTES; omega
  · rw [slot_toNat sp n (by omega)]; omega

theorem Steps.of_jal_rd {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- Save `ra, s0 .. s(n-1)` into the frame at `sp` and return through `t0`. -/
theorem msave_spec {image : Image} {B : Word} (hcode : CodeAt image B CODE_msave) (sp : Word)
    (h8 : sp.toNat % 8 = 0) :
    ∀ (n : Nat) (_hn : n ≤ 12) (_hhi : sp.toNat + 8 * n + 8 ≤ 0x1000000) (s : MachineState),
      s.pc = B + BitVec.ofNat 64 (4 * (12 - n)) → s.getReg .x2 = sp →
      ∃ t : MachineState,
        Steps image s (n + 2) (n + 2) t ∧
        t.pc = s.getReg .x5 &&& ~~~1#64 ∧
        (∀ r, t.getReg r = s.getReg r) ∧
        (∀ i, i ≤ n → t.getMem (sp + BitVec.ofNat 64 (8 * i)) = s.getReg (savedReg i)) ∧
        (∀ a, (∀ i, i ≤ n → a ≠ sp + BitVec.ofNat 64 (8 * i)) → t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro _ hhi s hpc hsp
    obtain ⟨w, hw, hdw⟩ := msave_word 0 (by decide)
    have hf : fetch image s = some (.base (.SD .x2 (savedReg 0) (BitVec.ofNat 12 (8 * 0)))) := by
      rw [CodeAt.fetch_at hcode _ w hw s hpc, hdw]
    have hst := Steps.of_sd' hf (by rw [hsp]; exact slot_valid sp 0 (by decide) h8 hhi)
    set u := (s.setMem (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * 0))) (s.getReg (savedReg 0))).setPC
      (s.pc + 4#64) with hu
    have hupc : u.pc = B + BitVec.ofNat 64 (4 * 13) := by
      rw [hu]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hf2 : fetch image u = some (.base (.JALR .x0 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 13 0x00028067#32 rfl u hupc]; rfl
    have hst2 := Steps.of_jalr0 hf2
    have hureg : ∀ r, u.getReg r = s.getReg r := fun r => by
      rw [hu, MachineState.getReg_setPC]; rfl
    have haddr : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * 0)) = sp + BitVec.ofNat 64 (8 * 0) := by
      rw [hsp, sext_off 0 (by decide)]
    refine ⟨_, hst.trans hst2, by change u.getReg .x5 &&& ~~~1#64 = _; rw [hureg], fun r => by
        rw [MachineState.getReg_setPC, hureg], ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [MachineState.getMem_setPC, hu, MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_eq]
    · intro a ha
      rw [MachineState.getMem_setPC, hu, MachineState.getMem_setPC, haddr,
        MachineState.getMem_setMem_ne (ha 0 le_rfl)]
  | succ m ih =>
    intro hn hhi s hpc hsp
    obtain ⟨w, hw, hdw⟩ := msave_word (m + 1) hn
    have hf : fetch image s = some (.base (.SD .x2 (savedReg (m + 1)) (BitVec.ofNat 12 (8 * (m + 1))))) := by
      rw [CodeAt.fetch_at hcode _ w hw s hpc, hdw]
    have hst := Steps.of_sd' hf (by rw [hsp]; exact slot_valid sp (m + 1) hn h8 hhi)
    set u := (s.setMem (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * (m + 1)))) (s.getReg (savedReg (m + 1)))).setPC
      (s.pc + 4#64) with hu
    have haddr : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * (m + 1))) = sp + BitVec.ofNat 64 (8 * (m + 1)) := by
      rw [hsp, sext_off (m + 1) hn]
    have hupc : u.pc = B + BitVec.ofNat 64 (4 * (12 - m)) := by
      rw [hu]; change s.pc + 4#64 = _; rw [hpc]; exact pc_step B m (by omega)
    have hureg : ∀ r, u.getReg r = s.getReg r := fun r => by
      rw [hu, MachineState.getReg_setPC]; rfl
    obtain ⟨t, hstT, htpc, htreg, htmem, htout⟩ := ih (by omega) (by omega) u hupc (by rw [hureg, hsp])
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by omega) (by omega), by rw [htpc, hureg],
      fun r => by rw [htreg, hureg], ?_, ?_⟩
    · intro i hi
      by_cases him : i ≤ m
      · rw [htmem i him, hureg]
      · have hieq : i = m + 1 := by omega
        subst hieq
        rw [htout _ (fun j hj => slot_ne sp (m + 1) j (by omega) hn (by omega) (by omega)), hu,
          MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_eq]
    · intro a ha
      rw [htout a (fun j hj => ha j (by omega)), hu, MachineState.getMem_setPC, haddr,
        MachineState.getMem_setMem_ne (ha (m + 1) le_rfl)]

/-- Restore `ra, s0 .. s(n-1)` from the frame at `sp`, pop `t0` bytes, and return to the restored `ra`. -/
theorem mrest_spec {image : Image} {B : Word} (hcode : CodeAt image B CODE_mrest) (sp : Word)
    (h8 : sp.toNat % 8 = 0) :
    ∀ (n : Nat) (_hn : n ≤ 12) (_hhi : sp.toNat + 8 * n + 8 ≤ 0x1000000) (s : MachineState),
      s.pc = B + BitVec.ofNat 64 (4 * (12 - n)) → s.getReg .x2 = sp →
      ∃ t : MachineState,
        Steps image s (n + 3) (n + 3) t ∧
        t.pc = s.getMem sp &&& ~~~1#64 ∧
        t.getReg .x2 = sp + s.getReg .x5 ∧
        (∀ i, i ≤ n → t.getReg (savedReg i) = s.getMem (sp + BitVec.ofNat 64 (8 * i))) ∧
        (∀ r, r ≠ .x2 → (∀ i, i ≤ n → r ≠ savedReg i) → t.getReg r = s.getReg r) ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro _ hhi s hpc hsp
    obtain ⟨w, hw, hdw⟩ := mrest_word 0 (by decide)
    have hf : fetch image s = some (.base (.LD (savedReg 0) .x2 (BitVec.ofNat 12 (8 * 0)))) := by
      rw [CodeAt.fetch_at hcode _ w hw s hpc, hdw]
    have hst := Steps.of_ld' hf (by rw [hsp]; exact slot_valid sp 0 (by decide) h8 hhi)
    set u := (s.setReg (savedReg 0) (s.getMem (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * 0))))).setPC
      (s.pc + 4#64) with hu
    have haddr : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * 0)) = sp := by
      rw [hsp, sext_off 0 (by decide)]; simp
    have hupc : u.pc = B + BitVec.ofNat 64 (4 * 13) := by
      rw [hu]; change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
    have hf2 : fetch image u = some (.base (.ADD .x2 .x2 .x5)) := by
      rw [CodeAt.fetch_at hcode 13 0x00510133#32 rfl u hupc]; rfl
    have hst2 := Steps.of_add' hf2
    set v := (u.setReg .x2 (u.getReg .x2 + u.getReg .x5)).setPC (u.pc + 4#64) with hv
    have hvpc : v.pc = B + BitVec.ofNat 64 (4 * 14) := by
      rw [hv]; change u.pc + 4#64 = _; rw [hupc, BitVec.add_assoc]; rfl
    have hst3 := Steps.of_ret hcode 14 rfl v hvpc
    have hu_ne : ∀ r, r ≠ savedReg 0 → u.getReg r = s.getReg r := fun r hr => by
      rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hu_eq : u.getReg (savedReg 0) = s.getMem sp := by
      rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (savedReg_ne_x0 0), haddr]
    have hv_ne : ∀ r, r ≠ .x2 → v.getReg r = u.getReg r := fun r hr => by
      rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hv2 : v.getReg .x2 = sp + s.getReg .x5 := by
      rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu_ne .x2 (Ne.symm (savedReg_ne_x2 0)), hu_ne .x5 (Ne.symm (savedReg_ne_x5 0)), hsp]
    have hvmem : ∀ a, v.getMem a = s.getMem a := fun a => by
      rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg, hu, MachineState.getMem_setPC,
        MachineState.getMem_setReg]
    refine ⟨_, Steps.of_eq (hst.trans (hst2.trans hst3)) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _
      rw [hv_ne .x1 (by decide), show Reg.x1 = savedReg 0 from rfl, hu_eq]
    · rw [MachineState.getReg_setPC, hv2]
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [MachineState.getReg_setPC, hv_ne _ (savedReg_ne_x2 0), hu_eq]; simp
    · intro r hr2 hri
      rw [MachineState.getReg_setPC, hv_ne r hr2, hu_ne r (hri 0 le_rfl)]
    · intro a; rw [MachineState.getMem_setPC, hvmem]
  | succ m ih =>
    intro hn hhi s hpc hsp
    obtain ⟨w, hw, hdw⟩ := mrest_word (m + 1) hn
    have hf : fetch image s = some (.base (.LD (savedReg (m + 1)) .x2 (BitVec.ofNat 12 (8 * (m + 1))))) := by
      rw [CodeAt.fetch_at hcode _ w hw s hpc, hdw]
    have hst := Steps.of_ld' hf (by rw [hsp]; exact slot_valid sp (m + 1) hn h8 hhi)
    set u := (s.setReg (savedReg (m + 1)) (s.getMem (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * (m + 1)))))).setPC
      (s.pc + 4#64) with hu
    have haddr : s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (8 * (m + 1))) = sp + BitVec.ofNat 64 (8 * (m + 1)) := by
      rw [hsp, sext_off (m + 1) hn]
    have hupc : u.pc = B + BitVec.ofNat 64 (4 * (12 - m)) := by
      rw [hu]; change s.pc + 4#64 = _; rw [hpc]; exact pc_step B m (by omega)
    have hu_ne : ∀ r, r ≠ savedReg (m + 1) → u.getReg r = s.getReg r := fun r hr => by
      rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hu_eq : u.getReg (savedReg (m + 1)) = s.getMem (sp + BitVec.ofNat 64 (8 * (m + 1))) := by
      rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (savedReg_ne_x0 _), haddr]
    have humem : ∀ a, u.getMem a = s.getMem a := fun a => by
      rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
    obtain ⟨t, hstT, htpc, ht2, htreg, htoth, htmem⟩ :=
      ih (by omega) (by omega) u hupc (by rw [hu_ne .x2 (Ne.symm (savedReg_ne_x2 _)), hsp])
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by omega) (by omega), by rw [htpc, humem],
      by rw [ht2, hu_ne .x5 (Ne.symm (savedReg_ne_x5 _))], ?_, ?_, fun a => by rw [htmem, humem]⟩
    · intro i hi
      by_cases him : i ≤ m
      · rw [htreg i him, humem]
      · have hieq : i = m + 1 := by omega
        subst hieq
        rw [htoth _ (savedReg_ne_x2 _) (fun j hj h => by
              have := savedReg_inj hn (by omega) h; omega), hu_eq]
    · intro r hr2 hri
      rw [htoth r hr2 (fun j hj => hri j (by omega)), hu_ne r (hri (m + 1) le_rfl)]

private theorem Steps.of_addi' {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- Routine prologue `addi sp,sp,-F; jal t0, msave+4*(12-n)` at `code[k], code[k+1]`. -/
theorem mprologue_spec {image : Image} {base B : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (hsv : CodeAt image B CODE_msave)
    (k n : Nat) (hn : n ≤ 12) (w0 w1 : BitVec 32) (imm : BitVec 12) (off : BitVec 21)
    (hw0 : code[k]? = some w0) (hd0 : decodeInstruction w0 = some (.base (.ADDI .x2 .x2 imm)))
    (hw1 : code[k + 1]? = some w1) (hd1 : decodeInstruction w1 = some (.base (.JAL .x5 off)))
    (htgt : base + BitVec.ofNat 64 (4 * (k + 1)) + signExtend21 off = B + BitVec.ofNat 64 (4 * (12 - n)))
    (hret : (base + BitVec.ofNat 64 (4 * (k + 1)) + 4#64) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (k + 2)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k))
    (sp' : Word) (hsp' : s.getReg .x2 + signExtend12 imm = sp')
    (h8 : sp'.toNat % 8 = 0) (hhi : sp'.toNat + 8 * n + 8 ≤ 0x1000000) :
    ∃ t : MachineState,
      Steps image s (n + 4) (n + 4) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (k + 2)) ∧
      t.getReg .x2 = sp' ∧
      (∀ r, r ≠ .x2 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ i, i ≤ n → t.getMem (sp' + BitVec.ofNat 64 (8 * i)) = s.getReg (savedReg i)) ∧
      (∀ a, (∀ i, i ≤ n → a ≠ sp' + BitVec.ofNat 64 (8 * i)) → t.getMem a = s.getMem a) := by
  have hf0 : fetch image s = some (.base (.ADDI .x2 .x2 imm)) := by
    rw [CodeAt.fetch_at hcode k w0 hw0 s hpc, hd0]
  have hst0 := Steps.of_addi' hf0
  set u := (s.setReg .x2 (s.getReg .x2 + signExtend12 imm)).setPC (s.pc + 4#64) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hu]; change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2
  have hf1 : fetch image u = some (.base (.JAL .x5 off)) := by
    rw [CodeAt.fetch_at hcode (k + 1) w1 hw1 u hupc, hd1]
  have hst1 := Steps.of_jal_rd hf1
  set v := (u.setReg .x5 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hv
  have hv_reg : ∀ r, r ≠ .x5 → v.getReg r = u.getReg r := fun r hr => by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hu_reg : ∀ r, r ≠ .x2 → u.getReg r = s.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hv2 : v.getReg .x2 = sp' := by
    rw [hv_reg .x2 (by decide), hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsp']
  obtain ⟨t, hstS, htpc, htreg, htmem, htout⟩ :=
    msave_spec hsv sp' h8 n hn hhi v (by rw [hv]; change u.pc + signExtend21 off = _; rw [hupc, htgt]) hv2
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a => by
    rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg, hu, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  refine ⟨t, Steps.of_eq (hst0.trans (hst1.trans hstS)) (by omega) (by omega), ?_, by rw [htreg, hv2],
    fun r h2 h5 => by rw [htreg, hv_reg r h5, hu_reg r h2], fun i hi => by
      rw [htmem i hi, hv_reg _ (savedReg_ne_x5 i), hu_reg _ (savedReg_ne_x2 i)],
    fun a ha => by rw [htout a ha, hvm]⟩
  rw [htpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hupc, hret]

/-- Routine epilogue `addi t0,zero,F; j mrest+4*(12-n)` at `code[k], code[k+1]`. -/
theorem mepilogue_spec {image : Image} {base R : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (hrs : CodeAt image R CODE_mrest)
    (k n : Nat) (hn : n ≤ 12) (w0 w1 : BitVec 32) (imm : BitVec 12) (off : BitVec 21)
    (hw0 : code[k]? = some w0) (hd0 : decodeInstruction w0 = some (.base (.ADDI .x5 .x0 imm)))
    (hw1 : code[k + 1]? = some w1) (hd1 : decodeInstruction w1 = some (.base (.JAL .x0 off)))
    (htgt : base + BitVec.ofNat 64 (4 * (k + 1)) + signExtend21 off = R + BitVec.ofNat 64 (4 * (12 - n)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k))
    (sp' : Word) (hsp : s.getReg .x2 = sp')
    (h8 : sp'.toNat % 8 = 0) (hhi : sp'.toNat + 8 * n + 8 ≤ 0x1000000) :
    ∃ t : MachineState,
      Steps image s (n + 5) (n + 5) t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + signExtend12 imm ∧
      (∀ i, i ≤ n → t.getReg (savedReg i) = s.getMem (sp' + BitVec.ofNat 64 (8 * i))) ∧
      (∀ r, r ≠ .x2 → r ≠ .x5 → (∀ i, i ≤ n → r ≠ savedReg i) → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf0 : fetch image s = some (.base (.ADDI .x5 .x0 imm)) := by
    rw [CodeAt.fetch_at hcode k w0 hw0 s hpc, hd0]
  have hst0 := Steps.of_addi' hf0
  set u := (s.setReg .x5 (s.getReg .x0 + signExtend12 imm)).setPC (s.pc + 4#64) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hu]; change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2
  have hf1 : fetch image u = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode (k + 1) w1 hw1 u hupc, hd1]
  have hst1 := Steps.of_jal_rd hf1
  set v := (u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 off) with hv
  have hv_reg : ∀ r, v.getReg r = u.getReg r := fun r => by
    rw [hv, MachineState.getReg_setPC]; rfl
  have hu_reg : ∀ r, r ≠ .x5 → u.getReg r = s.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hu5 : u.getReg .x5 = signExtend12 imm := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    simp [MachineState.getReg]
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a => by
    rw [hv, MachineState.getMem_setPC]; change (u.setReg .x0 _).getMem a = _
    rw [MachineState.getMem_setReg, hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hstR, htpc, ht2, htsav, htoth, htmem⟩ :=
    mrest_spec hrs sp' h8 n hn hhi v (by rw [hv]; change u.pc + signExtend21 off = _; rw [hupc, htgt])
      (by rw [hv_reg, hu_reg .x2 (by decide), hsp])
  refine ⟨t, Steps.of_eq (hst0.trans (hst1.trans hstR)) (by omega) (by omega), by rw [htpc, hvm],
    by rw [ht2, hv_reg, hu5], fun i hi => by rw [htsav i hi, hvm],
    fun r h2 h5 hi => by rw [htoth r h2 hi, hv_reg, hu_reg r h5], fun a => by rw [htmem, hvm]⟩

end ShrincsGolfCandidate.M167_2832.Machine.Millicode
