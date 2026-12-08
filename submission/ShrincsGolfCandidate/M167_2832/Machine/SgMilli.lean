import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` Shared Save/Restore Millicode for Sign Frames (`SgMilli.lean`)

One copy of the callee-save spill code, shared by the sign routines with contiguous frames
(`ra, s0 .. s_{k-2}` at `0, 8, .., 8 (k-1)` of the frame):

```
SAVE + 4 i (i = 0..12): sd R_i, (96 - 8 i)(sp)     R = [s11, s10, .., s1, s0, ra]
SAVE + 52:              jalr x0, 0(t0)
REST + 4 i (i = 0..12): ld R_i, (96 - 8 i)(sp)     REST = SAVE + 56
REST + 52:              add sp, sp, t0
REST + 56:              jalr x0, 0(ra)
```

A `k`-register frame of `N` bytes enters at slot `j = 13 - k`:
- prologue: `addi sp, sp, -N ; jal t0, SAVE + 4 j ; nop x (k - 1)`;
- epilogue: `addi t0, x0, N ; jal x0, REST + 4 j` (the following `k` words are dead `nop`s).

`milli_pro` and `milli_epi` give the effect of those words together with the shared code.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgMilli

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-- The shared save (`0..13`) and restore (`14..28`) code. -/
def CODE_milli : List (BitVec 32) := [
  0x07b13023#32, 0x05a13c23#32, 0x05913823#32, 0x05813423#32, 0x05713023#32, 0x03613c23#32, 0x03513823#32, 0x03413423#32,
  0x03313023#32, 0x01213c23#32, 0x00913823#32, 0x00813423#32, 0x00113023#32, 0x00028067#32,
  0x06013d83#32, 0x05813d03#32, 0x05013c83#32, 0x04813c03#32, 0x04013b83#32, 0x03813b03#32, 0x03013a83#32, 0x02813a03#32,
  0x02013983#32, 0x01813903#32, 0x01013483#32, 0x00813403#32, 0x00013083#32, 0x00510133#32, 0x00008067#32
]

/-- Register of millicode slot `i` (`0..12`): `s11, s10, .., s1, s0, ra`; its frame offset is `96 - 8 i`. -/
def milliRegs : List Reg := [.x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]
def milliReg (i : Nat) : Reg := milliRegs.getD i .x1

theorem milliReg_ne_x0 : ∀ i < 13, milliReg i ≠ .x0 := by decide
theorem milliReg_ne_x2 : ∀ i < 13, milliReg i ≠ .x2 := by decide
theorem milliReg_ne_x5 : ∀ i < 13, milliReg i ≠ .x5 := by decide
theorem milliReg_inj : ∀ i < 13, ∀ i' < 13, i ≠ i' → milliReg i ≠ milliReg i' := by decide

/-! ### Single-instruction steps -/

theorem getReg_setMem' (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem Steps.of_sd' {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_ld' {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LD rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LD rd rs1 off)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_addi' {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_add' {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.ADD rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADD rd rs1 rs2)) =
      some ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal' {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jr' {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-! ### Words of `CODE_milli` -/

theorem milli_sd_word : ∀ j < 13, ∃ w, CODE_milli[j]? = some w ∧
    decodeInstruction w = some (.base (.SD .x2 (milliReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
  intro j hj; interval_cases j <;> exact ⟨_, rfl, rfl⟩

theorem milli_ld_word : ∀ j < 13, ∃ w, CODE_milli[14 + j]? = some w ∧
    decodeInstruction w = some (.base (.LD (milliReg j) .x2 (BitVec.ofNat 12 (96 - 8 * j)))) := by
  intro j hj; interval_cases j <;> exact ⟨_, rfl, rfl⟩

theorem milli_sext : ∀ j < 13, signExtend12 (BitVec.ofNat 12 (96 - 8 * j)) = BitVec.ofNat 64 (96 - 8 * j) := by
  intro j hj; interval_cases j <;> rfl

theorem milli_slot_toNat (sp : Word) (c : Nat) (h : sp.toNat + c < 2 ^ 64) :
    (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem milli_slot_ne (sp : Word) (hsp : sp.toNat + 104 ≤ 2 ^ 64) {i i' : Nat} (hi : i < 13) (hi' : i' < 13)
    (hne : i ≠ i') : sp + BitVec.ofNat 64 (96 - 8 * i) ≠ sp + BitVec.ofNat 64 (96 - 8 * i') := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [milli_slot_toNat sp _ (by omega), milli_slot_toNat sp _ (by omega)] at h'
  omega

theorem milli_pc_next (M : Word) (j : Nat) :
    M + BitVec.ofNat 64 (4 * j) + 4#64 = M + BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### The save loop (`sd` slots `j..12`) -/

theorem milli_save_loop {image : Image} {M : Word} (hm : CodeAt image M CODE_milli) :
    ∀ n j, j + n = 13 → ∀ s : MachineState,
      s.pc = M + BitVec.ofNat 64 (4 * j) →
      (s.getReg .x2).toNat % 8 = 0 → (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES →
      ∃ t, Steps image s n n t ∧
        t.pc = M + BitVec.ofNat 64 (4 * 13) ∧
        (∀ r, t.getReg r = s.getReg r) ∧
        (∀ i, j ≤ i → i < 13 →
          t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i)) ∧
        (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) →
          t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro n
  induction n with
  | zero =>
    intro j hj s hpc _ _
    have hj13 : j = 13 := by omega
    subst hj13
    exact ⟨s, Steps.refl _, hpc, fun _ => rfl, fun i hi hi' => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro j hj s hpc hal hhi
    have hj13 : j < 13 := by omega
    obtain ⟨w, hw, hdec⟩ := milli_sd_word j hj13
    have hf : fetch image s = some (.base (.SD .x2 (milliReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
      rw [CodeAt.fetch_at hm j w hw s hpc, hdec]
    have hse := milli_sext j hj13
    have haddr : (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)).toNat = (s.getReg .x2).toNat + (96 - 8 * j) :=
      milli_slot_toNat _ _ (by omega)
    have hv : accessValid (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * j))) 8 = true := by
      rw [hse]; exact accessValid_of_nat _ 8 (by rw [haddr]; omega) (by rw [haddr]; omega)
    have hst1 := Steps.of_sd' hf hv
    rw [hse] at hst1
    set s1 := (s.setMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)) (s.getReg (milliReg j))).setPC
      (s.pc + 4#64) with hs1
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => by
      rw [hs1, MachineState.getReg_setPC, getReg_setMem']
    have hs1pc : s1.pc = M + BitVec.ofNat 64 (4 * (j + 1)) := by
      change s.pc + 4#64 = _; rw [hpc, milli_pc_next]
    obtain ⟨t, hst, htpc, hreg, hslot, hmem⟩ :=
      ih (j + 1) (by omega) s1 hs1pc (by rw [hs1r]; exact hal) (by rw [hs1r]; exact hhi)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc,
      fun r => (hreg r).trans (hs1r r), ?_, ?_⟩
    · intro i hi hi'
      rcases Nat.eq_or_lt_of_le hi with hij | hij
      · subst hij
        rw [hmem _ (fun i' hi1 hi2 => by
            rw [hs1r]; exact milli_slot_ne _ (by omega) hj13 hi2 (by omega))]
        rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
      · have := hslot i hij hi'
        rw [hs1r, hs1r] at this; exact this
    · intro a ha
      rw [hmem a (fun i hi hi' => by rw [hs1r]; exact ha i (by omega) hi'), hs1,
        MachineState.getMem_setPC, MachineState.getMem_setMem_ne (ha j le_rfl hj13)]

/-! ### The restore loop (`ld` slots `j..12`) -/

theorem milli_rest_loop {image : Image} {M : Word} (hm : CodeAt image M CODE_milli) :
    ∀ n j, j + n = 13 → ∀ s : MachineState,
      s.pc = M + BitVec.ofNat 64 (4 * (14 + j)) →
      (s.getReg .x2).toNat % 8 = 0 → (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES →
      ∃ t, Steps image s n n t ∧
        t.pc = M + BitVec.ofNat 64 (4 * 27) ∧
        (∀ i, j ≤ i → i < 13 →
          t.getReg (milliReg i) = s.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) ∧
        (∀ r, (∀ i, j ≤ i → i < 13 → r ≠ milliReg i) → t.getReg r = s.getReg r) ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro n
  induction n with
  | zero =>
    intro j hj s hpc _ _
    have hj13 : j = 13 := by omega
    subst hj13
    exact ⟨s, Steps.refl _, hpc, fun i hi hi' => by omega, fun _ _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    intro j hj s hpc hal hhi
    have hj13 : j < 13 := by omega
    obtain ⟨w, hw, hdec⟩ := milli_ld_word j hj13
    have hf : fetch image s = some (.base (.LD (milliReg j) .x2 (BitVec.ofNat 12 (96 - 8 * j)))) := by
      rw [CodeAt.fetch_at hm (14 + j) w hw s hpc, hdec]
    have hse := milli_sext j hj13
    have haddr : (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)).toNat = (s.getReg .x2).toNat + (96 - 8 * j) :=
      milli_slot_toNat _ _ (by omega)
    have hv : accessValid (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * j))) 8 = true := by
      rw [hse]; exact accessValid_of_nat _ 8 (by rw [haddr]; omega) (by rw [haddr]; omega)
    have hst1 := Steps.of_ld' hf hv
    rw [hse] at hst1
    set s1 := (s.setReg (milliReg j) (s.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)))).setPC
      (s.pc + 4#64) with hs1
    have hs1ne : ∀ r, r ≠ milliReg j → s1.getReg r = s.getReg r := fun r hr => by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hs1sp : s1.getReg .x2 = s.getReg .x2 := hs1ne .x2 (Ne.symm (milliReg_ne_x2 j hj13))
    have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
      rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs1pc : s1.pc = M + BitVec.ofNat 64 (4 * (14 + (j + 1))) := by
      change s.pc + 4#64 = _; rw [hpc, milli_pc_next, Nat.add_assoc]
    obtain ⟨t, hst, htpc, hld, hpres, hmem⟩ :=
      ih (j + 1) (by omega) s1 hs1pc (by rw [hs1sp]; exact hal) (by rw [hs1sp]; exact hhi)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ?_, ?_,
      fun a => (hmem a).trans (hs1m a)⟩
    · intro i hi hi'
      rcases Nat.eq_or_lt_of_le hi with hij | hij
      · subst hij
        rw [hpres _ (fun i' hi1 hi2 => milliReg_inj j hj13 i' hi2 (by omega)), hs1,
          MachineState.getReg_setPC, MachineState.getReg_setReg_eq (milliReg_ne_x0 j hj13)]
      · rw [hld i hij hi', hs1sp, hs1m]
    · intro r hr
      rw [hpres r (fun i hi hi' => hr i (by omega) hi'), hs1ne r (hr j le_rfl hj13)]

/-! ### Full save / restore from entry slot `j` -/

theorem milli_save_spec {image : Image} {M : Word} (hm : CodeAt image M CODE_milli)
    (j : Nat) (hj : j ≤ 12) (s : MachineState)
    (hpc : s.pc = M + BitVec.ofNat 64 (4 * j))
    (hal : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (14 - j) (14 - j) t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 →
        t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) →
        t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, htpc, hreg, hslot, hmem⟩ := milli_save_loop hm (13 - j) j (by omega) s hpc hal hhi
  have hf : fetch image t = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [CodeAt.fetch_at hm 13 0x00028067#32 rfl t htpc]; rfl
  have hjr := Steps.of_jr' hf
  refine ⟨_, Steps.of_eq (hst.trans hjr) (by omega) (by omega), ?_, fun r => ?_, fun i hi hi' => ?_, fun a ha => ?_⟩
  · show t.getReg .x5 &&& ~~~1#64 = _; rw [hreg]
  · rw [MachineState.getReg_setPC, hreg]
  · rw [MachineState.getMem_setPC]; exact hslot i hi hi'
  · rw [MachineState.getMem_setPC]; exact hmem a ha

theorem milli_rest_spec {image : Image} {M : Word} (hm : CodeAt image M CODE_milli)
    (j : Nat) (hj : j ≤ 12) (s : MachineState)
    (hpc : s.pc = M + BitVec.ofNat 64 (4 * (14 + j)))
    (hal : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (15 - j) (15 - j) t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x2 = s.getReg .x2 + s.getReg .x5 ∧
      (∀ i, j ≤ i → i < 13 →
        t.getReg (milliReg i) = s.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) ∧
      (∀ r, r ≠ .x2 → (∀ i, j ≤ i → i < 13 → r ≠ milliReg i) → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, htpc, hld, hpres, hmem⟩ := milli_rest_loop hm (13 - j) j (by omega) s hpc hal hhi
  have ht2 : t.getReg .x2 = s.getReg .x2 := hpres .x2 (fun i _ hi' => Ne.symm (milliReg_ne_x2 i hi'))
  have ht5 : t.getReg .x5 = s.getReg .x5 := hpres .x5 (fun i _ hi' => Ne.symm (milliReg_ne_x5 i hi'))
  have hf1 : fetch image t = some (.base (.ADD .x2 .x2 .x5)) := by
    rw [CodeAt.fetch_at hm 27 0x00510133#32 rfl t htpc]; rfl
  have hst2 := Steps.of_add' hf1
  set u := (t.setReg .x2 (t.getReg .x2 + t.getReg .x5)).setPC (t.pc + 4#64) with hu
  have hupc : u.pc = M + BitVec.ofNat 64 (4 * 28) := by
    change t.pc + 4#64 = _; rw [htpc, milli_pc_next]
  have hf2 : fetch image u = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hm 28 0x00008067#32 rfl u hupc]; rfl
  have hst3 := Steps.of_jr' hf2
  have hune : ∀ r, r ≠ .x2 → u.getReg r = t.getReg r := fun r hr => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hra : t.getReg .x1 = s.getMem (s.getReg .x2) := by
    have h := hld 12 hj (by decide)
    rw [show (96 - 8 * 12 : Nat) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show milliReg 12 = .x1 from rfl] at h
    exact h
  refine ⟨_, Steps.of_eq ((hst.trans hst2).trans hst3) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · show u.getReg .x1 &&& ~~~1#64 = _; rw [hune .x1 (by decide), hra]
  · rw [MachineState.getReg_setPC, hu, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide), ht2, ht5]
  · intro i hi hi'
    rw [MachineState.getReg_setPC, hune _ (milliReg_ne_x2 i hi'), hld i hi hi']
  · intro r hr2 hr
    rw [MachineState.getReg_setPC, hune r hr2, hpres r hr]
  · intro a
    rw [MachineState.getMem_setPC, hu, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem]

/-! ### NOP runs -/

theorem nop_run {image : Image} {base : Word} {code : List (BitVec 32)} (hc : CodeAt image base code) :
    ∀ n i, (∀ m, m < n → code[i + m]? = some 0x00000013#32) → ∀ s : MachineState,
      s.pc = base + BitVec.ofNat 64 (4 * i) →
      Steps image s n n (s.setPC (base + BitVec.ofNat 64 (4 * (i + n)))) := by
  intro n
  induction n with
  | zero =>
    intro i _ s hpc
    have : s.setPC (base + BitVec.ofNat 64 (4 * (i + 0))) = s := by
      rw [Nat.add_zero, ← hpc]; cases s; rfl
    rw [this]; exact Steps.refl _
  | succ n ih =>
    intro i hw s hpc
    have hf : fetch image s = some (.base (.ADDI .x0 .x0 0#12)) := by
      rw [CodeAt.fetch_at hc i 0x00000013#32 (by simpa using hw 0 (by omega)) s hpc]; rfl
    have hst1 := Steps.of_addi' hf
    have hs1 : (s.setReg .x0 (s.getReg .x0 + signExtend12 0#12)).setPC (s.pc + 4#64) =
        s.setPC (base + BitVec.ofNat 64 (4 * (i + 1))) := by
      rw [hpc, milli_pc_next]; rfl
    rw [hs1] at hst1
    have hst2 := ih (i + 1) (fun m hm => by rw [show i + 1 + m = i + (m + 1) by omega]; exact hw (m + 1) (by omega))
      (s.setPC (base + BitVec.ofNat 64 (4 * (i + 1)))) rfl
    have : (s.setPC (base + BitVec.ofNat 64 (4 * (i + 1)))).setPC (base + BitVec.ofNat 64 (4 * (i + 1 + n))) =
        s.setPC (base + BitVec.ofNat 64 (4 * (i + (n + 1)))) := by
      rw [show i + 1 + n = i + (n + 1) by omega]; rfl
    rw [this] at hst2
    exact Steps.of_eq (hst1.trans hst2) (by omega) (by omega)

/-! ### Routine-side prologue and epilogue -/

/-- Prologue `addi sp, sp, -N ; jal t0, SAVE + 4 j` at `base` (a `13 - j` register frame). -/
theorem milli_pro {image : Image} {M base : Word} {code : List (BitVec 32)}
    (hm : CodeAt image M CODE_milli) (hc : CodeAt image base code)
    (j : Nat) (hj : j ≤ 12) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 immN)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x5 offJ)))
    (htgt : base + BitVec.ofNat 64 4 + signExtend21 offJ = M + BitVec.ofNat 64 (4 * j))
    (s : MachineState) (hpc : s.pc = base)
    (hal : (s.getReg .x2 + signExtend12 immN).toNat % 8 = 0)
    (hhi : (s.getReg .x2 + signExtend12 immN).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (16 - j) (16 - j) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 2) ∧
      t.getReg .x2 = s.getReg .x2 + signExtend12 immN ∧
      t.getReg .x5 = base + 8#64 ∧
      (∀ r, r ≠ .x2 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 →
        t.getMem (s.getReg .x2 + signExtend12 immN + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + signExtend12 immN + BitVec.ofNat 64 (96 - 8 * i)) →
        t.getMem a = s.getMem a) := by
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch image s = some (.base (.ADDI .x2 .x2 immN)) := by
    rw [CodeAt.fetch_at hc 0 w0 hw0 s (by rw [hpc]; simp), hd0]
  have hst0 := Steps.of_addi' hf0
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have hs1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1sp : s1.getReg .x2 = s.getReg .x2 + signExtend12 immN := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hf1 : fetch image s1 = some (.base (.JAL .x5 offJ)) := by
    rw [CodeAt.fetch_at hc 1 w1 hw1 s1 hs1pc, hd1]
  have hst1 := Steps.of_jal' hf1
  set s2 := (s1.setReg .x5 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = M + BitVec.ofNat 64 (4 * j) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2r : ∀ r, r ≠ .x5 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2t0 : s2.getReg .x5 = base + 8#64 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc, BitVec.add_assoc]; rfl
  have hs2sp : s2.getReg .x2 = s.getReg .x2 + signExtend12 immN := by rw [hs2r _ (by decide), hs1sp]
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3slot, hs3m⟩ :=
    milli_save_spec hm j hj s2 hs2pc (by rw [hs2sp]; exact hal) (by rw [hs2sp]; exact hhi)
  have hs3pc' : s3.pc = base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs3pc, hs2t0]
    have := bv_ret_align hc 2
    rw [show base + 8#64 = base + BitVec.ofNat 64 (4 * 2) from rfl]; exact this
  refine ⟨s3, Steps.of_eq ((hst0.trans hst1).trans hst3) (by omega) (by omega), hs3pc', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3r, hs2sp]
  · rw [hs3r, hs2t0]
  · intro r h2 h5
    rw [hs3r, hs2r r h5, hs1r r h2]
  · intro i hi hi'
    rw [← hs2sp, hs3slot i hi hi', hs2r _ (milliReg_ne_x5 i hi'), hs1r _ (milliReg_ne_x2 i hi')]
  · intro a ha
    rw [hs3m a (fun i hi hi' => by rw [hs2sp]; exact ha i hi hi'), hs2m]

/-- Epilogue `addi t0, x0, N ; jal x0, REST + 4 j` at `base + 4 e` (a `13 - j` register frame). -/
theorem milli_epi {image : Image} {M base : Word} {code : List (BitVec 32)}
    (hm : CodeAt image M CODE_milli) (hc : CodeAt image base code)
    (j : Nat) (hj : j ≤ 12) (e : Nat) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[e]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x5 .x0 immN)))
    (hw1 : ∃ w, code[e + 1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x0 offJ)))
    (htgt : base + BitVec.ofNat 64 (4 * (e + 1)) + signExtend21 offJ = M + BitVec.ofNat 64 (4 * (14 + j)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * e))
    (hal : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (17 - j) (17 - j) t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x2 = s.getReg .x2 + signExtend12 immN ∧
      t.getReg .x5 = signExtend12 immN ∧
      (∀ i, j ≤ i → i < 13 →
        t.getReg (milliReg i) = s.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) ∧
      (∀ r, r ≠ .x2 → r ≠ .x5 → (∀ i, j ≤ i → i < 13 → r ≠ milliReg i) → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch image s = some (.base (.ADDI .x5 .x0 immN)) := by
    rw [CodeAt.fetch_at hc e w0 hw0 s hpc, hd0]
  have hst0 := Steps.of_addi' hf0
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * (e + 1)) := by
    change s.pc + 4#64 = _; rw [hpc, milli_pc_next]
  have hs1r : ∀ r, r ≠ .x5 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1t0 : s1.getReg .x5 = signExtend12 immN := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    simp [MachineState.getReg]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch image s1 = some (.base (.JAL .x0 offJ)) := by
    rw [CodeAt.fetch_at hc (e + 1) w1 hw1 s1 hs1pc, hd1]
  have hst1 := Steps.of_j hf1
  set s2 := s1.setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = M + BitVec.ofNat 64 (4 * (14 + j)) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2sp : s2.getReg .x2 = s.getReg .x2 := by rw [hs2, MachineState.getReg_setPC, hs1r _ (by decide)]
  obtain ⟨t, hst, htpc, htsp, htld, htpres, htm⟩ :=
    milli_rest_spec hm j hj s2 hs2pc (by rw [hs2sp]; exact hal) (by rw [hs2sp]; exact hhi)
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hs2, MachineState.getMem_setPC, hs1m]
  refine ⟨t, Steps.of_eq ((hst0.trans hst1).trans hst) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htpc, hs2m, hs2sp]
  · rw [htsp, hs2sp, hs2, MachineState.getReg_setPC, hs1t0]
  · rw [htpres .x5 (by decide) (fun i _ hi' => Ne.symm (milliReg_ne_x5 i hi')), hs2,
      MachineState.getReg_setPC, hs1t0]
  · intro i hi hi'
    rw [htld i hi hi', hs2m, hs2sp]
  · intro r h2 h5 hr
    rw [htpres r h2 hr, hs2, MachineState.getReg_setPC, hs1r r h5]
  · intro a; rw [htm, hs2m]

/-! ### The copy in the sign image (`2296..2324`) -/

abbrev SG_PC_milli : BitVec 64 := 0x33e0#64

theorem codeAt_SG_milli : CodeAt signImage SG_PC_milli CODE_milli := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2296).take 29 = CODE_milli := by decide +kernel
  exact h ▸ List.take_prefix 29 (signImage.code.drop 2296)

end ShrincsGolfCandidate.M167_2832.Machine.SgMilli
