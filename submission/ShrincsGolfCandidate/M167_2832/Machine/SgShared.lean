import ShrincsGolfCandidate.M167_2832.Machine.SgMilli

/-!
# `M167_2832` Shared Store / Load Routines of the Sign Image (`SgShared.lean`)

Two short routines at the end of the sign image (code lists, PCs and `CodeAt` facts in `MemPreds.lean`),
each entered with `jal t4, R` and left with `jalr x0, 0(t4)`:

```
st3: sd a0, 0(t0) ; sd a1, 8(t0) ; sd a2, 16(t0) ; jalr x0, 0(t4)
ld6: ld a2, 0(t0) ; ld a3, 8(t0) ; ld a4, 16(t0) ; ld a5, 32(t0) ; ld a6, 40(t0) ; ld a7, 48(t0) ; jalr x0, 0(t4)
```

`st3_spec` / `ld6_spec` give the effect of the call word together with the routine: the program counter is back at
the word after the call, `t4` (`x29`) holds that return address, the stores / loads are done, nothing else changes.
The chain lemmas `Steps.sd_at`, `Steps.ld_at`, `Steps.jr_at` extend a `Steps` run by one word of a routine.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgShared

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Helpers -/

theorem pc_setPC_eq (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

/-- A state that fetches an instruction has a word-aligned program counter. -/
theorem pc_mod4_of_fetch {image : Image} {s : MachineState} {i : Instruction}
    (h : fetch image s = some i) : s.pc.toNat % 4 = 0 := by
  unfold fetch at h
  by_cases hc : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
  · exact hc.2
  · rw [if_neg hc] at h; cases h

/-- The return address `pc + 4` of a call word survives `&&& ~~~1`. -/
theorem ret_align_of_fetch {image : Image} {s : MachineState} {i : Instruction}
    (h : fetch image s = some i) : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64 := by
  have h4 := pc_mod4_of_fetch h
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, show (4#64 : Word).toNat = 4 from rfl]; omega

/-- `sd` at word `i` of a routine, appended to a run. -/
theorem Steps.sd_at {image : Image} {R : Word} {code : List (BitVec 32)} (hc : CodeAt image R code)
    {s0 s : MachineState} {k c : Nat} (h : Steps image s0 k c s)
    (i : Nat) (w : BitVec 32) (rs1 rs2 : Reg) (off : BitVec 12)
    (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.SD rs1 rs2 off)))
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * i)) (a v : Word)
    (ha : s.getReg rs1 + signExtend12 off = a) (hv : s.getReg rs2 = v) (hval : accessValid a 8 = true) :
    Steps image s0 (k + 1) (c + 1) ((s.setMem a v).setPC (R + BitVec.ofNat 64 (4 * (i + 1)))) := by
  have hf : fetch image s = some (.base (.SD rs1 rs2 off)) := by
    rw [CodeAt.fetch_at hc i w hw s hpc, hd]
  have h1 := Steps.of_sd' hf (by rw [ha]; exact hval)
  rw [ha, hv, hpc, milli_pc_next] at h1
  exact h.trans h1

/-- `ld` at word `i` of a routine, appended to a run. -/
theorem Steps.ld_at {image : Image} {R : Word} {code : List (BitVec 32)} (hc : CodeAt image R code)
    {s0 s : MachineState} {k c : Nat} (h : Steps image s0 k c s)
    (i : Nat) (w : BitVec 32) (rd rs1 : Reg) (off : BitVec 12)
    (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.LD rd rs1 off)))
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * i)) (a v : Word)
    (ha : s.getReg rs1 + signExtend12 off = a) (hv : s.getMem a = v) (hval : accessValid a 8 = true) :
    Steps image s0 (k + 1) (c + 1) ((s.setReg rd v).setPC (R + BitVec.ofNat 64 (4 * (i + 1)))) := by
  have hf : fetch image s = some (.base (.LD rd rs1 off)) := by
    rw [CodeAt.fetch_at hc i w hw s hpc, hd]
  have h1 := Steps.of_ld' hf (by rw [ha]; exact hval)
  rw [ha, hv, hpc, milli_pc_next] at h1
  exact h.trans h1

/-- `jalr x0, 0(rs)` at word `i` of a routine, appended to a run. -/
theorem Steps.jr_at {image : Image} {R : Word} {code : List (BitVec 32)} (hc : CodeAt image R code)
    {s0 s : MachineState} {k c : Nat} (h : Steps image s0 k c s)
    (i : Nat) (w : BitVec 32) (rs : Reg)
    (hw : code[i]? = some w) (hd : decodeInstruction w = some (.base (.JALR .x0 rs 0#12)))
    (hpc : s.pc = R + BitVec.ofNat 64 (4 * i)) :
    Steps image s0 (k + 1) (c + 1) (s.setPC (s.getReg rs &&& ~~~1#64)) :=
  h.trans (Steps.of_jr' (by rw [CodeAt.fetch_at hc i w hw s hpc, hd]))

private theorem se0  : signExtend12 0#12  = 0#64  := by decide
private theorem se8  : signExtend12 8#12  = 8#64  := by decide
private theorem se16 : signExtend12 16#12 = 16#64 := by decide
private theorem se32 : signExtend12 32#12 = 32#64 := by decide
private theorem se40 : signExtend12 40#12 = 40#64 := by decide
private theorem se48 : signExtend12 48#12 = 48#64 := by decide

/-! ### `st3`: `jal t4, st3` stores `a0, a1, a2` at `0, 8, 16 (t0)` -/

theorem st3_spec {image : Image} {R : Word} (hc : CodeAt image R CODE_st3)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x29 off))) (hto : s.pc + signExtend21 off = R)
    (hal : (s.getReg .x5).toNat % 8 = 0) (hlim : (s.getReg .x5).toNat + 24 ≤ MEMORY_BYTES) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = s.pc + 4#64 ∧ u.getReg .x29 = s.pc + 4#64 ∧
      RegsPreserved [.x29] s u ∧
      MemEqOutside [((s.getReg .x5).toNat, (s.getReg .x5).toNat + 24)] s u ∧
      u.getMem (s.getReg .x5) = s.getReg .x10 ∧
      u.getMem (s.getReg .x5 + 8#64) = s.getReg .x11 ∧
      u.getMem (s.getReg .x5 + 16#64) = s.getReg .x12 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hret := ret_align_of_fetch hf
  generalize hT : s.getReg .x5 = T at hal hlim ⊢
  have hT8 : (T + 8#64).toNat = T.toNat + 8 := milli_slot_toNat T 8 (by omega)
  have hT16 : (T + 16#64).toNat = T.toNat + 16 := milli_slot_toNat T 16 (by omega)
  have hv0 : accessValid T 8 = true := accessValid_of_nat _ 8 (by omega) (by omega)
  have hv8 : accessValid (T + 8#64) 8 = true := accessValid_of_nat _ 8 (by rw [hT8]; omega) (by rw [hT8]; omega)
  have hv16 : accessValid (T + 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hT16]; omega) (by rw [hT16]; omega)
  have h0 := Steps.of_jal' hf
  rw [hto] at h0
  have h1 := Steps.sd_at hc h0 0 0x00a2b023#32 .x5 .x10 0#12 rfl rfl
    (by rw [pc_setPC_eq]; simp) T (s.getReg .x10) (by rw [se0, BitVec.add_zero, ← hT]; rfl) rfl hv0
  have h2 := Steps.sd_at hc h1 1 0x00b2b423#32 .x5 .x11 8#12 rfl rfl rfl
    (T + 8#64) (s.getReg .x11) (by rw [se8, ← hT]; rfl) rfl hv8
  have h3 := Steps.sd_at hc h2 2 0x00c2b823#32 .x5 .x12 16#12 rfl rfl rfl
    (T + 16#64) (s.getReg .x12) (by rw [se16, ← hT]; rfl) rfl hv16
  have h4 := Steps.jr_at hc h3 3 0x000e8067#32 .x29 rfl rfl rfl
  have hne8 : T ≠ T + 8#64 := fun h => by have := congrArg BitVec.toNat h; rw [hT8] at this; omega
  have hne16 : T ≠ T + 16#64 := fun h => by have := congrArg BitVec.toNat h; rw [hT16] at this; omega
  have hne816 : T + 8#64 ≠ T + 16#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hT8, hT16] at this; omega
  refine ⟨_, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_setPC_eq]
    simp only [MachineState.getReg_setPC, getReg_setMem']
    rw [MachineState.getReg_setReg_eq (by decide), hret]
  · simp only [MachineState.getReg_setPC, getReg_setMem']
    rw [MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    cases r <;> first | rfl | (simp at hr)
  · intro a ha
    have h : a.toNat < T.toNat ∨ T.toNat + 24 ≤ a.toNat := ha (T.toNat, T.toNat + 24) (by simp)
    have ha0 : a ≠ T := fun he => by subst he; omega
    have ha8 : a ≠ T + 8#64 := fun he => by subst he; rw [hT8] at h; omega
    have ha16 : a ≠ T + 16#64 := fun he => by subst he; rw [hT16] at h; omega
    simp only [MachineState.getMem_setPC, MachineState.getMem_setMem_ne ha16, MachineState.getMem_setMem_ne ha8,
      MachineState.getMem_setMem_ne ha0, MachineState.getMem_setReg]
  · simp only [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne16, MachineState.getMem_setMem_ne hne8,
      MachineState.getMem_setMem_eq]
  · simp only [MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne816, MachineState.getMem_setMem_eq]
  · simp only [MachineState.getMem_setPC, MachineState.getMem_setMem_eq]

/-- `st3_spec` for a node: `a0, a1, a2` hold the three words of `nd`. -/
theorem st3_node {image : Image} {R : Word} (hc : CodeAt image R CODE_st3)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x29 off))) (hto : s.pc + signExtend21 off = R)
    (hal : (s.getReg .x5).toNat % 8 = 0) (hlim : (s.getReg .x5).toNat + 24 ≤ MEMORY_BYTES)
    (nd : Node) (h10 : s.getReg .x10 = nodeLo0 nd) (h11 : s.getReg .x11 = nodeLo1 nd)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = s.pc + 4#64 ∧ u.getReg .x29 = s.pc + 4#64 ∧
      RegsPreserved [.x29] s u ∧
      MemEqOutside [((s.getReg .x5).toNat, (s.getReg .x5).toNat + 24)] s u ∧
      NodeAt u (s.getReg .x5) nd := by
  obtain ⟨u, hu, hpc, h29, hr, hm, m0, m8, m16⟩ := st3_spec hc s hf hto hal hlim
  exact ⟨u, hu, hpc, h29, hr, hm, m0.trans h10, m8.trans h11, m16.trans h12⟩

/-! ### `ld6`: `jal t4, ld6` loads `a2..a7` from `0, 8, 16, 32, 40, 48 (t0)` -/

theorem ld6_spec {image : Image} {R : Word} (hc : CodeAt image R CODE_ld6)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x29 off))) (hto : s.pc + signExtend21 off = R)
    (hal : (s.getReg .x5).toNat % 8 = 0) (hlim : (s.getReg .x5).toNat + 56 ≤ MEMORY_BYTES) :
    ∃ u, Steps image s 8 8 u ∧ u.pc = s.pc + 4#64 ∧ u.getReg .x29 = s.pc + 4#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x29] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x12 = s.getMem (s.getReg .x5) ∧
      u.getReg .x13 = s.getMem (s.getReg .x5 + 8#64) ∧
      u.getReg .x14 = s.getMem (s.getReg .x5 + 16#64) ∧
      u.getReg .x15 = s.getMem (s.getReg .x5 + 32#64) ∧
      u.getReg .x16 = s.getMem (s.getReg .x5 + 40#64) ∧
      u.getReg .x17 = s.getMem (s.getReg .x5 + 48#64) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hret := ret_align_of_fetch hf
  generalize hT : s.getReg .x5 = T at hal hlim ⊢
  have hav : ∀ c, c + 8 ≤ 56 → c % 8 = 0 → accessValid (T + BitVec.ofNat 64 c) 8 = true := fun c hc8 hcm => by
    have hTc : (T + BitVec.ofNat 64 c).toNat = T.toNat + c := milli_slot_toNat T c (by omega)
    exact accessValid_of_nat _ 8 (by rw [hTc]; omega) (by rw [hTc]; omega)
  have hv0 : accessValid T 8 = true := accessValid_of_nat _ 8 (by omega) (by omega)
  have hmem : ∀ (t : MachineState) (r : Reg) (v p : Word) (a : Word),
      ((t.setReg r v).setPC p).getMem a = t.getMem a := fun t r v p a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have h0 := Steps.of_jal' hf
  rw [hto] at h0
  have h1 := Steps.ld_at hc h0 0 0x0002b603#32 .x12 .x5 0#12 rfl rfl
    (by rw [pc_setPC_eq]; simp) T (s.getMem T) (by rw [se0, BitVec.add_zero, ← hT]; rfl)
    (hmem _ _ _ _ _) hv0
  have h2 := Steps.ld_at hc h1 1 0x0082b683#32 .x13 .x5 8#12 rfl rfl rfl
    (T + 8#64) (s.getMem (T + 8#64)) (by rw [se8, ← hT]; rfl)
    (by rw [hmem, hmem]) (hav 8 (by omega) (by omega))
  have h3 := Steps.ld_at hc h2 2 0x0102b703#32 .x14 .x5 16#12 rfl rfl rfl
    (T + 16#64) (s.getMem (T + 16#64)) (by rw [se16, ← hT]; rfl)
    (by rw [hmem, hmem, hmem]) (hav 16 (by omega) (by omega))
  have h4 := Steps.ld_at hc h3 3 0x0202b783#32 .x15 .x5 32#12 rfl rfl rfl
    (T + 32#64) (s.getMem (T + 32#64)) (by rw [se32, ← hT]; rfl)
    (by rw [hmem, hmem, hmem, hmem]) (hav 32 (by omega) (by omega))
  have h5 := Steps.ld_at hc h4 4 0x0282b803#32 .x16 .x5 40#12 rfl rfl rfl
    (T + 40#64) (s.getMem (T + 40#64)) (by rw [se40, ← hT]; rfl)
    (by rw [hmem, hmem, hmem, hmem, hmem]) (hav 40 (by omega) (by omega))
  have h6 := Steps.ld_at hc h5 5 0x0302b883#32 .x17 .x5 48#12 rfl rfl rfl
    (T + 48#64) (s.getMem (T + 48#64)) (by rw [se48, ← hT]; rfl)
    (by rw [hmem, hmem, hmem, hmem, hmem, hmem]) (hav 48 (by omega) (by omega))
  have h7 := Steps.jr_at hc h6 6 0x000e8067#32 .x29 rfl rfl rfl
  refine ⟨_, h7, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [pc_setPC_eq]
    show ((s.setReg .x29 (s.pc + 4#64)).getReg .x29) &&& ~~~1#64 = _
    rw [MachineState.getReg_setReg_eq (by decide), hret]
  · show (s.setReg .x29 (s.pc + 4#64)).getReg .x29 = _
    rw [MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    cases r <;> first | rfl | (simp at hr)
  · intro a
    simp only [MachineState.getMem_setPC, MachineState.getMem_setReg]

end ShrincsGolfCandidate.M167_2832.Machine.SgShared
