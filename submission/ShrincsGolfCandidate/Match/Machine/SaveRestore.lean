import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# Shared callee-saved register prolog/epilog helpers (`CODE_save`, `CODE_restore`)

Position-independent (`symRun_reloc`) specifications for all 6 entry offsets `k ∈ {0, 2, 3, 4, 8, 10}`
used across `keygenImage` and `signImage`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SaveRestore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem decode_jr_t0 : decodeInstruction 0x00028067#32 = some (.base (.JALR .x0 .x5 0#12)) := rfl

theorem Steps.of_jr_t0 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00028067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t0]
  have hs : ordinaryStep s (.base (.JALR .x0 .x5 0#12)) =
      some (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- `save` entry `k`: stores `13 - k` registers (`ra`, `s0`, ..., `s(11-k)`) at `sp + 0 .. sp + 8*(12-k)`
and jumps to `t0 &&& ~~~1#64` in `14 - k` steps/cycles. -/
private def svBlk (k : Nat) : List (BitVec 32) := (CODE_save.drop k).take (13 - k)
private def rsBlk (k : Nat) : List (BitVec 32) := (CODE_restore.drop k).take (14 - k)

shrincs_block sv0 := symRun {} (svBlk 0) 0x1000#64 20
shrincs_block sv2 := symRun {} (svBlk 2) 0x1000#64 20
shrincs_block sv3 := symRun {} (svBlk 3) 0x1000#64 20
shrincs_block sv4 := symRun {} (svBlk 4) 0x1000#64 20
shrincs_block sv8 := symRun {} (svBlk 8) 0x1000#64 20
shrincs_block sv10 := symRun {} (svBlk 10) 0x1000#64 20

shrincs_block rs0 := symRun {} (rsBlk 0) 0x1000#64 20
shrincs_block rs2 := symRun {} (rsBlk 2) 0x1000#64 20
shrincs_block rs3 := symRun {} (rsBlk 3) 0x1000#64 20
shrincs_block rs4 := symRun {} (rsBlk 4) 0x1000#64 20
shrincs_block rs8 := symRun {} (rsBlk 8) 0x1000#64 20
shrincs_block rs10 := symRun {} (rsBlk 10) 0x1000#64 20

private theorem sv_len : CODE_save.length = 14 := by decide
private theorem rs_len : CODE_restore.length = 15 := by decide

/-- Helper: `accessValid (sp + 8 * i) 8` for all `i < m` given aligned `sp` and `sp + 8 * m ≤ MEMORY_BYTES`. -/
theorem slot_valid {sp : Word} {m i : Nat} (h8 : sp.toNat % 8 = 0) (hhi : sp.toNat + 8 * m ≤ MEMORY_BYTES) (hi : i < m) :
    accessValid (sp + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have h1 : (sp + BitVec.ofNat 64 (8 * i)).toNat = sp.toNat + 8 * i := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_nat _ 8 (by rw [h1]; omega) (by rw [h1]; omega)

theorem slot_valid0 {sp : Word} {m : Nat} (h8 : sp.toNat % 8 = 0) (hhi : sp.toNat + 8 * m ≤ MEMORY_BYTES) (hm : 0 < m) :
    accessValid sp 8 = true := by
  simpa using slot_valid h8 hhi hm

private theorem reloc_end {base : Word} (k m : Nat) (h : k + m = 13) :
    BitVec.ofNat 64 (0x1000 + 4 * m) + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64) = base + BitVec.ofNat 64 (4 * 13) := by
  have : BitVec.ofNat 64 (0x1000 + 4 * m) = 0x1000#64 + BitVec.ofNat 64 (4 * m) := (bv_ofNat_add 0x1000 (4 * m)).symm
  rw [this, show (0x1000#64 + BitVec.ofNat 64 (4 * m)) + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64) =
    base + (BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * m)) by bv_omega, bv_ofNat_add, ← Nat.mul_add, h]

private theorem reloc_end14 {base : Word} (k m : Nat) (h : k + m = 14) :
    BitVec.ofNat 64 (0x1000 + 4 * m) + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64) = base + BitVec.ofNat 64 (4 * 14) := by
  have : BitVec.ofNat 64 (0x1000 + 4 * m) = 0x1000#64 + BitVec.ofNat 64 (4 * m) := (bv_ofNat_add 0x1000 (4 * m)).symm
  rw [this, show (0x1000#64 + BitVec.ofNat 64 (4 * m)) + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64) =
    base + (BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * m)) by bv_omega, bv_ofNat_add, ← Nat.mul_add, h]

/-! ### `CODE_restore` specifications -/

theorem restore0_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 15 15 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 0 14 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs0 rfl hsub s (hpc.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, rs0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 13) hhi (by decide), slot_valid h8 (m := 13) hhi (i := 1) (by decide),
      slot_valid h8 (m := 13) hhi (i := 2) (by decide), slot_valid h8 (m := 13) hhi (i := 3) (by decide),
      slot_valid h8 (m := 13) hhi (i := 4) (by decide), slot_valid h8 (m := 13) hhi (i := 5) (by decide),
      slot_valid h8 (m := 13) hhi (i := 6) (by decide), slot_valid h8 (m := 13) hhi (i := 7) (by decide),
      slot_valid h8 (m := 13) hhi (i := 8) (by decide), slot_valid h8 (m := 13) hhi (i := 9) (by decide),
      slot_valid h8 (m := 13) hhi (i := 10) (by decide), slot_valid h8 (m := 13) hhi (i := 11) (by decide),
      slot_valid h8 (m := 13) hhi (i := 12) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs0.res.st.toState s (E.eval s rs0.res.pc + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) (reloc_end14 0 14 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem restore2_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base + 8#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 88 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 13 13 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 2 12 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs2 rfl hsub s hpc (by
    simp only [Result.obligs, rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 11) hhi (by decide), slot_valid h8 (m := 11) hhi (i := 1) (by decide),
      slot_valid h8 (m := 11) hhi (i := 2) (by decide), slot_valid h8 (m := 11) hhi (i := 3) (by decide),
      slot_valid h8 (m := 11) hhi (i := 4) (by decide), slot_valid h8 (m := 11) hhi (i := 5) (by decide),
      slot_valid h8 (m := 11) hhi (i := 6) (by decide), slot_valid h8 (m := 11) hhi (i := 7) (by decide),
      slot_valid h8 (m := 11) hhi (i := 8) (by decide), slot_valid h8 (m := 11) hhi (i := 9) (by decide),
      slot_valid h8 (m := 11) hhi (i := 10) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs2.res.st.toState s (E.eval s rs2.res.pc + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))) (reloc_end14 2 12 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem restore3_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base + 12#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 80 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 12 12 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 3 11 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs3 rfl hsub s hpc (by
    simp only [Result.obligs, rs3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 10) hhi (by decide), slot_valid h8 (m := 10) hhi (i := 1) (by decide),
      slot_valid h8 (m := 10) hhi (i := 2) (by decide), slot_valid h8 (m := 10) hhi (i := 3) (by decide),
      slot_valid h8 (m := 10) hhi (i := 4) (by decide), slot_valid h8 (m := 10) hhi (i := 5) (by decide),
      slot_valid h8 (m := 10) hhi (i := 6) (by decide), slot_valid h8 (m := 10) hhi (i := 7) (by decide),
      slot_valid h8 (m := 10) hhi (i := 8) (by decide), slot_valid h8 (m := 10) hhi (i := 9) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs3.res.st.toState s (E.eval s rs3.res.pc + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))) (reloc_end14 3 11 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem restore4_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base + 16#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 72 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 4 10 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs4 rfl hsub s hpc (by
    simp only [Result.obligs, rs4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 9) hhi (by decide), slot_valid h8 (m := 9) hhi (i := 1) (by decide),
      slot_valid h8 (m := 9) hhi (i := 2) (by decide), slot_valid h8 (m := 9) hhi (i := 3) (by decide),
      slot_valid h8 (m := 9) hhi (i := 4) (by decide), slot_valid h8 (m := 9) hhi (i := 5) (by decide),
      slot_valid h8 (m := 9) hhi (i := 6) (by decide), slot_valid h8 (m := 9) hhi (i := 7) (by decide),
      slot_valid h8 (m := 9) hhi (i := 8) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs4.res.st.toState s (E.eval s rs4.res.pc + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))) (reloc_end14 4 10 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem restore8_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base + 32#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 40 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 7 7 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 8 6 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs8 rfl hsub s hpc (by
    simp only [Result.obligs, rs8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 5) hhi (by decide), slot_valid h8 (m := 5) hhi (i := 1) (by decide),
      slot_valid h8 (m := 5) hhi (i := 2) (by decide), slot_valid h8 (m := 5) hhi (i := 3) (by decide),
      slot_valid h8 (m := 5) hhi (i := 4) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs8.res.st.toState s (E.eval s rs8.res.pc + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))) (reloc_end14 8 6 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem restore10_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_restore)
    (s : MachineState) (hpc : s.pc = base + 40#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 24 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = s.getMem (s.getReg .x2) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x2 = s.getReg .x5 ∧
      RegsPreserved [.x1, .x2, .x8, .x9] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub := CodeAt.sub hc 10 4 (by rw [rs_len]; decide)
  have hst := symRun_reloc rs10 rfl hsub s hpc (by
    simp only [Result.obligs, rs10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 3) hhi (by decide), slot_valid h8 (m := 3) hhi (i := 1) (by decide),
      slot_valid h8 (m := 3) hhi (i := 2) (by decide)⟩)
  have hret := Steps.of_ret hc 14 rfl (rs10.res.st.toState s (E.eval s rs10.res.pc + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))) (reloc_end14 10 4 rfl)
  refine ⟨_, hst.trans hret, rfl, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-! ### `CODE_save` specifications -/

theorem save0_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 14 14 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else if a = s.getReg .x2 + 24#64 then s.getReg .x18
        else if a = s.getReg .x2 + 32#64 then s.getReg .x19
        else if a = s.getReg .x2 + 40#64 then s.getReg .x20
        else if a = s.getReg .x2 + 48#64 then s.getReg .x21
        else if a = s.getReg .x2 + 56#64 then s.getReg .x22
        else if a = s.getReg .x2 + 64#64 then s.getReg .x23
        else if a = s.getReg .x2 + 72#64 then s.getReg .x24
        else if a = s.getReg .x2 + 80#64 then s.getReg .x25
        else if a = s.getReg .x2 + 88#64 then s.getReg .x26
        else if a = s.getReg .x2 + 96#64 then s.getReg .x27
        else s.getMem a := by
  have hsub := CodeAt.sub hc 0 13 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv0 rfl hsub s (hpc.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, sv0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 13) hhi (by decide), slot_valid h8 (m := 13) hhi (i := 1) (by decide),
      slot_valid h8 (m := 13) hhi (i := 2) (by decide), slot_valid h8 (m := 13) hhi (i := 3) (by decide),
      slot_valid h8 (m := 13) hhi (i := 4) (by decide), slot_valid h8 (m := 13) hhi (i := 5) (by decide),
      slot_valid h8 (m := 13) hhi (i := 6) (by decide), slot_valid h8 (m := 13) hhi (i := 7) (by decide),
      slot_valid h8 (m := 13) hhi (i := 8) (by decide), slot_valid h8 (m := 13) hhi (i := 9) (by decide),
      slot_valid h8 (m := 13) hhi (i := 10) (by decide), slot_valid h8 (m := 13) hhi (i := 11) (by decide),
      slot_valid h8 (m := 13) hhi (i := 12) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv0.res.st.toState s (E.eval s sv0.res.pc + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) (reloc_end 0 13 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv0.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

theorem save2_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base + 8#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 88 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 12 12 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else if a = s.getReg .x2 + 24#64 then s.getReg .x18
        else if a = s.getReg .x2 + 32#64 then s.getReg .x19
        else if a = s.getReg .x2 + 40#64 then s.getReg .x20
        else if a = s.getReg .x2 + 48#64 then s.getReg .x21
        else if a = s.getReg .x2 + 56#64 then s.getReg .x22
        else if a = s.getReg .x2 + 64#64 then s.getReg .x23
        else if a = s.getReg .x2 + 72#64 then s.getReg .x24
        else if a = s.getReg .x2 + 80#64 then s.getReg .x25
        else s.getMem a := by
  have hsub := CodeAt.sub hc 2 11 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv2 rfl hsub s hpc (by
    simp only [Result.obligs, sv2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 11) hhi (by decide), slot_valid h8 (m := 11) hhi (i := 1) (by decide),
      slot_valid h8 (m := 11) hhi (i := 2) (by decide), slot_valid h8 (m := 11) hhi (i := 3) (by decide),
      slot_valid h8 (m := 11) hhi (i := 4) (by decide), slot_valid h8 (m := 11) hhi (i := 5) (by decide),
      slot_valid h8 (m := 11) hhi (i := 6) (by decide), slot_valid h8 (m := 11) hhi (i := 7) (by decide),
      slot_valid h8 (m := 11) hhi (i := 8) (by decide), slot_valid h8 (m := 11) hhi (i := 9) (by decide),
      slot_valid h8 (m := 11) hhi (i := 10) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv2.res.st.toState s (E.eval s sv2.res.pc + (base + BitVec.ofNat 64 (4 * 2) - 0x1000#64))) (reloc_end 2 11 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv2.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

theorem save3_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base + 12#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 80 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else if a = s.getReg .x2 + 24#64 then s.getReg .x18
        else if a = s.getReg .x2 + 32#64 then s.getReg .x19
        else if a = s.getReg .x2 + 40#64 then s.getReg .x20
        else if a = s.getReg .x2 + 48#64 then s.getReg .x21
        else if a = s.getReg .x2 + 56#64 then s.getReg .x22
        else if a = s.getReg .x2 + 64#64 then s.getReg .x23
        else if a = s.getReg .x2 + 72#64 then s.getReg .x24
        else s.getMem a := by
  have hsub := CodeAt.sub hc 3 10 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv3 rfl hsub s hpc (by
    simp only [Result.obligs, sv3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 10) hhi (by decide), slot_valid h8 (m := 10) hhi (i := 1) (by decide),
      slot_valid h8 (m := 10) hhi (i := 2) (by decide), slot_valid h8 (m := 10) hhi (i := 3) (by decide),
      slot_valid h8 (m := 10) hhi (i := 4) (by decide), slot_valid h8 (m := 10) hhi (i := 5) (by decide),
      slot_valid h8 (m := 10) hhi (i := 6) (by decide), slot_valid h8 (m := 10) hhi (i := 7) (by decide),
      slot_valid h8 (m := 10) hhi (i := 8) (by decide), slot_valid h8 (m := 10) hhi (i := 9) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv3.res.st.toState s (E.eval s sv3.res.pc + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))) (reloc_end 3 10 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv3.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

theorem save4_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base + 16#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 72 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 10 10 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else if a = s.getReg .x2 + 24#64 then s.getReg .x18
        else if a = s.getReg .x2 + 32#64 then s.getReg .x19
        else if a = s.getReg .x2 + 40#64 then s.getReg .x20
        else if a = s.getReg .x2 + 48#64 then s.getReg .x21
        else if a = s.getReg .x2 + 56#64 then s.getReg .x22
        else if a = s.getReg .x2 + 64#64 then s.getReg .x23
        else s.getMem a := by
  have hsub := CodeAt.sub hc 4 9 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv4 rfl hsub s hpc (by
    simp only [Result.obligs, sv4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 9) hhi (by decide), slot_valid h8 (m := 9) hhi (i := 1) (by decide),
      slot_valid h8 (m := 9) hhi (i := 2) (by decide), slot_valid h8 (m := 9) hhi (i := 3) (by decide),
      slot_valid h8 (m := 9) hhi (i := 4) (by decide), slot_valid h8 (m := 9) hhi (i := 5) (by decide),
      slot_valid h8 (m := 9) hhi (i := 6) (by decide), slot_valid h8 (m := 9) hhi (i := 7) (by decide),
      slot_valid h8 (m := 9) hhi (i := 8) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv4.res.st.toState s (E.eval s sv4.res.pc + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))) (reloc_end 4 9 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv4.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

theorem save8_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base + 32#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 40 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else if a = s.getReg .x2 + 24#64 then s.getReg .x18
        else if a = s.getReg .x2 + 32#64 then s.getReg .x19
        else s.getMem a := by
  have hsub := CodeAt.sub hc 8 5 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv8 rfl hsub s hpc (by
    simp only [Result.obligs, sv8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 5) hhi (by decide), slot_valid h8 (m := 5) hhi (i := 1) (by decide),
      slot_valid h8 (m := 5) hhi (i := 2) (by decide), slot_valid h8 (m := 5) hhi (i := 3) (by decide),
      slot_valid h8 (m := 5) hhi (i := 4) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv8.res.st.toState s (E.eval s sv8.res.pc + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))) (reloc_end 8 5 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv8.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

theorem save10_spec {image : Image} {base : Word} (hc : CodeAt image base CODE_save)
    (s : MachineState) (hpc : s.pc = base + 40#64)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 24 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x2 then s.getReg .x1
        else if a = s.getReg .x2 + 8#64 then s.getReg .x8
        else if a = s.getReg .x2 + 16#64 then s.getReg .x9
        else s.getMem a := by
  have hsub := CodeAt.sub hc 10 3 (by rw [sv_len]; decide)
  have hst := symRun_reloc sv10 rfl hsub s hpc (by
    simp only [Result.obligs, sv10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨slot_valid0 h8 (m := 3) hhi (by decide), slot_valid h8 (m := 3) hhi (i := 1) (by decide),
      slot_valid h8 (m := 3) hhi (i := 2) (by decide)⟩)
  have hjr := Steps.of_jr_t0 hc 13 rfl (sv10.res.st.toState s (E.eval s sv10.res.pc + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))) (reloc_end 10 3 rfl)
  refine ⟨_, hst.trans hjr, rfl, SymState.regsPreserved rfl s _, fun a => by
    simp only [MachineState.getMem_setPC, SymState.toState_getMem, sv10.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩

end ShrincsGolfCandidate.S2769.Machine.SaveRestore
