import ShrincsGolfCandidate.Match.Machine.ImgSign

/-! # `sg_save`: the shared register saves

`bgs_build_owner` and `ht_sign` set `sp` and call `jal t4, sg_save` (entry 0: `ra`, `s0` to `s11`); `bgs_sign` calls `jal t4, sg_save + 12`
(entry 3: `ra`, `s0` to `s8`). The routine stores register `sgR[i]` at `sp + 8 i`, the highest first, and returns through `t4`.
It changes no register.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The register that `sg_save` stores at `sp + 8 i`. -/
def sgR : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

shrincs_block sgS0 := symRun {} CODE_sg_save SG_PC_sg_save 40
shrincs_block sgS3 := symRun {} ((CODE_sg_save.drop 3).take 11) 0x3054#64 40

theorem sg_off_inj {Q a b : Nat} (hQ : Q + 104 ≤ 2 ^ 64) (ha : a < 104) (hb : b < 104) :
    BitVec.ofNat 64 (Q + a) = BitVec.ofNat 64 (Q + b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  · intro h; rw [h]

/-- From entry 0: 13 stores and the return, 14 steps. -/
theorem sgSave0_run (s : MachineState) (hpc : s.pc = SG_PC_sg_save) {Q : Nat} (h2 : s.getReg .x2 = BitVec.ofNat 64 Q) (h8 : Q % 8 = 0)
    (hQ : Q + 104 ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧
      (∀ i < 13, t.getMem (BitVec.ofNat 64 (Q + 8 * i)) = s.getReg (sgR.getD i .x0)) ∧ MemEqOutside [(Q, Q + 104)] s t := by
  have hM : MEMORY_BYTES = 0x1000000 := rfl
  have hQ' : Q + 104 ≤ 2 ^ 64 := by omega
  have ob : sgS0.res.obligs s := by
    simp only [Result.obligs, sgS0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact accessValid_of_align8 (by omega) (by omega)
  refine ⟨_, symRun_sound sgS0 codeAt_SG_sg_save s hpc ob, rfl, SymState.regsPreserved rfl s _, fun i hi => ?_, ?_⟩
  · interval_cases i <;>
      simp only [Result.toState_getMem, sgS0.res, memEval, Addr.eval, E.eval, h2, bv_ofNat_add, Nat.reduceMul, sg_off_inj hQ', Nat.reduceEqDiff, Nat.reduceLT,
        if_true, if_false, sgR, List.getD_cons_zero, List.getD_cons_succ]
  · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 104 → a ≠ BitVec.ofNat 64 (Q + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [sgS0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h2, bv_ofNat_add] <;> exact hn _ (by decide)

/-- From entry 3: 10 stores and the return, 11 steps. -/
theorem sgSave3_run (s : MachineState) (hpc : s.pc = SG_PC_sg_save + BitVec.ofNat 64 (4 * 3)) {Q : Nat} (h2 : s.getReg .x2 = BitVec.ofNat 64 Q)
    (h8 : Q % 8 = 0) (hQ : Q + 80 ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧
      (∀ i < 10, t.getMem (BitVec.ofNat 64 (Q + 8 * i)) = s.getReg (sgR.getD i .x0)) ∧ MemEqOutside [(Q, Q + 80)] s t := by
  have hM : MEMORY_BYTES = 0x1000000 := rfl
  have hQ' : Q + 104 ≤ 2 ^ 64 := by omega
  have ob : sgS3.res.obligs s := by
    simp only [Result.obligs, sgS3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact accessValid_of_align8 (by omega) (by omega)
  refine ⟨_, symRun_sound sgS3 (CodeAt.sub codeAt_SG_sg_save 3 11 (by decide)) s hpc ob, rfl, SymState.regsPreserved rfl s _, fun i hi => ?_, ?_⟩
  · interval_cases i <;>
      simp only [Result.toState_getMem, sgS3.res, memEval, Addr.eval, E.eval, h2, bv_ofNat_add, Nat.reduceMul, sg_off_inj hQ', Nat.reduceEqDiff, Nat.reduceLT,
        if_true, if_false, sgR, List.getD_cons_zero, List.getD_cons_succ]
  · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 80 → a ≠ BitVec.ofNat 64 (Q + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [sgS3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h2, bv_ofNat_add] <;> exact hn _ (by decide)

end ShrincsGolfCandidate.S2769.Machine
