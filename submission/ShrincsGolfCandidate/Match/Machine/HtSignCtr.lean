import ShrincsGolfCandidate.Match.Machine.HtSignSib

/-! # the counter search of layer 0, words 118 to 194 of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block b7a := symRun {} (hsC 116 24) (hsP 116) 60
shrincs_block b7b := symRun {} (hsC 140 4) (hsP 140) 60
shrincs_block b9 := symRun {} (hsC 187 4) (hsP 187) 60

/-- Fixed part of the hash input. -/
theorem b7a_run {s : MachineState} {l tree lf F : Nat} {msg : Node × Node} (hpc : s.pc = hsP 116) (hl : l < 4) (hlf : lf < 1024) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (hm : FM s F msg) :
    ∃ t, Steps signImage s 24 24 t ∧ t.pc = hsP 140 ∧ t.getReg .x9 = BitVec.ofNat 64 (wHdr l lf msg.1 msg.2) ∧ t.getReg .x18 = 0#64 ∧ TailAt t tree msg.1 msg.2 ∧
      RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x18, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, hs_steps 116 24 b7a (by decide) s hpc ?_, by simp only [Result.toState_pc, b7a.res, E.eval]; decide, ?_, rfl, ?_,
    SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [b7a.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · ev [b7a.res, h2, h20, h22, hm.a2, hm.b2]
    have ha := hib_lt msg.1; have hb := hib_lt msg.2
    change BitVec.ofNat 64 4 ||| BitVec.ofNat 64 l <<< 8 ||| BitVec.ofNat 64 lf <<< 12 ||| BitVec.ofNat 64 (nodeHiBit msg.1) <<< 48 ||| BitVec.ofNat 64 (nodeHiBit msg.2) <<< 49 = _
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega), bv_or_shift_eq_add (by omega) (by decide) (by omega),
      bv_or_shift_eq_add (by omega) (by decide) (by omega)]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ev [b7a.res, h2, h21, hm.a0, hm.a1, hm.b0, hm.b1]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · exact ((if_neg (ha 4152 (by decide) (by decide))).trans ((if_neg (ha 4144 (by decide) (by decide))).trans ((if_neg (ha 4136 (by decide) (by decide))).trans ((if_neg (ha 4128 (by decide) (by decide))).trans ((if_neg (ha 4120 (by decide) (by decide))).trans ((if_neg (ha 4112 (by decide) (by decide))).trans (if_neg (ha 4104 (by decide) (by decide)))))))))

theorem b7b_run {s : MachineState} {l F : Nat} (hpc : s.pc = hsP 140) (hl : l < 4) (hF8 : F % 8 = 0) (hF : F + 224 ≤ 2 ^ 24)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 144 ∧ t.getReg .x19 = BitVec.ofNat 64 (if l = 0 then mTop 4 else mTop (l - 1)) ∧ t.getReg .x26 = 13#64 ∧
      t.getMem (BitVec.ofNat 64 (F + 152)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) ∧ RegsPreserved [.x5, .x19, .x26] s t ∧ MemEqOutside [(F + 152, F + 160)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have m3 := mv.cap; have m4 := mv.lim
  simp only [bv_ofNat_add] at m3 m4
  refine ⟨_, hs_steps 140 4 b7b (by decide) s hpc ?_, by simp only [Result.toState_pc, b7b.res, E.eval]; decide, ?_, rfl, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b7b.res, h27, h2, m3, m4]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega))]

theorem b9_run {s : MachineState} (hpc : s.pc = hsP 187) (h4 : s.getReg .x4 = 0x1000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 0) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 191 ∧ t.getMem (BitVec.ofNat 64 0x1070) = s.getReg .x18 ∧ RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078)] s t := by
  have e4 := shlN (a := 0) (k := 3) (by decide) (by decide)
  have h4' : s.getReg .x4 = BitVec.ofNat 64 4096 := h4
  have a0 : (4096 + 112 : Nat) = 4208 := rfl
  refine ⟨_, hs_steps 187 4 b9 (by decide) s hpc ?_, by simp only [Result.toState_pc, b9.res, E.eval]; decide, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  all_goals ev [b9.res, h20, h4', a0, sh3, e4, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  · exact accN0 (by decide) (by decide)
  · exact if_pos trivial
  · rw [if_neg (ha _ (by decide) (by decide))]

end ShrincsGolfCandidate.S2769.Machine.HtS
