import ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers

namespace ShrincsGolfCandidate.Bgs4.Machine.SignGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images (ADDR_DIG)
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

private def bchBlkOk : List (BitVec 32) := [0x00100513#32]
private def bchBlkFail : List (BitVec 32) := [0x00000513#32]

shrincs_block bchSymOk := symRun {} bchBlkOk 0x1000#64 4
shrincs_block bchSymFail := symRun {} bchBlkFail 0x1000#64 4

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem hmsg_gate40_word (ans : BitVec 256) :
    ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))).toNat =
      gate40 ans := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  have hg : gate40 ans < 2 ^ 64 := by unfold gate40 extractGateHi; omega
  suffices h : ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)) =
      BitVec.ofNat 64 (gate40 ans) by
    change ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)).toNat = _
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold gate40 extractGateHi
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h27 : i < 27
  · simp [h27, hi, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega, show 37 + i - 37 = i by omega,
      show ¬ (27 ≤ i) by omega]
  · by_cases h40 : i < 40
    · simp [h27, h40, hi, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show i - 27 < 64 by omega,
        show 51 + (i - 27) < 64 by omega, show i - 27 < 13 by omega,
        show 64 + (51 + (i - 27)) = 115 + (i - 27) by omega]
    · simp [h27, h40, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show ¬ (51 + (i - 27) < 64) by omega,
        show ¬ (i - 27 < 13) by omega]

private theorem hmsg_pos_word (ans : BitVec 256) :
    ((hMsgW0 ans >>> ((55#64 : Word).toNat % 64)).toNat < 416) ↔ (extractPos ans).toNat < POS_LIMIT := by
  change (hMsgW0 ans >>> 55).toNat < 416 ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos POS_LIMIT HT_INST
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

private theorem bgs_tgate_word : (15441834#64 : Word).toNat = T_GATE := by decide

private theorem bgs_lim4_word : (0xffffd7b576743000#64 : Word).toNat = BGS_LIM4 := by decide

/-! ### Compact signer gate -/

private abbrev signGateCode := AutoLayout.SG_CODE_bgs_check_hmsg_compact

private def signGate0 := signGateCode.take 11
private def signGate1 := (signGateCode.drop 11).take 4
private def signGate2 := (signGateCode.drop 15).take 8
private def signGate3 := (signGateCode.drop 23).take 2

shrincs_block signGateSym0 := symRun {} signGate0 0x1000#64 12
shrincs_block signGateSym1 := symRun {} signGate1 0x1000#64 5
shrincs_block signGateSym2 := symRun {} signGate2 0x1000#64 9
shrincs_block signGateSym3 := symRun {} signGate3 0x1000#64 3

private theorem signGateFinish {image : Image} {base : Word}
    (hcode : CodeAt image base signGateCode) (s : MachineState) (ok : Bool)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * (if ok then 25 else 27))) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if ok then 1#64 else 0#64) ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let i : Nat := if ok then 25 else 27
  let res := if ok then bchSymOk.res else bchSymFail.res
  let sub := if ok then bchBlkOk else bchBlkFail
  have hc : CodeAt image (base + BitVec.ofNat 64 (4 * i)) sub := by
    cases ok
    · exact CodeAt.sub hcode 27 1 (by decide)
    · exact CodeAt.sub hcode 25 1 (by decide)
  have hindep : allPcIndep sub = true := by cases ok <;> rfl
  have hr : symRun {} sub 0x1000#64 4 = some res := by cases ok <;> rfl
  have hob : res.obligs s := by cases ok <;> trivial
  have hst := symRun_reloc hr hindep hc s hpc hob
  set u := res.st.toState s (res.pc.eval s + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64))
  have hu : u.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
    cases ok <;> exact bv_reloc_pc base (BitVec.ofNat 64 (4 * i)) 4#64
  have hw : signGateCode[i + 1]? = some 0x00008067#32 := by cases ok <;> rfl
  have hret := Steps.of_ret hcode (i + 1) hw u hu
  have hregs : RegsPreserved [.x10] s u :=
    SymState.regsPreserved (st := res.st) (by cases ok <;> rfl) s _
  have hmem : ∀ a, u.getMem a = s.getMem a :=
    SymState.memEq_of_nil (st := res.st) (by cases ok <;> rfl) s _
  refine ⟨_, Steps.of_eq (hst.trans hret) (by cases ok <;> rfl) (by cases ok <;> rfl), ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [hregs .x1 (by decide)]
  · cases ok <;> rfl
  · exact hregs.trans (setPC_regsPreserved [] u _) (by simp) (by simp)
  · intro a
    rw [MachineState.getMem_setPC, hmem]

/-- The signer keeps the digest base in `t0` and builds the shared W2/W3 limit with two multiplications. -/
theorem bgsCheckHMsgSign_spec {image : Image} {base : Word}
    (hcode : CodeAt image base signGateCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 27 ∧ c ≤ 33 ∧ Steps image s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have finish (u : MachineState) (k c : Nat) (ok : Bool)
      (hs : Steps image s k c u) (hk : k ≤ 25) (hc : c ≤ 31)
      (hp : u.pc = base + BitVec.ofNat 64 (4 * (if ok then 25 else 27)))
      (hg : hmsgGateOk ans ↔ ok = true)
      (hr : RegsPreserved [.x5, .x6, .x7] s u)
      (hm : ∀ a, u.getMem a = s.getMem a) :
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 27 ∧ c ≤ 33 ∧ Steps image s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
        RegsPreserved bgsCheckHMsgClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    obtain ⟨t, hst, hpc, hx10, hregs, hmem⟩ := signGateFinish hcode u ok hp
    refine ⟨_, _, t, by omega, by omega, hs.trans hst, ?_, ?_, ?_, fun a => (hmem a).trans (hm a)⟩
    · rw [hpc, hr .x1 (by decide)]
    · cases ok <;> simp_all
    · exact hr.trans hregs (by decide) (by decide)
  have hsub0 : CodeAt image base signGate0 := by
    simpa [signGate0] using CodeAt.sub hcode 0 11 (by decide)
  have hsub1 : CodeAt image (base + 44#64) signGate1 := CodeAt.sub hcode 11 4 (by decide)
  have hsub2 : CodeAt image (base + 60#64) signGate2 := CodeAt.sub hcode 15 8 (by decide)
  have hsub3 : CodeAt image (base + 92#64) signGate3 := CodeAt.sub hcode 23 2 (by decide)
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hult0 : BitVec.ult ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) 15441834#64 =
      decide (gate40 ans < T_GATE) := by
    rw [bv_ult_eq, hmsg_gate40_word, bgs_tgate_word]
  have ho0 : signGateSym0.res.obligs s := by simp [Result.obligs, signGateSym0.res, Oblig.all]
  have hst0 := symRun_reloc signGateSym0 rfl hsub0 s hpc ho0
  set s1 := signGateSym0.res.st.toState s (signGateSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 :=
    SymState.regsPreserved (st := signGateSym0.res.st) rfl s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil (st := signGateSym0.res.st) rfl s _
  have hx5_1 : s1.getReg .x5 = 0x1000#64 := rfl
  have hpc1 : s1.pc = base + (if gate40 ans < T_GATE then 44#64 else 108#64) := by
    simp only [s1, SymState.toState_pc, signGateSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1']
    rw [hult0]
    by_cases h : gate40 ans < T_GATE
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 44#64
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 108#64
  by_cases hg : gate40 ans < T_GATE
  swap
  · exact finish s1 11 11 false hst0 (by decide) (by decide) (by simpa [hg] using hpc1)
      (by simp [hmsgGateOk, hg]) hregs1 hmem1
  have hu1 : signGateSym1.res.obligs s1 := by
    simp [Result.obligs, signGateSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5_1]
    decide
  have hst1 := symRun_reloc signGateSym1 rfl hsub1 s1 (by simpa [hg] using hpc1) hu1
  set s2 := signGateSym1.res.st.toState s1
    (signGateSym1.res.pc.eval s1 + (base + 44#64 - 0x1000#64))
  have hregs2 : RegsPreserved [.x5, .x6, .x7] s s2 :=
    hregs1.trans (SymState.regsPreserved (st := signGateSym1.res.st) (clob := [.x6, .x7]) rfl s1 _) (by decide) (by decide)
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := signGateSym1.res.st) rfl s1 _ a).trans (hmem1 a)
  have hx5_2 : s2.getReg .x5 = 0x1000#64 := by
    exact (SymState.regsPreserved (st := signGateSym1.res.st) (clob := [.x6, .x7]) rfl s1 _ .x5 (by decide)).trans hx5_1
  have hm0_1 : s1.getMem 0x1240#64 = hMsgW0 ans := (hmem1 _).trans hm0'
  have huPos : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
      decide ((extractPos ans).toNat < POS_LIMIT) := by
    rw [bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
    exact decide_eq_decide.mpr (hmsg_pos_word ans)
  have hpc2 : s2.pc = base + (if (extractPos ans).toNat < POS_LIMIT then 60#64 else 108#64) := by
    simp only [s2, SymState.toState_pc, signGateSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx5_1,
      show (0x1000#64 : Word) + 576#64 = 0x1240#64 from rfl, hm0_1]
    rw [huPos]
    by_cases h : (extractPos ans).toNat < POS_LIMIT
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 44#64 16#64
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base 44#64 64#64
  by_cases hp : (extractPos ans).toNat < POS_LIMIT
  swap
  · exact finish s2 15 15 false (hst0.trans hst1) (by decide) (by decide) (by simpa [hp] using hpc2)
      (by simp [hmsgGateOk, hp]) hregs2 hmem2
  have ho2 : signGateSym2.res.obligs s2 := by
    simp [Result.obligs, signGateSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5_2]
    decide
  have hst2 := symRun_reloc signGateSym2 rfl hsub2 s2 (by simpa [hp] using hpc2) ho2
  set s3 := signGateSym2.res.st.toState s2
    (signGateSym2.res.pc.eval s2 + (base + 60#64 - 0x1000#64))
  have hr2 : RegsPreserved [.x6, .x7] s2 s3 := SymState.regsPreserved (st := signGateSym2.res.st) rfl s2 _
  have hregs3 : RegsPreserved [.x5, .x6, .x7] s s3 := hregs2.trans hr2 (by decide) (by decide)
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := signGateSym2.res.st) rfl s2 _ a).trans (hmem2 a)
  have hx5_3 := (hr2 .x5 (by decide)).trans hx5_2
  have hx7_3 : s3.getReg .x7 = 0xffffd7b576743000#64 := rfl
  have hm2_2 : s2.getMem 0x1250#64 = hMsgW2 ans := (hmem2 _).trans hm2
  have hult (w : Word) : BitVec.ult w 0xffffd7b576743000#64 = decide (w.toNat < BGS_LIM4) := by
    rw [bv_ult_eq, bgs_lim4_word]
  have hpc3 : s3.pc = base + (if (hMsgW2 ans).toNat < BGS_LIM4 then 92#64 else 108#64) := by
    simp only [s3, SymState.toState_pc, signGateSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx5_2,
      show (0x1000#64 : Word) + 592#64 = 0x1250#64 from rfl, hm2_2]
    rw [hult]
    by_cases h : (hMsgW2 ans).toNat < BGS_LIM4
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 60#64 32#64
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base 60#64 48#64
  by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
  swap
  · exact finish s3 23 29 false ((hst0.trans hst1).trans hst2) (by decide) (by decide) (by simpa [hw2] using hpc3)
      (by simp [hmsgGateOk, hw2]) hregs3 hmem3
  have ho3 : signGateSym3.res.obligs s3 := by
    simp [Result.obligs, signGateSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5_3]
    decide
  have hst3 := symRun_reloc signGateSym3 rfl hsub3 s3 (by simpa [hw2] using hpc3) ho3
  set s4 := signGateSym3.res.st.toState s3
    (signGateSym3.res.pc.eval s3 + (base + 92#64 - 0x1000#64))
  have hr3 : RegsPreserved [.x6] s3 s4 := SymState.regsPreserved (st := signGateSym3.res.st) rfl s3 _
  have hregs4 : RegsPreserved [.x5, .x6, .x7] s s4 := hregs3.trans hr3 (by decide) (by decide)
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := signGateSym3.res.st) rfl s3 _ a).trans (hmem3 a)
  have hm3_3 : s3.getMem 0x1258#64 = hMsgW3 ans := (hmem3 _).trans hm3
  have hpc4 : s4.pc = base + (if (hMsgW3 ans).toNat < BGS_LIM4 then 100#64 else 108#64) := by
    simp only [s4, SymState.toState_pc, signGateSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx5_3, hx7_3,
      show (0x1000#64 : Word) + 600#64 = 0x1258#64 from rfl, hm3_3]
    rw [hult]
    by_cases h : (hMsgW3 ans).toNat < BGS_LIM4
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 92#64 8#64
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc base 92#64 16#64
  by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
  · exact finish s4 25 31 true (((hst0.trans hst1).trans hst2).trans hst3) (by decide) (by decide) (by simpa [hw3] using hpc4)
      (by simp [hmsgGateOk, hg, hp, hw2, hw3]) hregs4 hmem4
  · exact finish s4 25 31 false (((hst0.trans hst1).trans hst2).trans hst3) (by decide) (by decide) (by simpa [hw3] using hpc4)
      (by simp [hmsgGateOk, hw3]) hregs4 hmem4

end ShrincsGolfCandidate.Bgs4.Machine.SignGate
