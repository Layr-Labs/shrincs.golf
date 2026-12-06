import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 5: `wots_eval_digest` (`CODE_wots_eval_digest`, 66 insns)
    ============================================================================ -/

/-- Decoded WOTS+C digits for layer `l` stored in `ADDR_WOTS_DIG[0..htL l - 1]`. -/
def WotsDigInMem (s : MachineState) (l : Fin 4) (lo hi : Word) : Prop :=
  ∀ c : Fin (htL l),
    s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) = BitVec.ofNat 64 (extractDigitC l lo hi c)

private def wedBlk0 : List (BitVec 32) := CODE_wots_eval_digest.take 20
private def wedBlk1 : List (BitVec 32) := (CODE_wots_eval_digest.drop 20).take 5
private def wedBlk2a : List (BitVec 32) := (CODE_wots_eval_digest.drop 25).take 6
private def wedBlk2b : List (BitVec 32) := (CODE_wots_eval_digest.drop 31).take 1
private def wedBlk3 : List (BitVec 32) := (CODE_wots_eval_digest.drop 32).take 1
private def wedBlkExt : List (BitVec 32) := (CODE_wots_eval_digest.drop 33).take 7
private def wedBlkLo : List (BitVec 32) := (CODE_wots_eval_digest.drop 40).take 7
private def wedBlkHiInit : List (BitVec 32) := (CODE_wots_eval_digest.drop 47).take 1
private def wedBlkHi : List (BitVec 32) := (CODE_wots_eval_digest.drop 48).take 7
private def wedBlkChkS : List (BitVec 32) := (CODE_wots_eval_digest.drop 55).take 2
private def wedBlkChkW : List (BitVec 32) := (CODE_wots_eval_digest.drop 57).take 2
private def wedBlkOk : List (BitVec 32) := (CODE_wots_eval_digest.drop 59).take 3
private def wedBlkFail : List (BitVec 32) := (CODE_wots_eval_digest.drop 63).take 2

shrincs_block wedSym0 := symRun {} wedBlk0 0x1000#64 25
shrincs_block wedSym1 := symRun {} wedBlk1 0x1000#64 8
shrincs_block wedSym2a := symRun {} wedBlk2a 0x1000#64 10
shrincs_block wedSym2b := symRun {} wedBlk2b 0x1000#64 4
shrincs_block wedSym3 := symRun {} wedBlk3 0x1000#64 4
shrincs_block wedSymExt := symRun {} wedBlkExt 0x1000#64 10
shrincs_block wedSymLo := symRun {} wedBlkLo 0x1000#64 10
shrincs_block wedSymHiInit := symRun {} wedBlkHiInit 0x1000#64 4
shrincs_block wedSymHi := symRun {} wedBlkHi 0x1000#64 10
shrincs_block wedSymChkS := symRun {} wedBlkChkS 0x1000#64 4
shrincs_block wedSymChkW := symRun {} wedBlkChkW 0x1000#64 4
shrincs_block wedSymOk := symRun {} wedBlkOk 0x1000#64 6
shrincs_block wedSymFail := symRun {} wedBlkFail 0x1000#64 4

private theorem wedIndep0 : allPcIndep wedBlk0 = true := by decide
private theorem wedIndep1 : allPcIndep wedBlk1 = true := by decide
private theorem wedIndep2a : allPcIndep wedBlk2a = true := by decide
private theorem wedIndep2b : allPcIndep wedBlk2b = true := by decide
private theorem wedIndep3 : allPcIndep wedBlk3 = true := by decide
private theorem wedIndepExt : allPcIndep wedBlkExt = true := by decide
private theorem wedIndepLo : allPcIndep wedBlkLo = true := by decide
private theorem wedIndepHiInit : allPcIndep wedBlkHiInit = true := by decide
private theorem wedIndepHi : allPcIndep wedBlkHi = true := by decide
private theorem wedIndepChkS : allPcIndep wedBlkChkS = true := by decide
private theorem wedIndepChkW : allPcIndep wedBlkChkW = true := by decide
private theorem wedIndepOk : allPcIndep wedBlkOk = true := by decide
private theorem wedIndepFail : allPcIndep wedBlkFail = true := by decide

private theorem wedMemNil0 : wedSym0.res.st.mem = [] := rfl
private theorem wedMemNil1 : wedSym1.res.st.mem = [] := rfl
private theorem wedMemNil2a : wedSym2a.res.st.mem = [] := rfl
private theorem wedMemNil2b : wedSym2b.res.st.mem = [] := rfl
private theorem wedMemNil3 : wedSym3.res.st.mem = [] := rfl
private theorem wedMemNilExt : wedSymExt.res.st.mem = [] := rfl
private theorem wedMemNilHiInit : wedSymHiInit.res.st.mem = [] := rfl
private theorem wedMemNilChkS : wedSymChkS.res.st.mem = [] := rfl
private theorem wedMemNilChkW : wedSymChkW.res.st.mem = [] := rfl
private theorem wedMemNilFail : wedSymFail.res.st.mem = [] := rfl

def wotsEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem wed_lo_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_eval_digest) (l : Fin 4) (r0 : Nat) (hr0 : r0 < 2 ^ 64) :
    ∀ (rem i pref : Nat) (_hi : i + rem = htLLo l) (_hpos : 0 < rem)
      (_hpref : pref ≤ i * htW l) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 40) →
      s.getReg .x28 = BitVec.ofNat 64 (r0 / htW l ^ i) →
      s.getReg .x15 = BitVec.ofNat 64 (htW l) →
      s.getReg .x16 = BitVec.ofNat 64 (htLLo l) →
      s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i) →
      s.getReg .x31 = BitVec.ofNat 64 pref →
      s.getReg .x13 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
        t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * htLLo l) ∧
        t.getReg .x31 = BitVec.ofNat 64 (pref + ∑ j ∈ Finset.range rem, baseWDigit (htW l) r0 (i + j)) ∧
        (∀ j : Nat, j < rem →
          t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + j))) =
            BitVec.ofNat 64 (baseWDigit (htW l) r0 (i + j))) ∧
        RegsPreserved [.x6, .x13, .x28, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * htLLo l)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro i pref hi _ hpref s hpc h28 h15 h16 h30 h31 h13
    have hllo_le : htLLo l ≤ 11 := by fin_cases l <;> decide
    have hw_lt : htW l < 2 ^ 64 := by fin_cases l <;> decide
    have hw_pos : 0 < htW l := htW_pos l
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) wedBlkLo := by
      simpa [wedBlkLo] using CodeAt.sub hcode 40 7 (by decide)
    have hobl : wedSymLo.res.obligs s := by
      simp only [Result.obligs, wedSymLo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;>
        (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc wedSymLo wedIndepLo hsub s hpc hobl
    set s1 := wedSymLo.res.st.toState s (wedSymLo.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s s1 := SymState.regsPreserved (by decide) s _
    have hmem_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1)) (by simp)
      simp only [wedSymLo.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h30, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hr0_div_lt : r0 / htW l ^ i < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr0
    have hdig : rv64_remu (BitVec.ofNat 64 (r0 / htW l ^ i)) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (baseWDigit (htW l) r0 i) :=
      rv64_remu_ofNat _ _ hr0_div_lt hw_pos hw_lt
    have hqnext : rv64_divu (BitVec.ofNat 64 (r0 / htW l ^ i)) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (r0 / htW l ^ (i + 1)) := by
      rw [rv64_divu_ofNat _ _ hr0_div_lt hw_pos hw_lt, Nat.div_div_eq_div_mul, ← pow_succ]
    have hs1_slot : s1.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (baseWDigit (htW l) r0 i) := by
      simp only [hs1, SymState.toState_getMem, wedSymLo.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h28, h15, h30, BitVec.add_zero, ↓reduceIte, hdig]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (r0 / htW l ^ (i + 1)) := by
      simp only [hs1, SymState.toState_getReg, wedSymLo.res, RegFile.get, E.eval, BinOp.eval, h28, h15, hqnext]
    have hs1_30 : s1.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + 1)) := by
      simp only [hs1, SymState.toState_getReg, wedSymLo.res, RegFile.get, E.eval, BinOp.eval, h30]
      rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit (htW l) r0 i) := by
      simp only [hs1, SymState.toState_getReg, wedSymLo.res, RegFile.get, E.eval, BinOp.eval, h28, h15, h31, hdig,
        bv_ofNat_add]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs1, SymState.toState_getReg, wedSymLo.res, RegFile.get, E.eval, BinOp.eval, h13, bv_ofNat_add]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htLLo l)) = decide (i + 1 < htLLo l) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 47) := by
        simp only [hs1, SymState.toState_pc, wedSymLo.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16,
          hcmp, show ¬ (i + 1 < htLLo l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hst (by decide) (by decide), hs1_pc,
        by simpa [show i + 1 = htLLo l by omega] using hs1_30,
        by simpa using hs1_31, ?_, hreg, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_slot
      · exact hmem_out.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * htLLo l) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [hs1, SymState.toState_pc, wedSymLo.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16,
          hcmp, show i + 1 < htLLo l by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hdig_lt : baseWDigit (htW l) r0 i < htW l := Nat.mod_lt _ hw_pos
      obtain ⟨t, hstT, htpc, ht30, ht31, htmem, hreg1T, hmem1T⟩ :=
        ih (i + 1) (pref + baseWDigit (htW l) r0 i) (by omega) (by omega)
          (by rw [Nat.succ_mul]; omega) s1 hs1_pc hs1_28
          (by rw [hreg .x15 (by decide), h15]) (by rw [hreg .x16 (by decide), h16])
          hs1_30 hs1_31 hs1_13
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [wedSymLo.res]; omega) (by simp [wedSymLo.res]; omega),
        htpc, ht30, ?_, ?_, hreg.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
      · rw [ht31]; congr 1
        conv_rhs => rw [Finset.sum_range_succ']
        rw [Nat.add_zero, Nat.add_comm (∑ k ∈ Finset.range (m' + 1), _), ← Nat.add_assoc]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1; omega
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hmem1T _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega)]
          exact hs1_slot
        | succ j' =>
          have h1 := htmem j' (by omega)
          simpa only [show i + (j' + 1) = i + 1 + j' by omega] using h1
      · refine (hmem_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * htLLo l) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * htLLo l) (by simp); omega

private theorem wed_hi_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_eval_digest) (l : Fin 4) (r1 : Nat) (hr1 : r1 < 2 ^ 64) :
    ∀ (rem i pref : Nat) (_hi : i + rem = htLHiC l) (_hpos : 0 < rem)
      (_hpref : pref ≤ (htLLo l + i) * htW l) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 48) →
      s.getReg .x29 = BitVec.ofNat 64 (r1 / htW l ^ i) →
      s.getReg .x15 = BitVec.ofNat 64 (htW l) →
      s.getReg .x17 = BitVec.ofNat 64 (htLHiC l) →
      s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htLLo l + i)) →
      s.getReg .x31 = BitVec.ofNat 64 pref →
      s.getReg .x13 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 55) ∧
        t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) ∧
        t.getReg .x31 = BitVec.ofNat 64 (pref + ∑ j ∈ Finset.range rem, baseWDigit (htW l) r1 (i + j)) ∧
        (∀ j : Nat, j < rem →
          t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htLLo l + i + j))) =
            BitVec.ofNat 64 (baseWDigit (htW l) r1 (i + j))) ∧
        RegsPreserved [.x6, .x13, .x29, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i), ADDR_WOTS_DIG.toNat + 8 * (htL l - 1))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro i pref hi _ hpref s hpc h29 h15 h17 h30 h31 h13
    have hL_eq := htL_eq l
    have hL_le := htL_le_23 l
    have hw_lt : htW l < 2 ^ 64 := by fin_cases l <;> decide
    have hw_pos : 0 < htW l := htW_pos l
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) wedBlkHi := by
      simpa [wedBlkHi] using CodeAt.sub hcode 48 7 (by decide)
    have hobl : wedSymHi.res.obligs s := by
      simp only [Result.obligs, wedSymHi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30,
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;>
        (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc wedSymHi wedIndepHi hsub s hpc hobl
    set s1 := wedSymHi.res.st.toState s (wedSymHi.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hs1
    have hreg : RegsPreserved [.x6, .x13, .x29, .x30, .x31] s s1 := SymState.regsPreserved (by decide) s _
    have hmem_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i),
        ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i + 1))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i), ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i + 1)) (by simp)
      simp only [wedSymHi.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h30, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hr1_div_lt : r1 / htW l ^ i < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr1
    have hdig : rv64_remu (BitVec.ofNat 64 (r1 / htW l ^ i)) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (baseWDigit (htW l) r1 i) :=
      rv64_remu_ofNat _ _ hr1_div_lt hw_pos hw_lt
    have hqnext : rv64_divu (BitVec.ofNat 64 (r1 / htW l ^ i)) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (r1 / htW l ^ (i + 1)) := by
      rw [rv64_divu_ofNat _ _ hr1_div_lt hw_pos hw_lt, Nat.div_div_eq_div_mul, ← pow_succ]
    have hs1_slot : s1.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htLLo l + i))) =
        BitVec.ofNat 64 (baseWDigit (htW l) r1 i) := by
      simp only [hs1, SymState.toState_getMem, wedSymHi.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h29, h15, h30, BitVec.add_zero, ↓reduceIte, hdig]
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (r1 / htW l ^ (i + 1)) := by
      simp only [hs1, SymState.toState_getReg, wedSymHi.res, RegFile.get, E.eval, BinOp.eval, h29, h15, hqnext]
    have hs1_30 : s1.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htLLo l + (i + 1))) := by
      simp only [hs1, SymState.toState_getReg, wedSymHi.res, RegFile.get, E.eval, BinOp.eval, h30]
      rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit (htW l) r1 i) := by
      simp only [hs1, SymState.toState_getReg, wedSymHi.res, RegFile.get, E.eval, BinOp.eval, h29, h15, h31, hdig,
        bv_ofNat_add]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs1, SymState.toState_getReg, wedSymHi.res, RegFile.get, E.eval, BinOp.eval, h13, bv_ofNat_add]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 (htLHiC l)) = decide (i + 1 < htLHiC l) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases m with
    | zero =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 55) := by
        simp only [hs1, SymState.toState_pc, wedSymHi.res, E.eval, BinOp.eval, CmpOp.eval, h13, h17,
          hcmp, show ¬ (i + 1 < htLHiC l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hst (by decide) (by decide), hs1_pc,
        by simpa [show htLLo l + (i + 1) = htL l - 1 by omega] using hs1_30,
        by simpa using hs1_31, ?_, hreg, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_slot
      · exact hmem_out.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i), ADDR_WOTS_DIG.toNat + 8 * (htL l - 1)) (by simp); omega)
    | succ m' =>
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 48) := by
        simp only [hs1, SymState.toState_pc, wedSymHi.res, E.eval, BinOp.eval, CmpOp.eval, h13, h17,
          hcmp, show i + 1 < htLHiC l by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hdig_lt : baseWDigit (htW l) r1 i < htW l := Nat.mod_lt _ hw_pos
      obtain ⟨t, hstT, htpc, ht30, ht31, htmem, hreg1T, hmem1T⟩ :=
        ih (i + 1) (pref + baseWDigit (htW l) r1 i) (by omega) (by omega)
          (by rw [show htLLo l + (i + 1) = (htLLo l + i) + 1 by omega, Nat.succ_mul]; omega)
          s1 hs1_pc hs1_29 (by rw [hreg .x15 (by decide), h15]) (by rw [hreg .x17 (by decide), h17])
          hs1_30 hs1_31 hs1_13
      refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [wedSymHi.res]; omega) (by simp [wedSymHi.res]; omega),
        htpc, ht30, ?_, ?_, hreg.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
      · rw [ht31]; congr 1
        conv_rhs => rw [Finset.sum_range_succ']
        rw [Nat.add_zero, Nat.add_comm (∑ k ∈ Finset.range (m' + 1), _), ← Nat.add_assoc]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1; omega
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hmem1T _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega)]
          exact hs1_slot
        | succ j' =>
          have h1 := htmem j' (by omega)
          have hidx1 : htLLo l + i + (j' + 1) = htLLo l + (i + 1) + j' := by omega
          have hidx2 : i + (j' + 1) = i + 1 + j' := by omega
          rw [hidx1, hidx2]; exact h1
      · refine (hmem_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i), ADDR_WOTS_DIG.toNat + 8 * (htL l - 1)) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htLLo l + i), ADDR_WOTS_DIG.toNat + 8 * (htL l - 1)) (by simp); omega

private theorem carryPrefix_eq_split (l : Fin 4) (lo hi : Word) :
    carryPrefix l lo hi =
      (∑ j ∈ Finset.range (htLLo l), baseWDigit (htW l) (lo.toNat % htLimLo l) j) +
      (∑ j ∈ Finset.range (htLHiC l), baseWDigit (htW l) (hi.toNat % htLimHiC l) j) := by
  have hL := htL_eq l
  unfold carryPrefix
  rw [show htL l - 1 = htLLo l + htLHiC l by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [carryDigit, Finset.mem_range.mp hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [carryDigit, show ¬ (htLLo l + j < htLLo l) by omega]

private theorem carryPrefix_lt_bound (l : Fin 4) (lo hi : Word) :
    carryPrefix l lo hi ≤ (htL l - 1) * htW l := by
  have hL := htL_eq l
  calc carryPrefix l lo hi
      ≤ ∑ _c ∈ Finset.range (htL l - 1), htW l :=
        Finset.sum_le_sum fun c _ => le_of_lt (carryDigit_lt l lo hi c)
    _ = (htL l - 1) * htW l := by simp

/-- Full specification of `wots_eval_digest` (`CODE_wots_eval_digest`, 66 insns). -/
theorem wotsEvalDigest_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_eval_digest) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base) (l : Fin 4)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (_hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ 210 ∧ cyc ≤ 680 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t := by
  intro w acc
  have hlt_ll : htLimLo l < 2 ^ 64 := htLimLo_lt l
  have hpos_ll : 0 < htLimLo l := htLimLo_pos l
  have hlt_lh : htLimHiC l < 2 ^ 64 := by fin_cases l <;> decide
  have hpos_lh : 0 < htLimHiC l := htLimHiC_pos l
  have hlt_R : htR l < 2 ^ 64 := by fin_cases l <;> decide
  have hR_le : htR l ≤ 1024 := by fin_cases l <;> decide
  have hlt_Q1 : htQ1 l < 2 ^ 64 := by fin_cases l <;> decide
  have hlt_S : htTargetSum l < 2 ^ 64 := by fin_cases l <;> decide
  have hlt_W : htW l < 2 ^ 64 := by fin_cases l <;> decide
  have hL_le := htL_le_23 l
  have hL_eq := htL_eq l
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hhtBase : 0xfffcb0#64 + (BitVec.ofNat 64 l.val <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    apply BitVec.eq_of_toNat_eq
    have := l.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat l.val 7 (by decide) (by omega)]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hhtBase' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [BitVec.add_comm]; exact hhtBase
  have hhtOff : ∀ (f : Fin 16),
      DATA_BASE + BitVec.ofNat 64 (128 * l.val) + BitVec.ofNat 64 (8 * f.val) =
        DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val) := fun f => by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hhtOff' : ∀ (f : Fin 16),
      (BitVec.ofNat 64 l.val <<< 7) + BitVec.ofNat 64 (0xfffcb0 + 8 * f.val) =
        DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val) := fun f => by
    apply BitVec.eq_of_toNat_eq
    have := l.isLt; have := f.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat l.val 7 (by decide) (by omega)]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hhtOff6' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffce0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 6) :=
    hhtOff' ⟨6, by decide⟩
  have hhtOff8' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcf0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 8) :=
    hhtOff' ⟨8, by decide⟩
  have hhtOff3 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 24#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3) :=
    hhtOff ⟨3, by decide⟩
  have hhtOff4 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 32#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4) :=
    hhtOff ⟨4, by decide⟩
  have hhtOff5 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 40#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5) :=
    hhtOff ⟨5, by decide⟩
  have hhtOff7 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 56#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 7) :=
    hhtOff ⟨7, by decide⟩
  have hhtOff9 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 72#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9) :=
    hhtOff ⟨9, by decide⟩
  have hhtOff10 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 80#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10) :=
    hhtOff ⟨10, by decide⟩
  have hhtOff11 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) :=
    hhtOff ⟨11, by decide⟩
  have hfailFrom : ∀ (u : MachineState), u.pc = base + BitVec.ofNat 64 (4 * 63) →
      ∃ t, Steps image u 3 3 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧
        RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := fun u hupc => by
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) wedBlkFail := by
      simpa [wedBlkFail] using CodeAt.sub hcode 63 2 (by decide)
    have hstF := symRun_reloc wedSymFail wedIndepFail hsubF u hupc
      (by simp [Result.obligs, wedSymFail.res, Oblig.all])
    set u1 := wedSymFail.res.st.toState u (wedSymFail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 65) := by
      simp only [hu1, SymState.toState_pc, wedSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregF : RegsPreserved [.x10, .x11] u u1 := SymState.regsPreserved (by decide) u _
    have hmemF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil wedMemNilFail u _
    have hret := Steps.of_ret hcode 65 rfl u1 hu1_pc
    refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstF.trans hret) rfl rfl,
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregF .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; simp [hu1, wedSymFail.res, RegFile.get, E.eval],
      by rw [MachineState.getReg_setPC]; simp [hu1, wedSymFail.res, RegFile.get, E.eval],
      fun r hr => by rw [MachineState.getReg_setPC, hregF r hr],
      fun a => by rw [MachineState.getMem_setPC, hmemF a]⟩
  -- Helper: merkleWords(ans).2
  have hw1_def : ans.extractLsb' 0 64 = w.1 := rfl
  have hw2_eq : ((ans.extractLsb' 64 64 <<< 5) >>> 5) |||
      (rv64_remu (ans.extractLsb' 128 64) 19#64 <<< 59) = w.2 := by
    rw [loNodeM_hi_rv64, quintOf_rv64]; rfl
  -- Block 0 (`[0..19]`): merkleWords + `q0 = lo / limLo`, `r0 = lo % limLo`, check `q0 < R`
  have hsub0 : CodeAt image base wedBlk0 := by simpa [wedBlk0] using CodeAt.sub hcode 0 20 (by decide)
  have hobl0 : wedSym0.res.obligs s := by
    simp only [Result.obligs, wedSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    fin_cases l <;> decide
  have hst0 := symRun_reloc wedSym0 wedIndep0 hsub0 s hpc hobl0
  set s1 := wedSym0.res.st.toState s (wedSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wedMemNil0 s _
  have hlimLo : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 6)) = BitVec.ofNat 64 (htLimLo l) := by
    simpa [htParamField] using hro.htParam l ⟨6, by decide⟩
  have hR_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 8)) = BitVec.ofNat 64 (htR l) := by
    simpa [htParamField] using hro.htParam l ⟨8, by decide⟩
  have hq0_eq : rv64_divu w.1 (BitVec.ofNat 64 (htLimLo l)) = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hlt_ll]; omega),
      bv_ofNat_toNat_of_lt hlt_ll, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.1.isLt)]
  have hr0_eq : rv64_remu w.1 (BitVec.ofNat 64 (htLimLo l)) = BitVec.ofNat 64 (w.1.toNat % htLimLo l) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hlt_ll]; omega),
      bv_ofNat_toNat_of_lt hlt_ll, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hpos_ll) hlt_ll)]
  have hcmp0 : (!(BitVec.ofNat 64 (w.1.toNat / htLimLo l)).ult (BitVec.ofNat 64 (htR l))) =
      decide (htR l ≤ w.1.toNat / htLimLo l) := by
    rw [bv_uge_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.1.isLt), bv_ofNat_toNat_of_lt hlt_R]
  by_cases hq0 : w.1.toNat / htLimLo l < htR l
  · -- Passed `q0 < R` -> Block 1 (`[20..24]`): `q1 = hi / limHiC`, `r1 = hi % limHiC`, check `q1 < Q1`
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hs1, SymState.toState_pc, wedSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        ha0, hsh7, hhtBase, hhtBase', hhtOff6', hhtOff8',
        show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hR_mem, hq0_eq, hcmp0,
        show ¬ (htR l ≤ w.1.toNat / htLimLo l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hs1_5 : s1.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval,
        ha0, hsh7, hhtBase, hhtBase']
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (htR l) := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hsh7, hhtOff8', hR_mem]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (w.1.toNat % htLimLo l) := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hsh7, hhtOff6', show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hr0_eq]
    have hs1_29 : s1.getReg .x29 = w.2 := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl,
        show (0x1050#64 : Word) = ADDR_HOUT + 16#64 from rfl,
        hm1, hm2, show (5#64 : Word).toNat % 64 = 5 from rfl,
        show (59#64 : Word).toNat % 64 = 59 from rfl, hw2_eq]
    have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hsh7, hhtOff6', show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hq0_eq]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) wedBlk1 := by
      simpa [wedBlk1] using CodeAt.sub hcode 20 5 (by decide)
    have hobl1 : wedSym1.res.obligs s1 := by
      simp only [Result.obligs, wedSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5]
      fin_cases l <;> decide
    have hst1 := symRun_reloc wedSym1 wedIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := wedSym1.res.st.toState s1 (wedSym1.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs2
    have hreg1 : RegsPreserved [.x6, .x13, .x29, .x31] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil wedMemNil1 s1 _
    have hlimHi : s1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 7)) = BitVec.ofNat 64 (htLimHiC l) := by
      rw [hmem0]; simpa [htParamField] using hro.htParam l ⟨7, by decide⟩
    have hQ1_mem : s1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9)) = BitVec.ofNat 64 (htQ1 l) := by
      rw [hmem0]; simpa [htParamField] using hro.htParam l ⟨9, by decide⟩
    have hq1_eq : rv64_divu w.2 (BitVec.ofNat 64 (htLimHiC l)) = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_divu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hlt_lh]; omega),
        bv_ofNat_toNat_of_lt hlt_lh, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.2.isLt)]
    have hr1_eq : rv64_remu w.2 (BitVec.ofNat 64 (htLimHiC l)) = BitVec.ofNat 64 (w.2.toNat % htLimHiC l) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hlt_lh]; omega),
        bv_ofNat_toNat_of_lt hlt_lh, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hpos_lh) hlt_lh)]
    have hcmp1 : (!(BitVec.ofNat 64 (w.2.toNat / htLimHiC l)).ult (BitVec.ofNat 64 (htQ1 l))) =
        decide (htQ1 l ≤ w.2.toNat / htLimHiC l) := by
      rw [bv_uge_eq, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.2.isLt), bv_ofNat_toNat_of_lt hlt_Q1]
    by_cases hq1 : w.2.toNat / htLimHiC l < htQ1 l
    · -- Passed `q1 < Q1` -> Block 2a (`[25..30]`): `a4 = payloadC`, check `payload < 2^P`
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 25) := by
        simp only [hs2, SymState.toState_pc, wedSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_5, hs1_29, hhtOff7, hhtOff9, hlimHi, hQ1_mem, hq1_eq, hcmp1,
          show ¬ (htQ1 l ≤ w.2.toNat / htLimHiC l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hpay_lt : payloadC l w.1 w.2 < 2 ^ 64 := by
        have h1 : htR l * htQ1 l ≤ 16384 := by fin_cases l <;> decide
        have h3 : htR l * (w.2.toNat / htLimHiC l) ≤ htR l * htQ1 l := Nat.mul_le_mul_left _ (le_of_lt hq1)
        unfold payloadC; omega
      have hs2_5 : s2.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
        rw [hreg1 .x5 (by decide), hs1_5]
      have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (htR l) := by rw [hreg1 .x7 (by decide), hs1_7]
      have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by rw [hreg1 .x30 (by decide), hs1_30]
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
        simp only [hs2, SymState.toState_getReg, wedSym1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hs1_5, hs1_29, hhtOff7, hlimHi, hq1_eq]
      have hs2_11 : s2.getReg .x11 = if checkTarget then 1#64 else 0#64 := by
        rw [hreg1 .x11 (by decide), hreg0 .x11 (by decide), ha1]
      have hP_mem : s2.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
        rw [hmem1, hmem0]; simpa [htParamField] using hro.htParam l ⟨11, by decide⟩
      have hsub2a : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) wedBlk2a := by
        simpa [wedBlk2a] using CodeAt.sub hcode 25 6 (by decide)
      have hobl2a : wedSym2a.res.obligs s2 := by
        simp only [Result.obligs, wedSym2a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_5]
        fin_cases l <;> decide
      have hst2a := symRun_reloc wedSym2a wedIndep2a hsub2a s2 hs2_pc hobl2a
      set s2a := wedSym2a.res.st.toState s2 (wedSym2a.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs2a
      have hreg2a : RegsPreserved [.x6, .x7, .x14] s2 s2a := SymState.regsPreserved (by decide) s2 _
      have hmem2a : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil wedMemNil2a s2 _
      have hpay_bv : BitVec.ofNat 64 (htR l) * BitVec.ofNat 64 (w.2.toNat / htLimHiC l) +
          BitVec.ofNat 64 (w.1.toNat / htLimLo l) = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        unfold payloadC at hpay_lt ⊢
        have hm_lt : htR l * (w.2.toNat / htLimHiC l) < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_left _ _) hpay_lt
        rw [Nat.mod_eq_of_lt hlt_R, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.2.isLt),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.1.isLt),
          Nat.mod_eq_of_lt hm_lt,
          Nat.mod_eq_of_lt (by rw [Nat.add_comm]; exact hpay_lt),
          Nat.mod_eq_of_lt hpay_lt, Nat.add_comm]
      have h2P_bv : (1#64 : Word) <<< ((BitVec.ofNat 64 (htP l)).toNat % 64) = BitVec.ofNat 64 (2 ^ htP l) := by
        fin_cases l <;> decide
      have h2P_lt : 2 ^ htP l < 2 ^ 64 := by fin_cases l <;> decide
      have hcmpP : (!(BitVec.ofNat 64 (payloadC l w.1 w.2)).ult (BitVec.ofNat 64 (2 ^ htP l))) =
          decide (2 ^ htP l ≤ payloadC l w.1 w.2) := by
        rw [bv_uge_eq, bv_ofNat_toNat_of_lt hpay_lt, bv_ofNat_toNat_of_lt h2P_lt]
      by_cases hpayP : payloadC l w.1 w.2 < 2 ^ htP l
      · -- Passed `payload < 2^P` -> Block 2b (`[31]`): `beqz a1, wed_extract`
        have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [hs2a, SymState.toState_pc, wedSym2a.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs2_5, hs2_7, hs2_30, hs2_31, hhtOff11, hP_mem, hpay_bv, h2P_bv, hcmpP,
            show ¬ (2 ^ htP l ≤ payloadC l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub2b : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) wedBlk2b := by
          simpa [wedBlk2b] using CodeAt.sub hcode 31 1 (by decide)
        have hst2b := symRun_reloc wedSym2b wedIndep2b hsub2b s2a hs2a_pc
          (by simp [Result.obligs, wedSym2b.res, Oblig.all])
        set s3 := wedSym2b.res.st.toState s2a (wedSym2b.res.pc.eval s2a + ((base + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs3
        have hreg2b : RegsPreserved [] s2a s3 := SymState.regsPreserved (by decide) s2a _
        have hmem2b : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil wedMemNil2b s2a _
        have hst2 := hst2a.trans hst2b
        have hreg2 : RegsPreserved [.x6, .x7, .x14] s2 s3 := fun r hr => by
          rw [hreg2b r (by simp), hreg2a r hr]
        have hmem2 : ∀ a, s3.getMem a = s2.getMem a := fun a => by rw [hmem2b a, hmem2a a]
        have hs2a_11 : s2a.getReg .x11 = if checkTarget then 1#64 else 0#64 := by
          rw [hreg2a .x11 (by decide), hs2_11]
        have hs3_14 : s3.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
          rw [hreg2b .x14 (by simp)]
          simp only [hs2a, SymState.toState_getReg, wedSym2a.res, RegFile.get, E.eval, BinOp.eval,
            hs2_7, hs2_31, hs2_30, hpay_bv]
        -- Step `[32]` if `checkTarget = true`, else jump directly to `[33]`
        have htargetOk : (checkTarget = true → payloadC l w.1 w.2 = target) →
            ∃ stT cycT s4, stT ≤ 1 ∧ cycT ≤ 1 ∧ Steps image s3 stT cycT s4 ∧
              s4.pc = base + BitVec.ofNat 64 (4 * 33) ∧
              RegsPreserved [] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) := fun htok => by
          cases hct : checkTarget with
          | false =>
            have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 33) := by
              simp only [hs3, SymState.toState_pc, wedSym2b.res, E.eval, CmpOp.eval, hs2a_11, hct]
              exact bv_reloc_off base _ _ _ rfl
            exact ⟨0, 0, s3, by omega, by omega, Steps.refl s3, hs3_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
          | true =>
            have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 32) := by
              simp only [hs3, SymState.toState_pc, wedSym2b.res, E.eval, CmpOp.eval, hs2a_11, hct]
              exact bv_reloc_off base _ _ _ rfl
            have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) wedBlk3 := by
              simpa [wedBlk3] using CodeAt.sub hcode 32 1 (by decide)
            have hst3 := symRun_reloc wedSym3 wedIndep3 hsub3 s3 hs3_pc
              (by simp [Result.obligs, wedSym3.res, Oblig.all])
            set s4 := wedSym3.res.st.toState s3 (wedSym3.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs4
            have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 target := by
              rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hreg0 .x12 (by decide), ha2]
            refine ⟨1, 1, s4, le_rfl, le_rfl, Steps.of_eq hst3 rfl rfl, ?_,
              SymState.regsPreserved (by decide) s3 _, SymState.memEq_of_nil wedMemNil3 s3 _⟩
            simp only [hs4, SymState.toState_pc, wedSym3.res, E.eval, CmpOp.eval, hs3_14, hs3_12, htok hct,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
        by_cases htok : checkTarget = true → payloadC l w.1 w.2 = target
        · obtain ⟨stT, cycT, s4, hstT_le, hcycT_le, hstT, hs4_pc, hreg34, hmem34⟩ := htargetOk htok
          -- Extract digits (`[33..39]` + lo_loop + `[47]` + hi_loop + `[55..62]`)
          have hs4_5 : s4.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
            rw [hreg34 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5 (by decide), hs1_5]
          have hsubExt : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) wedBlkExt := by
            simpa [wedBlkExt] using CodeAt.sub hcode 33 7 (by decide)
          have hoblExt : wedSymExt.res.obligs s4 := by
            simp only [Result.obligs, wedSymExt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_5]
            fin_cases l <;> decide
          have hstExt := symRun_reloc wedSymExt wedIndepExt hsubExt s4 hs4_pc hoblExt
          set s5 := wedSymExt.res.st.toState s4 (wedSymExt.res.pc.eval s4 + ((base + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs5
          have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [hs5, SymState.toState_pc, wedSymExt.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hregExt : RegsPreserved [.x13, .x15, .x16, .x17, .x30, .x31] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmem05 : ∀ a, s5.getMem a = s.getMem a := fun a => by
            rw [SymState.memEq_of_nil wedMemNilExt s4 _ a, hmem34 a, hmem2 a, hmem1 a, hmem0 a]
          have hs4_mem : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmem34 a, hmem2 a, hmem1 a, hmem0 a]
          have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (htW l) := by
            simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
              hhtOff3, hs4_mem]; simpa [htParamField] using hro.htParam l ⟨3, by decide⟩
          have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (htLLo l) := by
            simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
              hhtOff4, hs4_mem]; simpa [htParamField] using hro.htParam l ⟨4, by decide⟩
          have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 (htLHiC l) := by
            simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
              hhtOff5, hs4_mem]; simpa [htParamField] using hro.htParam l ⟨5, by decide⟩
          -- Lo loop
          obtain ⟨s6, hstLo, hs6_pc, hs6_30, hs6_31, hs6_mem, hreg56, hmem56⟩ :=
            wed_lo_loop hcode l (w.1.toNat % htLimLo l) (lt_trans (Nat.mod_lt _ hpos_ll) hlt_ll)
              (htLLo l) 0 0 (by simp) (by fin_cases l <;> decide) (by simp) s5 hs5_pc
              (by rw [hregExt .x28 (by decide), hreg34 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hs1_28]; simp)
              hs5_15 hs5_16 (by simp [hs5, wedSymExt.res, RegFile.get, E.eval, ADDR_WOTS_DIG])
              (by simp [hs5, wedSymExt.res, RegFile.get, E.eval])
              (by simp [hs5, wedSymExt.res, RegFile.get, E.eval])
          -- Hi init `[47]`
          have hsubHI : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) wedBlkHiInit := by
            simpa [wedBlkHiInit] using CodeAt.sub hcode 47 1 (by decide)
          have hstHI := symRun_reloc wedSymHiInit wedIndepHiInit hsubHI s6 hs6_pc
            (by simp [Result.obligs, wedSymHiInit.res, Oblig.all])
          set s6a := wedSymHiInit.res.st.toState s6 (wedSymHiInit.res.pc.eval s6 + ((base + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs6a
          have hs6a_pc : s6a.pc = base + BitVec.ofNat 64 (4 * 48) := by
            simp only [hs6a, SymState.toState_pc, wedSymHiInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hregHI : RegsPreserved [.x13] s6 s6a := SymState.regsPreserved (by decide) s6 _
          have hmemHI : ∀ a, s6a.getMem a = s6.getMem a := SymState.memEq_of_nil wedMemNilHiInit s6 _
          -- Hi loop
          have hloSum_le : (∑ j ∈ Finset.range (htLLo l), baseWDigit (htW l) (w.1.toNat % htLimLo l) j) ≤ htLLo l * htW l :=
            calc _ ≤ ∑ _j ∈ Finset.range (htLLo l), htW l := Finset.sum_le_sum fun _ _ => le_of_lt (Nat.mod_lt _ (htW_pos l))
              _ = htLLo l * htW l := by simp
          obtain ⟨s7, hstHi, hs7_pc, hs7_30, hs7_31, hs7_mem, hreg67, hmem67⟩ :=
            wed_hi_loop hcode l (w.2.toNat % htLimHiC l) (lt_trans (Nat.mod_lt _ hpos_lh) hlt_lh)
              (htLHiC l) 0 (∑ j ∈ Finset.range (htLLo l), baseWDigit (htW l) (w.1.toNat % htLimLo l) j)
              (by simp) (by fin_cases l <;> decide) (by simpa using hloSum_le) s6a hs6a_pc
              (by rw [hregHI .x29 (by decide), hreg56 .x29 (by decide), hregExt .x29 (by decide),
                    hreg34 .x29 (by decide), hreg2 .x29 (by decide)]
                  simp only [hs2, SymState.toState_getReg, wedSym1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                    hs1_5, hs1_29, hhtOff7, hlimHi, hr1_eq, pow_zero, Nat.div_one])
              (by rw [hregHI .x15 (by decide), hreg56 .x15 (by decide), hs5_15])
              (by rw [hregHI .x17 (by decide), hreg56 .x17 (by decide), hs5_17])
              (by rw [hregHI .x30 (by decide), hs6_30]; simp)
              (by rw [hregHI .x31 (by decide), hs6_31]; simp)
              (by simp [hs6a, wedSymHiInit.res, RegFile.get, E.eval])
          have hmem07 : MemEqOutside [(0x1500, 0x1600)] s s7 := fun a ha => by
            have h0 := ha (0x1500, 0x1600) (by simp)
            rw [hmem67 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
              hmemHI a,
              hmem56 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
              hmem05 a]
          have hs7_31' : s7.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by
            rw [hs7_31, carryPrefix_eq_split]; exact congrArg (BitVec.ofNat 64) (by simp only [Nat.zero_add])
          have hpref_lt : carryPrefix l w.1 w.2 < 2 ^ 64 := by
            have h1 := carryPrefix_lt_bound l w.1 w.2
            have h2 : (htL l - 1) * htW l ≤ 22 * 69 := Nat.mul_le_mul (by omega) (by fin_cases l <;> decide)
            omega
          have hs7_5 : s7.getReg .x5 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
            rw [hreg67 .x5 (by decide), hregHI .x5 (by decide), hreg56 .x5 (by decide), hregExt .x5 (by decide), hs4_5]
          have hs7_15 : s7.getReg .x15 = BitVec.ofNat 64 (htW l) := by
            rw [hreg67 .x15 (by decide), hregHI .x15 (by decide), hreg56 .x15 (by decide), hs5_15]
          have hs7_14 : s7.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
            rw [hreg67 .x14 (by decide), hregHI .x14 (by decide), hreg56 .x14 (by decide), hregExt .x14 (by decide),
              hreg34 .x14 (by decide), hs3_14]
          have hreg07 : RegsPreserved wotsEvalClob s s7 := fun r hr => by
            rw [hreg67 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregHI r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg56 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregExt r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg34 r (by simp),
              hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hst07 := ((((((hst0.trans hst1).trans hst2).trans hstT).trans hstExt).trans hstLo).trans hstHI).trans hstHi
          -- Check `S < pref` (`[55..56]`)
          have hsubCS : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) wedBlkChkS := by
            simpa [wedBlkChkS] using CodeAt.sub hcode 55 2 (by decide)
          have hoblCS : wedSymChkS.res.obligs s7 := by
            simp only [Result.obligs, wedSymChkS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7_5]
            fin_cases l <;> decide
          have hstCS := symRun_reloc wedSymChkS wedIndepChkS hsubCS s7 hs7_pc hoblCS
          set s8 := wedSymChkS.res.st.toState s7 (wedSymChkS.res.pc.eval s7 + ((base + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hs8
          have hregCS : RegsPreserved [.x6] s7 s8 := SymState.regsPreserved (by decide) s7 _
          have hmemCS : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil wedMemNilChkS s7 _
          have hS_mem : s7.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10)) = BitVec.ofNat 64 (htTargetSum l) := by
            rw [hmem07 _ (fun rng hrng => by simp at hrng; subst hrng; right; simp [DATA_BASE, BitVec.toNat_add]; omega)]
            simpa [htParamField] using hro.htParam l ⟨10, by decide⟩
          have hcmpS : (BitVec.ofNat 64 (htTargetSum l)).ult (BitVec.ofNat 64 (carryPrefix l w.1 w.2)) =
              decide (htTargetSum l < carryPrefix l w.1 w.2) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt hlt_S, bv_ofNat_toNat_of_lt hpref_lt]
          have hsteps07_le : htLLo l + htLHiC l ≤ 22 := by omega
          by_cases hprefOk : carryPrefix l w.1 w.2 ≤ htTargetSum l
          · -- Check `d_last = S - pref < w` (`[57..58]`)
            have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 57) := by
              simp only [hs8, SymState.toState_pc, wedSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
                hs7_5, hs7_31', hhtOff10, hS_mem, hcmpS,
                show ¬ (htTargetSum l < carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hs8_6 : s8.getReg .x6 = BitVec.ofNat 64 (htTargetSum l) := by
              simp only [hs8, SymState.toState_getReg, wedSymChkS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                hs7_5, hhtOff10, hS_mem]
            have hs8_31 : s8.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by rw [hregCS .x31 (by decide), hs7_31']
            have hs8_15 : s8.getReg .x15 = BitVec.ofNat 64 (htW l) := by rw [hregCS .x15 (by decide), hs7_15]
            have hsubCW : CodeAt image (base + BitVec.ofNat 64 (4 * 57)) wedBlkChkW := by
              simpa [wedBlkChkW] using CodeAt.sub hcode 57 2 (by decide)
            have hstCW := symRun_reloc wedSymChkW wedIndepChkW hsubCW s8 hs8_pc
              (by simp [Result.obligs, wedSymChkW.res, Oblig.all])
            set s9 := wedSymChkW.res.st.toState s8 (wedSymChkW.res.pc.eval s8 + ((base + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hs9
            have hregCW : RegsPreserved [.x7] s8 s9 := SymState.regsPreserved (by decide) s8 _
            have hmemCW : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil wedMemNilChkW s8 _
            have hdlast_eq : BitVec.ofNat 64 (htTargetSum l) - BitVec.ofNat 64 (carryPrefix l w.1 w.2) =
                BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := bv_ofNat_sub hprefOk hlt_S
            have hcmpW : (!(BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2)).ult (BitVec.ofNat 64 (htW l))) =
                decide (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) := by
              rw [bv_uge_eq, bv_ofNat_toNat_of_lt hlt_W, bv_ofNat_toNat_of_lt (by omega)]
            by_cases hdlastOk : htTargetSum l - carryPrefix l w.1 w.2 < htW l
            · -- ACCEPT! `[59..61]` + `ret [62]`
              have haccTrue : acc = true := by
                have hval : wotsValidC l w.1 w.2 = true := by
                  simp [wotsValidC, hq0, hq1, hpayP, hprefOk, hdlastOk]
                cases checkTarget with
                | false => exact hval
                | true => simp [acc, wotsAcceptC, hval, htok rfl]
              have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 59) := by
                simp only [hs9, SymState.toState_pc, wedSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                  hs8_6, hs8_31, hs8_15, hdlast_eq, hcmpW,
                  show ¬ (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl
              have hs9_7 : s9.getReg .x7 = BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := by
                simp only [hs9, SymState.toState_getReg, wedSymChkW.res, RegFile.get, E.eval, BinOp.eval,
                  hs8_6, hs8_31, hdlast_eq]
              have hs9_30 : s9.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
                rw [hregCW .x30 (by decide), hregCS .x30 (by decide), hs7_30]
              have hs9_14 : s9.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
                rw [hregCW .x14 (by decide), hregCS .x14 (by decide), hs7_14]
              have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) wedBlkOk := by
                simpa [wedBlkOk] using CodeAt.sub hcode 59 3 (by decide)
              have hoblOk : wedSymOk.res.obligs s9 := by
                simp only [Result.obligs, wedSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                  hs9_30, BitVec.add_zero, and_true, true_and]
                apply accessValid_of_nat <;> (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              have hstOk := symRun_reloc wedSymOk wedIndepOk hsubOk s9 hs9_pc hoblOk
              set s10 := wedSymOk.res.st.toState s9 (wedSymOk.res.pc.eval s9 + ((base + BitVec.ofNat 64 (4 * 59)) - 0x1000#64)) with hs10
              have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 62) := by
                simp only [hs10, SymState.toState_pc, wedSymOk.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
              have hregOk : RegsPreserved [.x10, .x11] s9 s10 := SymState.regsPreserved (by decide) s9 _
              have hmemOk_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l)] s9 s10 := by
                rw [hs10]; apply SymState.memEqOutside s9 _
                intro kv hkv a ha
                have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l) (by simp)
                simp only [wedSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
                rcases hkv with rfl
                intro heq; simp only [Addr.eval, E.eval, hs9_30, BitVec.add_zero] at heq
                have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
              have hret := Steps.of_ret hcode 62 rfl s10 hs10_pc
              refine ⟨_, _, s10.setPC (s10.getReg .x1 &&& ~~~1#64),
                by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res, wedSymChkW.res, wedSymOk.res]; omega,
                by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res, wedSymChkW.res, wedSymOk.res]; omega,
                (((hst07.trans hstCS).trans hstCW).trans hstOk).trans hret, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · change s10.getReg .x1 &&& ~~~1#64 = _
                rw [hregOk .x1 (by decide), hregCW .x1 (by decide), hregCS .x1 (by decide), hreg07 .x1 (by decide)]
              · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs10, wedSymOk.res, RegFile.get, E.eval]
              · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs10, wedSymOk.res, RegFile.get, E.eval, hs9_14]
              · intro _ c
                rw [MachineState.getMem_setPC]
                by_cases hclast : c.val < htL l - 1
                · rw [hmemOk_out _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                    hmemCW, hmemCS]
                  simp only [extractDigitC, hclast, ↓reduceIte, carryDigit]
                  by_cases hclo : c.val < htLLo l
                  · rw [if_pos hclo,
                      hmem67 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                      hmemHI]
                    simpa using hs6_mem c.val hclo
                  · rw [if_neg hclo]
                    have h1 := hs7_mem (c.val - htLLo l) (by omega)
                    simpa only [Nat.add_zero, Nat.zero_add, show htLLo l + (c.val - htLLo l) = c.val by omega] using h1
                · have hcEq : c.val = htL l - 1 := by have := c.isLt; omega
                  simp only [extractDigitC, hclast, ↓reduceIte, hcEq, lt_irrefl]
                  simp only [hs10, SymState.toState_getMem, wedSymOk.res, memEval, Addr.eval, E.eval,
                    hs9_30, BitVec.add_zero, ↓reduceIte, hs9_7]
              · intro r hr
                rw [MachineState.getReg_setPC,
                  hregOk r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hreg07 r hr]
              · intro a ha
                have h0 := ha (0x1500, 0x1600) (by simp)
                rw [MachineState.getMem_setPC,
                  hmemOk_out a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
                  hmemCW a, hmemCS a, hmem07 a ha]
            · -- Fail: `d_last ≥ w`
              have haccF : acc = false := by
                have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hdlastOk]
                cases checkTarget <;> simp [acc, wotsAcceptC, hval]
              have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 63) := by
                simp only [hs9, SymState.toState_pc, wedSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                  hs8_6, hs8_31, hs8_15, hdlast_eq, hcmpW,
                  show htW l ≤ htTargetSum l - carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
                exact bv_reloc_off base _ _ _ rfl
              obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s9 hs9_pc
              refine ⟨_, _, t,
                by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res, wedSymChkW.res]; omega,
                by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res, wedSymChkW.res]; omega,
                ((hst07.trans hstCS).trans hstCW).trans hstF,
                by rw [htpc, hregCW .x1 (by decide), hregCS .x1 (by decide), hreg07 .x1 (by decide)],
                by rw [haccF, if_neg Bool.false_ne_true, ht10],
                by rw [haccF, if_neg Bool.false_ne_true, ht11],
                fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
                fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg07 r hr],
                fun a ha => by rw [hmemF a, hmemCW a, hmemCS a, hmem07 a ha]⟩
          · -- Fail: `pref > S`
            have haccF : acc = false := by
              have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hprefOk]
              cases checkTarget <;> simp [acc, wotsAcceptC, hval]
            have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 63) := by
              simp only [hs8, SymState.toState_pc, wedSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
                hs7_5, hs7_31', hhtOff10, hS_mem, hcmpS,
                show htTargetSum l < carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s8 hs8_pc
            refine ⟨_, _, t,
              by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res]; omega,
              by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSymExt.res, wedSymHiInit.res, wedSymChkS.res]; omega,
              (hst07.trans hstCS).trans hstF,
              by rw [htpc, hregCS .x1 (by decide), hreg07 .x1 (by decide)],
              by rw [haccF, if_neg Bool.false_ne_true, ht10],
              by rw [haccF, if_neg Bool.false_ne_true, ht11],
              fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
              fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg07 r hr],
              fun a ha => by rw [hmemF a, hmemCS a, hmem07 a ha]⟩
        · -- Fail: `checkTarget = true ∧ payload ≠ target`
          have hctT : checkTarget = true := by cases checkTarget <;> simp_all
          have hnePay : payloadC l w.1 w.2 ≠ target := fun h => htok (fun _ => h)
          have haccF : acc = false := by simp [acc, hctT, wotsAcceptC, hnePay]
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 32) := by
            simp only [hs3, SymState.toState_pc, wedSym2b.res, E.eval, CmpOp.eval, hs2a_11, hctT]
            exact bv_reloc_off base _ _ _ rfl
          have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) wedBlk3 := by
            simpa [wedBlk3] using CodeAt.sub hcode 32 1 (by decide)
          have hst3 := symRun_reloc wedSym3 wedIndep3 hsub3 s3 hs3_pc
            (by simp [Result.obligs, wedSym3.res, Oblig.all])
          set s4 := wedSym3.res.st.toState s3 (wedSym3.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs4
          have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 target := by
            rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hreg0 .x12 (by decide), ha2]
          have hneBv : (BitVec.ofNat 64 (payloadC l w.1 w.2) != BitVec.ofNat 64 target) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h; apply hnePay
            have := congrArg BitVec.toNat h
            rwa [bv_ofNat_toNat_of_lt hpay_lt, bv_ofNat_toNat_of_lt htgt] at this
          have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 63) := by
            simp only [hs4, SymState.toState_pc, wedSym3.res, E.eval, CmpOp.eval, hs3_14, hs3_12, hneBv, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hreg34 : RegsPreserved [] s3 s4 := SymState.regsPreserved (by decide) s3 _
          have hmem34 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil wedMemNil3 s3 _
          obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s4 hs4_pc
          refine ⟨_, _, t,
            by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSym3.res],
            by simp [wedSym0.res, wedSym1.res, wedSym2a.res, wedSym2b.res, wedSym3.res],
            (((hst0.trans hst1).trans hst2).trans hst3).trans hstF,
            by rw [htpc, hreg34 .x1 (by decide), hreg2 .x1 (by decide), hreg1 .x1 (by decide), hreg0 .x1 (by decide)],
            by rw [haccF, if_neg Bool.false_ne_true, ht10],
            by rw [haccF, if_neg Bool.false_ne_true, ht11],
            fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
            fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg34 r (by simp),
              hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))],
            fun a _ => by rw [hmemF a, hmem34 a, hmem2 a, hmem1 a, hmem0 a]⟩
      · -- Fail: `payload ≥ 2^P`
        have haccF : acc = false := by
          have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hpayP]
          cases checkTarget <;> simp [acc, wotsAcceptC, hval]
        have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 63) := by
          simp only [hs2a, SymState.toState_pc, wedSym2a.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs2_5, hs2_7, hs2_30, hs2_31, hhtOff11, hP_mem, hpay_bv, h2P_bv, hcmpP,
            show 2 ^ htP l ≤ payloadC l w.1 w.2 by omega, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s2a hs2a_pc
        refine ⟨_, _, t,
          by simp [wedSym0.res, wedSym1.res, wedSym2a.res],
          by simp [wedSym0.res, wedSym1.res, wedSym2a.res],
          ((hst0.trans hst1).trans hst2a).trans hstF,
          by rw [htpc, hreg2a .x1 (by decide), hreg1 .x1 (by decide), hreg0 .x1 (by decide)],
          by rw [haccF, if_neg Bool.false_ne_true, ht10],
          by rw [haccF, if_neg Bool.false_ne_true, ht11],
          fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
          fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg2a r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))],
          fun a _ => by rw [hmemF a, hmem2a a, hmem1 a, hmem0 a]⟩
    · -- Fail: `q1 ≥ Q1`
      have haccF : acc = false := by
        have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hq1]
        cases checkTarget <;> simp [acc, wotsAcceptC, hval]
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 63) := by
        simp only [hs2, SymState.toState_pc, wedSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_5, hs1_29, hhtOff7, hhtOff9, hlimHi, hQ1_mem, hq1_eq, hcmp1,
          show htQ1 l ≤ w.2.toNat / htLimHiC l by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s2 hs2_pc
      refine ⟨_, _, t, by simp [wedSym0.res, wedSym1.res], by simp [wedSym0.res, wedSym1.res],
        (hst0.trans hst1).trans hstF,
        by rw [htpc, hreg1 .x1 (by decide), hreg0 .x1 (by decide)],
        by rw [haccF, if_neg Bool.false_ne_true, ht10],
        by rw [haccF, if_neg Bool.false_ne_true, ht11],
        fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
        fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))],
        fun a _ => by rw [hmemF a, hmem1 a, hmem0 a]⟩
  · -- Fail: `q0 ≥ R`
    have haccF : acc = false := by
      have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hq0]
      cases checkTarget <;> simp [acc, wotsAcceptC, hval]
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hs1, SymState.toState_pc, wedSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        ha0, hsh7, hhtBase, hhtBase', hhtOff6', hhtOff8',
        show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hR_mem, hq0_eq, hcmp0,
        show htR l ≤ w.1.toNat / htLimLo l by omega, decide_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s1 hs1_pc
    refine ⟨_, _, t, by simp [wedSym0.res], by simp [wedSym0.res],
      hst0.trans hstF,
      by rw [htpc, hreg0 .x1 (by decide)],
      by rw [haccF, if_neg Bool.false_ne_true, ht10],
      by rw [haccF, if_neg Bool.false_ne_true, ht11],
      fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
      fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))],
      fun a _ => by rw [hmemF a, hmem0 a]⟩


end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
