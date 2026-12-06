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
    SECTION 5: sign's `wots_eval_digest` (`SG_CODE_wots_eval_digest`, 57 insns)
    ============================================================================ -/

/-- Decoded WOTS+C digits for layer `l` stored in `ADDR_WOTS_DIG[0..htL l - 1]`. -/
def WotsDigInMem (s : MachineState) (l : Fin 4) (lo hi : Word) : Prop :=
  ∀ c : Fin (htL l),
    s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c.val)) = BitVec.ofNat 64 (extractDigitC l lo hi c)

private def wedBlk0 : List (BitVec 32) := SG_CODE_wots_eval_digest.take 21
private def wedBlk1 : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 21).take 5
private def wedBlk2 : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 26).take 3
private def wedBlk3 : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 29).take 1
private def wedBlkExt : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 30).take 7
private def wedBlkHd : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 37).take 1
private def wedBlkMv : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 38).take 8
private def wedBlkBody : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 39).take 7
private def wedBlkChkS : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 46).take 2
private def wedBlkChkW : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 48).take 2
private def wedBlkOk : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 50).take 3
private def wedBlkFail : List (BitVec 32) := (SG_CODE_wots_eval_digest.drop 54).take 2

shrincs_block wedSym0 := symRunGp {} wedBlk0 0x1000#64 28
shrincs_block wedSym1 := symRun {} wedBlk1 0x1000#64 8
shrincs_block wedSym2 := symRun {} wedBlk2 0x1000#64 6
shrincs_block wedSym3 := symRun {} wedBlk3 0x1000#64 4
shrincs_block wedSymExt := symRunGp {} wedBlkExt 0x1000#64 12
shrincs_block wedSymHd := symRun {} wedBlkHd 0x1000#64 4
shrincs_block wedSymMv := symRun {} wedBlkMv 0x1000#64 12
shrincs_block wedSymBody := symRun {} wedBlkBody 0x1000#64 10
shrincs_block wedSymChkS := symRun {} wedBlkChkS 0x1000#64 4
shrincs_block wedSymChkW := symRun {} wedBlkChkW 0x1000#64 4
shrincs_block wedSymOk := symRun {} wedBlkOk 0x1000#64 6
shrincs_block wedSymFail := symRun {} wedBlkFail 0x1000#64 4

private theorem wedIndep0 : allPcIndep wedBlk0 = true := by decide
private theorem wedIndep1 : allPcIndep wedBlk1 = true := by decide
private theorem wedIndep2 : allPcIndep wedBlk2 = true := by decide
private theorem wedIndep3 : allPcIndep wedBlk3 = true := by decide
private theorem wedIndepExt : allPcIndep wedBlkExt = true := by decide
private theorem wedIndepHd : allPcIndep wedBlkHd = true := by decide
private theorem wedIndepMv : allPcIndep wedBlkMv = true := by decide
private theorem wedIndepBody : allPcIndep wedBlkBody = true := by decide
private theorem wedIndepChkS : allPcIndep wedBlkChkS = true := by decide
private theorem wedIndepChkW : allPcIndep wedBlkChkW = true := by decide
private theorem wedIndepOk : allPcIndep wedBlkOk = true := by decide
private theorem wedIndepFail : allPcIndep wedBlkFail = true := by decide

private theorem wedMemNil0 : wedSym0.res.st.mem = [] := rfl
private theorem wedMemNil1 : wedSym1.res.st.mem = [] := rfl
private theorem wedMemNil2 : wedSym2.res.st.mem = [] := rfl
private theorem wedMemNil3 : wedSym3.res.st.mem = [] := rfl
private theorem wedMemNilExt : wedSymExt.res.st.mem = [] := rfl
private theorem wedMemNilHd : wedSymHd.res.st.mem = [] := rfl
private theorem wedMemNilChkS : wedSymChkS.res.st.mem = [] := rfl
private theorem wedMemNilChkW : wedSymChkW.res.st.mem = [] := rfl
private theorem wedMemNilFail : wedSymFail.res.st.mem = [] := rfl

def wotsEvalClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- `rem` iterations of the merged digit loop (`[39]` head `bne a3, a6` taken, then `[41..47]`), for
    iterations `i .. e-1` that avoid the lo/hi switch index `nlo`. Digit `i` is digit `i - o` of `r`. -/
private theorem wed_run {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_wots_eval_digest) (W nlo n r o e : Nat) (hr : r < 2 ^ 64)
    (hW0 : 0 < W) (hW : W < 2 ^ 64) (hn : n ≤ 22) (hnlo : nlo ≤ n) (he : e ≤ n) :
    ∀ (rem i pref : Nat) (_hi : i + rem = e) (_hpos : 0 < rem) (_ho : o ≤ i)
      (_havoid : nlo < i ∨ e ≤ nlo) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 37) →
      s.getReg .x28 = BitVec.ofNat 64 (r / W ^ (i - o)) →
      s.getReg .x15 = BitVec.ofNat 64 W →
      s.getReg .x16 = BitVec.ofNat 64 nlo →
      s.getReg .x17 = BitVec.ofNat 64 n →
      s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i) →
      s.getReg .x31 = BitVec.ofNat 64 pref →
      s.getReg .x13 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (8 * rem) (14 * rem) t ∧
        (e < n → t.pc = base + BitVec.ofNat 64 (4 * 37)) ∧
        (e = n → t.pc = base + BitVec.ofNat 64 (4 * 46)) ∧
        t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * e) ∧
        t.getReg .x31 = BitVec.ofNat 64 (pref + ∑ j ∈ Finset.range rem, baseWDigit W r (i - o + j)) ∧
        t.getReg .x13 = BitVec.ofNat 64 e ∧
        (∀ j : Nat, j < rem →
          t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + j))) =
            BitVec.ofNat 64 (baseWDigit W r (i - o + j))) ∧
        RegsPreserved [.x6, .x13, .x28, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro i pref hi _ hoi havoid s hpc h28 h15 h16 h17 h30 h31 h13
    have hne : i ≠ nlo := by omega
    -- `[39]` head `bne a3, a6, wed_same` (taken)
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wedBlkHd := by
      simpa [wedBlkHd] using CodeAt.sub hcode 37 1 (by decide)
    have hstH := symRun_reloc wedSymHd wedIndepHd hsubH s hpc (by simp [Result.obligs, wedSymHd.res, Oblig.all])
    set s0 := wedSymHd.res.st.toState s (wedSymHd.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs0
    have hregH : RegsPreserved [] s s0 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil wedMemNilHd s _
    have hneBv : (BitVec.ofNat 64 i != BitVec.ofNat 64 nlo) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hne
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 39) := by
      simp only [hs0, SymState.toState_pc, wedSymHd.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16, hneBv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have g : ∀ r, s0.getReg r = s.getReg r := fun r => hregH r (by simp)
    have h28' := (g .x28).trans h28
    have h15' := (g .x15).trans h15
    have h17' := (g .x17).trans h17
    have h30' := (g .x30).trans h30
    have h31' := (g .x31).trans h31
    have h13' := (g .x13).trans h13
    -- `[41..47]` body
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) wedBlkBody := by
      simpa [wedBlkBody] using CodeAt.sub hcode 39 7 (by decide)
    have hobl : wedSymBody.res.obligs s0 := by
      simp only [Result.obligs, wedSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30',
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;>
        (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc wedSymBody wedIndepBody hsub s0 hs0_pc hobl
    set s1 := wedSymBody.res.st.toState s0 (wedSymBody.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s0 s1 := SymState.regsPreserved (by decide) s0 _
    have hreg : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s s1 := fun r hr => (hreg1 r hr).trans (g r)
    have hmem_out0 : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1))] s0 s1 := by
      rw [hs1]; apply SymState.memEqOutside s0 _
      intro kv hkv a ha
      have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1)) (by simp)
      simp only [wedSymBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h30', BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1))] s s1 :=
      fun a ha => (hmem_out0 a ha).trans (hmemH a)
    have hr_div_lt : r / W ^ (i - o) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
    have hdig : rv64_remu (BitVec.ofNat 64 (r / W ^ (i - o))) (BitVec.ofNat 64 W) =
        BitVec.ofNat 64 (baseWDigit W r (i - o)) :=
      rv64_remu_ofNat _ _ hr_div_lt hW0 hW
    have hqnext : rv64_divu (BitVec.ofNat 64 (r / W ^ (i - o))) (BitVec.ofNat 64 W) =
        BitVec.ofNat 64 (r / W ^ (i + 1 - o)) := by
      rw [rv64_divu_ofNat _ _ hr_div_lt hW0 hW, Nat.div_div_eq_div_mul, ← pow_succ,
        show i + 1 - o = i - o + 1 by omega]
    have hs1_slot : s1.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (baseWDigit W r (i - o)) := by
      simp only [hs1, SymState.toState_getMem, wedSymBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h28', h15', h30', BitVec.add_zero, ↓reduceIte, hdig]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (r / W ^ (i + 1 - o)) := by
      simp only [hs1, SymState.toState_getReg, wedSymBody.res, RegFile.get, E.eval, BinOp.eval, h28', h15', hqnext]
    have hs1_30 : s1.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + 1)) := by
      simp only [hs1, SymState.toState_getReg, wedSymBody.res, RegFile.get, E.eval, BinOp.eval, h30']
      rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit W r (i - o)) := by
      simp only [hs1, SymState.toState_getReg, wedSymBody.res, RegFile.get, E.eval, BinOp.eval, h28', h15', h31', hdig,
        bv_ofNat_add]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs1, SymState.toState_getReg, wedSymBody.res, RegFile.get, E.eval, BinOp.eval, h13', bv_ofNat_add]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 n) = decide (i + 1 < n) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hpcT : i + 1 < n → s1.pc = base + BitVec.ofNat 64 (4 * 37) := fun hlt => by
      simp only [hs1, SymState.toState_pc, wedSymBody.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
        hcmp, hlt, decide_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hpcF : i + 1 = n → s1.pc = base + BitVec.ofNat 64 (4 * 46) := fun heq => by
      simp only [hs1, SymState.toState_pc, wedSymBody.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
        hcmp, show ¬ (i + 1 < n) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    cases m with
    | zero =>
      have he1 : i + 1 = e := by omega
      refine ⟨s1, Steps.of_eq (hstH.trans hst) (by decide) (by decide),
        fun h => hpcT (by omega), fun h => hpcF (by omega),
        by rw [hs1_30, he1], by simpa using hs1_31, by rw [hs1_13, he1], ?_, hreg, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_slot
      · exact hmem_out.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega)
    | succ m' =>
      obtain ⟨t, hstT, htpc1, htpc2, ht30, ht31, ht13, htmem, hreg1T, hmem1T⟩ :=
        ih (i + 1) (pref + baseWDigit W r (i - o)) (by omega) (by omega) (by omega) (by omega)
          s1 (hpcT (by omega)) hs1_28
          (by rw [hreg .x15 (by decide), h15]) (by rw [hreg .x16 (by decide), h16])
          (by rw [hreg .x17 (by decide), h17]) hs1_30 hs1_31 hs1_13
      refine ⟨t, Steps.of_eq ((hstH.trans hst).trans hstT)
          (by simp [wedSymHd.res, wedSymBody.res]; omega) (by simp [wedSymHd.res, wedSymBody.res]; omega),
        htpc1, htpc2, ht30, ?_, ht13, ?_, hreg.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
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
          rw [show i + (j' + 1) = i + 1 + j' by omega, show i - o + (j' + 1) = i + 1 - o + j' by omega]
          exact h1
      · refine (hmem_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega

/-- The lo/hi switch iteration `i = nlo`: `[39]` head not taken, `[40]` `mv t3, t4`, then `[41..47]`. -/
private theorem wed_switch {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_wots_eval_digest) (W nlo n r pref : Nat) (hr : r < 2 ^ 64)
    (hW0 : 0 < W) (hW : W < 2 ^ 64) (hn : n ≤ 22) (hlt : nlo + 1 < n) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 37))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 r)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 W)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 nlo)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 n)
    (h30 : s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * nlo))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 pref)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 nlo) :
    ∃ t, Steps image s 9 15 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 37) ∧
      t.getReg .x28 = BitVec.ofNat 64 (r / W ^ (nlo + 1 - nlo)) ∧
      t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (nlo + 1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit W r 0) ∧
      t.getReg .x13 = BitVec.ofNat 64 (nlo + 1) ∧
      t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * nlo)) = BitVec.ofNat 64 (baseWDigit W r 0) ∧
      RegsPreserved [.x6, .x13, .x28, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1))] s t := by
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wedBlkHd := by
    simpa [wedBlkHd] using CodeAt.sub hcode 37 1 (by decide)
  have hstH := symRun_reloc wedSymHd wedIndepHd hsubH s hpc (by simp [Result.obligs, wedSymHd.res, Oblig.all])
  set s0 := wedSymHd.res.st.toState s (wedSymHd.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs0
  have hregH : RegsPreserved [] s s0 := SymState.regsPreserved (by decide) s _
  have hmemH : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil wedMemNilHd s _
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 38) := by
    simp only [hs0, SymState.toState_pc, wedSymHd.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  have g : ∀ r, s0.getReg r = s.getReg r := fun r => hregH r (by simp)
  have h29' := (g .x29).trans h29
  have h15' := (g .x15).trans h15
  have h17' := (g .x17).trans h17
  have h30' := (g .x30).trans h30
  have h31' := (g .x31).trans h31
  have h13' := (g .x13).trans h13
  -- `[40..47]`: `mv t3, t4` + body
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) wedBlkMv := by
    simpa [wedBlkMv] using CodeAt.sub hcode 38 8 (by decide)
  have hobl : wedSymMv.res.obligs s0 := by
    simp only [Result.obligs, wedSymMv.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30',
      BitVec.add_zero, and_true, true_and]
    apply accessValid_of_nat <;>
      (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hst := symRun_reloc wedSymMv wedIndepMv hsub s0 hs0_pc hobl
  set s1 := wedSymMv.res.st.toState s0 (wedSymMv.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 38)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s0 s1 := SymState.regsPreserved (by decide) s0 _
  have hmem_out0 : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1))] s0 s1 := by
    rw [hs1]; apply SymState.memEqOutside s0 _
    intro kv hkv a ha
    have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1)) (by simp)
    simp only [wedSymMv.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, h30', BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hdig : rv64_remu (BitVec.ofNat 64 r) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (baseWDigit W r 0) := by
    rw [rv64_remu_ofNat _ _ hr hW0 hW]; simp [baseWDigit]
  have hq : rv64_divu (BitVec.ofNat 64 r) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (r / W ^ (nlo + 1 - nlo)) := by
    rw [rv64_divu_ofNat _ _ hr hW0 hW, show nlo + 1 - nlo = 1 by omega, pow_one]
  have hcmp : (BitVec.ofNat 64 nlo + 1#64).ult (BitVec.ofNat 64 n) = decide (nlo + 1 < n) := by
    rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨s1, Steps.of_eq (hstH.trans hst) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr => (hreg1 r hr).trans (g r), fun a ha => (hmem_out0 a ha).trans (hmemH a)⟩
  · simp only [hs1, SymState.toState_pc, wedSymMv.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
      hcmp, hlt, decide_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  · simp only [hs1, SymState.toState_getReg, wedSymMv.res, RegFile.get, E.eval, BinOp.eval, h29', h15', hq]
  · simp only [hs1, SymState.toState_getReg, wedSymMv.res, RegFile.get, E.eval, BinOp.eval, h30']
    rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
  · simp only [hs1, SymState.toState_getReg, wedSymMv.res, RegFile.get, E.eval, BinOp.eval, h29', h15', h31', hdig,
      bv_ofNat_add]
  · simp only [hs1, SymState.toState_getReg, wedSymMv.res, RegFile.get, E.eval, BinOp.eval, h13', bv_ofNat_add]
  · simp only [hs1, SymState.toState_getMem, wedSymMv.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h29', h15', h30', BitVec.add_zero, ↓reduceIte, hdig]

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


/-- Full specification of sign's `wots_eval_digest` (`SG_CODE_wots_eval_digest`, 57 insns), on the full table
(`RodataAtS`: it reads `htLimLo` / `htLimHiC`). -/
theorem wotsEvalDigest_spec {image : Image} {base : Word}
    (hcode : CodeAt image base SG_CODE_wots_eval_digest) (s : MachineState)
    (hro : RodataAtS s) (hpc : s.pc = base) (h3 : s.getReg .x3 = GP) (l : Fin 4)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ 230 ∧ cyc ≤ 680 ∧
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
  have hnlo_pos : 0 < htLLo l := by fin_cases l <;> decide
  have hnhi2 : 2 ≤ htLHiC l := by fin_cases l <;> decide
  have hW_pos : 0 < htW l := htW_pos l
  have hn22 : htLLo l + htLHiC l ≤ 22 := by omega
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
  -- `t0 = 0x1000000 + 128 l` (`= DATA_BASE + 128 l + 848`); fields are loaded at `t0 - 848 + 8 f`
  have hX : ∀ (f : Nat) (c : Word), f < 16 → c.toNat = 18446744073709551616 - 848 + 8 * f →
      (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + c = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f) := by
    intro f c hf hc
    apply BitVec.eq_of_toNat_eq
    have := l.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat l.val 7 (by decide) (by omega), hc]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hX3 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550792#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3) := hX 3 _ (by decide) rfl
  have hX4 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550800#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4) := hX 4 _ (by decide) rfl
  have hX5 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550808#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5) := hX 5 _ (by decide) rfl
  have hX7 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550824#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 7) := hX 7 _ (by decide) rfl
  have hX9 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550840#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9) := hX 9 _ (by decide) rfl
  have hX10 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550848#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10) := hX 10 _ (by decide) rfl
  have hfailFrom : ∀ (u : MachineState), u.pc = base + BitVec.ofNat 64 (4 * 54) →
      ∃ t, Steps image u 3 3 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧
        RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := fun u hupc => by
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) wedBlkFail := by
      simpa [wedBlkFail] using CodeAt.sub hcode 54 2 (by decide)
    have hstF := symRun_reloc wedSymFail wedIndepFail hsubF u hupc
      (by simp [Result.obligs, wedSymFail.res, Oblig.all])
    set u1 := wedSymFail.res.st.toState u (wedSymFail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 54)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 56) := by
      simp only [hu1, SymState.toState_pc, wedSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregF : RegsPreserved [.x10, .x11] u u1 := SymState.regsPreserved (by decide) u _
    have hmemF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil wedMemNilFail u _
    have hret := Steps.of_ret hcode 56 rfl u1 hu1_pc
    refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstF.trans hret) rfl rfl,
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregF .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; simp [hu1, wedSymFail.res, RegFile.get, E.eval],
      by rw [MachineState.getReg_setPC]; simp [hu1, wedSymFail.res, RegFile.get, E.eval],
      fun r hr => by rw [MachineState.getReg_setPC, hregF r hr],
      fun a => by rw [MachineState.getMem_setPC, hmemF a]⟩
  -- Helper: merkleWords(ans).2
  have hw1_def : ans.extractLsb' 0 64 = w.1 := rfl
  have hw2_eq : ((ans.extractLsb' 64 64 <<< 3) >>> 3) |||
      (rv64_remu (rv64_remu (ans.extractLsb' 128 64) 5#64 + rv64_remu (ans.extractLsb' 192 64) 5#64) 5#64 <<< 61) = w.2 := by
    rw [digestNodeM_hi_rv64, quintOf_rv64]; rfl
  -- Block 0 (`[0..21]`): merkleWords + `q0 = lo / limLo`, `r0 = lo % limLo`, check `q0 < R`
  have hsub0 : CodeAt image base wedBlk0 := by simpa [wedBlk0] using CodeAt.sub hcode 0 21 (by decide)
  have hobl0 : wedSym0.res.obligs s := by
    simp only [Result.obligs, wedSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    fin_cases l <;> decide
  have hst0 := symRunGp_reloc (h3 := by gp3) wedSym0 wedIndep0 hsub0 s hpc hobl0
  set s1 := wedSym0.res.st.toState s (wedSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wedMemNil0 s _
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
  · -- Passed `q0 < R` -> Block 1 (`[22..26]`): `q1 = hi / limHiC`, `r1 = hi % limHiC`, check `q1 < Q1`
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [hs1, SymState.toState_pc, wedSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        ha0, hsh7, hhtOff6', hhtOff8',
        show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hR_mem, hq0_eq, hcmp0,
        show ¬ (htR l ≤ w.1.toNat / htLimLo l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hs1_5 : s1.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh7]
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
        show (0x1058#64 : Word) = ADDR_HOUT + 24#64 from rfl,
        hm1, hm2, hm3, show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (61#64 : Word).toNat % 64 = 61 from rfl, hw2_eq]
    have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by
      simp only [hs1, SymState.toState_getReg, wedSym0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hsh7, hhtOff6', show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def, hlimLo, hq0_eq]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) wedBlk1 := by
      simpa [wedBlk1] using CodeAt.sub hcode 21 5 (by decide)
    have hobl1 : wedSym1.res.obligs s1 := by
      simp only [Result.obligs, wedSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5]
      fin_cases l <;> decide
    have hst1 := symRun_reloc wedSym1 wedIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := wedSym1.res.st.toState s1 (wedSym1.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with hs2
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
    · -- Passed `q1 < Q1` -> Block 2 (`[27..29]`): `a4 = payloadC`, `beqz a1, wed_extract`
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [hs2, SymState.toState_pc, wedSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_5, hs1_29, hX7, hX9, hlimHi, hQ1_mem, hq1_eq, hcmp1,
          show ¬ (htQ1 l ≤ w.2.toNat / htLimHiC l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hpay_lt : payloadC l w.1 w.2 < 2 ^ 64 := by
        have h1 : htR l * htQ1 l = 2 ^ htP l := htR_mul_Q1 l
        have h2 : htP l ≤ 14 := htP_le_14 l
        have h3 : htR l * (w.2.toNat / htLimHiC l) ≤ htR l * htQ1 l := Nat.mul_le_mul_left _ (le_of_lt hq1)
        have h4 : 2 ^ htP l ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h2
        unfold payloadC; omega
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) wedBlk2 := by
        simpa [wedBlk2] using CodeAt.sub hcode 26 3 (by decide)
      have hst2 := symRun_reloc wedSym2 wedIndep2 hsub2 s2 hs2_pc
        (by simp [Result.obligs, wedSym2.res, Oblig.all])
      set s3 := wedSym2.res.st.toState s2 (wedSym2.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs3
      have hreg2 : RegsPreserved [.x14] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil wedMemNil2 s2 _
      have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (htR l) := by rw [hreg1 .x7 (by decide), hs1_7]
      have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by rw [hreg1 .x30 (by decide), hs1_30]
      have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
        simp only [hs2, SymState.toState_getReg, wedSym1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hs1_5, hs1_29, hX7, hlimHi, hq1_eq]
      have hs2_11 : s2.getReg .x11 = if checkTarget then 1#64 else 0#64 := by
        rw [hreg1 .x11 (by decide), hreg0 .x11 (by decide), ha1]
      have hs3_14 : s3.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
        simp only [hs3, SymState.toState_getReg, wedSym2.res, RegFile.get, E.eval, BinOp.eval,
          hs2_7, hs2_31, hs2_30]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        unfold payloadC at hpay_lt ⊢
        have hm_lt : htR l * (w.2.toNat / htLimHiC l) < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_left _ _) hpay_lt
        rw [Nat.mod_eq_of_lt hlt_R, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.2.isLt),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w.1.isLt),
          Nat.mod_eq_of_lt hm_lt,
          Nat.mod_eq_of_lt (by rw [Nat.add_comm]; exact hpay_lt),
          Nat.mod_eq_of_lt hpay_lt, Nat.add_comm]
      -- Step `[30]` if `checkTarget = true`, else jump directly to `[31]`
      have htargetOk : (checkTarget = true → payloadC l w.1 w.2 = target) →
          ∃ stT cycT s4, stT ≤ 1 ∧ cycT ≤ 1 ∧ Steps image s3 stT cycT s4 ∧
            s4.pc = base + BitVec.ofNat 64 (4 * 30) ∧
            RegsPreserved [] s3 s4 ∧ (∀ a, s4.getMem a = s3.getMem a) := fun htok => by
        cases hct : checkTarget with
        | false =>
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 30) := by
            simp only [hs3, SymState.toState_pc, wedSym2.res, E.eval, CmpOp.eval, hs2_11, hct]
            exact bv_reloc_off base _ _ _ rfl
          exact ⟨0, 0, s3, by omega, by omega, Steps.refl s3, hs3_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
        | true =>
          have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
            simp only [hs3, SymState.toState_pc, wedSym2.res, E.eval, CmpOp.eval, hs2_11, hct]
            exact bv_reloc_off base _ _ _ rfl
          have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) wedBlk3 := by
            simpa [wedBlk3] using CodeAt.sub hcode 29 1 (by decide)
          have hst3 := symRun_reloc wedSym3 wedIndep3 hsub3 s3 hs3_pc
            (by simp [Result.obligs, wedSym3.res, Oblig.all])
          set s4 := wedSym3.res.st.toState s3 (wedSym3.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs4
          have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 target := by
            rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hreg0 .x12 (by decide), ha2]
          refine ⟨1, 1, s4, le_rfl, le_rfl, Steps.of_eq hst3 rfl rfl, ?_,
            SymState.regsPreserved (by decide) s3 _, SymState.memEq_of_nil wedMemNil3 s3 _⟩
          simp only [hs4, SymState.toState_pc, wedSym3.res, E.eval, CmpOp.eval, hs3_14, hs3_12, htok hct,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
      by_cases htok : checkTarget = true → payloadC l w.1 w.2 = target
      · obtain ⟨stT, cycT, s4, hstT_le, hcycT_le, hstT, hs4_pc, hreg34, hmem34⟩ := htargetOk htok
        -- Extract digits (`[31..38]`, merged lo/hi digit loop `[39..47]`, checks `[48..55]`)
        have hs4_5 : s4.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
          rw [hreg34 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5 (by decide), hs1_5]
        have hsubExt : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) wedBlkExt := by
          simpa [wedBlkExt] using CodeAt.sub hcode 30 7 (by decide)
        have hoblExt : wedSymExt.res.obligs s4 := by
          simp only [Result.obligs, wedSymExt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_5]
          fin_cases l <;> decide
        have hstExt := symRunGp_reloc (h3 := by gp3) wedSymExt wedIndepExt hsubExt s4 hs4_pc hoblExt
        set s5 := wedSymExt.res.st.toState s4 (wedSymExt.res.pc.eval s4 + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs5
        have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 37) := by
          simp only [hs5, SymState.toState_pc, wedSymExt.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregExt : RegsPreserved [.x13, .x15, .x16, .x17, .x30, .x31] s4 s5 := SymState.regsPreserved (by decide) s4 _
        have hmem05 : ∀ a, s5.getMem a = s.getMem a := fun a => by
          rw [SymState.memEq_of_nil wedMemNilExt s4 _ a, hmem34 a, hmem2 a, hmem1 a, hmem0 a]
        have hs4_mem : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hmem34 a, hmem2 a, hmem1 a, hmem0 a]
        have hnlo_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4)) = BitVec.ofNat 64 (htLLo l) := by
          simpa [htParamField] using hro.htParam l ⟨4, by decide⟩
        have hnhi_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5)) = BitVec.ofNat 64 (htLHiC l) := by
          simpa [htParamField] using hro.htParam l ⟨5, by decide⟩
        have hs5_15 : s5.getReg .x15 = BitVec.ofNat 64 (htW l) := by
          simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
            hX3, hs4_mem]; simpa [htParamField] using hro.htParam l ⟨3, by decide⟩
        have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (htLLo l) := by
          simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
            hX4, hs4_mem]; simpa [htParamField] using hro.htParam l ⟨4, by decide⟩
        have hs5_17 : s5.getReg .x17 = BitVec.ofNat 64 (htLLo l + htLHiC l) := by
          have h : s5.getReg .x17 = s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5)) +
              s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4)) := by
            simp only [hs5, SymState.toState_getReg, wedSymExt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_5,
              hX4, hX5, hs4_mem]
          rw [h, hnlo_mem, hnhi_mem, bv_ofNat_add, Nat.add_comm]
        -- Lo phase: iterations `0 .. nlo-1` take digits of `r0`
        have hr0_lt : w.1.toNat % htLimLo l < 2 ^ 64 := lt_trans (Nat.mod_lt _ hpos_ll) hlt_ll
        have hr1_lt : w.2.toNat % htLimHiC l < 2 ^ 64 := lt_trans (Nat.mod_lt _ hpos_lh) hlt_lh
        obtain ⟨s6, hstLo, hs6_pc, -, hs6_30, hs6_31, hs6_13, hs6_mem, hreg56, hmem56⟩ :=
          wed_run hcode (htW l) (htLLo l) (htLLo l + htLHiC l) (w.1.toNat % htLimLo l) 0 (htLLo l)
            hr0_lt hW_pos hlt_W hn22 (by omega) (by omega)
            (htLLo l) 0 0 (by simp) hnlo_pos (le_refl 0) (Or.inr le_rfl) s5 hs5_pc
            (by rw [hregExt .x28 (by decide), hreg34 .x28 (by decide), hreg2 .x28 (by decide),
                  hreg1 .x28 (by decide), hs1_28]; simp)
            hs5_15 hs5_16 hs5_17 (by simp [hs5, wedSymExt.res, RegFile.get, E.eval, ADDR_WOTS_DIG])
            (by simp [hs5, wedSymExt.res, RegFile.get, E.eval])
            (by simp [hs5, wedSymExt.res, RegFile.get, E.eval])
        -- Switch iteration `nlo`: `mv t3, t4` then digit 0 of `r1`
        have hs6_29 : s6.getReg .x29 = BitVec.ofNat 64 (w.2.toNat % htLimHiC l) := by
          rw [hreg56 .x29 (by decide), hregExt .x29 (by decide), hreg34 .x29 (by decide), hreg2 .x29 (by decide)]
          simp only [hs2, SymState.toState_getReg, wedSym1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hs1_5, hs1_29, hX7, hlimHi, hr1_eq]
        obtain ⟨s7, hstSw, hs7_pc, hs7_28, hs7_30, hs7_31, hs7_13, hs7_slot, hreg67, hmem67⟩ :=
          wed_switch hcode (htW l) (htLLo l) (htLLo l + htLHiC l) (w.2.toNat % htLimHiC l) _ hr1_lt hW_pos hlt_W
            hn22 (by omega) s6 (hs6_pc (by omega)) hs6_29
            (by rw [hreg56 .x15 (by decide), hs5_15]) (by rw [hreg56 .x16 (by decide), hs5_16])
            (by rw [hreg56 .x17 (by decide), hs5_17]) hs6_30 hs6_31 hs6_13
        -- Hi phase: iterations `nlo+1 .. nlo+nhi-1` take digits `1..` of `r1`
        obtain ⟨s8, hstHi, -, hs8_pc, hs8_30, hs8_31, -, hs8_mem, hreg78, hmem78⟩ :=
          wed_run hcode (htW l) (htLLo l) (htLLo l + htLHiC l) (w.2.toNat % htLimHiC l) (htLLo l)
            (htLLo l + htLHiC l) hr1_lt hW_pos hlt_W hn22 (by omega) le_rfl
            (htLHiC l - 1) (htLLo l + 1) _ (by omega) (by omega) (by omega) (Or.inl (by omega)) s7 hs7_pc hs7_28
            (by rw [hreg67 .x15 (by decide), hreg56 .x15 (by decide), hs5_15])
            (by rw [hreg67 .x16 (by decide), hreg56 .x16 (by decide), hs5_16])
            (by rw [hreg67 .x17 (by decide), hreg56 .x17 (by decide), hs5_17])
            hs7_30 hs7_31 hs7_13
        have hs8_pc' := hs8_pc rfl
        have hs8_30' : s8.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
          rw [hs8_30, show htLLo l + htLHiC l = htL l - 1 by omega]
        have hmem08 : MemEqOutside [(0x1500, 0x1600)] s s8 := fun a ha => by
          have h0 := ha (0x1500, 0x1600) (by simp)
          rw [hmem78 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
            hmem67 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
            hmem56 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
            hmem05 a]
        have hs8_31' : s8.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by
          rw [hs8_31, carryPrefix_eq_split]
          simp only [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel_left]
          congr 1
          have hsplit : ∑ j ∈ Finset.range (htLHiC l), baseWDigit (htW l) (w.2.toNat % htLimHiC l) j =
              baseWDigit (htW l) (w.2.toNat % htLimHiC l) 0 +
                ∑ j ∈ Finset.range (htLHiC l - 1), baseWDigit (htW l) (w.2.toNat % htLimHiC l) (1 + j) := by
            obtain ⟨k, hk⟩ : ∃ k, htLHiC l = k + 1 := ⟨htLHiC l - 1, by omega⟩
            rw [hk, Finset.sum_range_succ', Nat.add_sub_cancel]
            have hS : ∑ j ∈ Finset.range k, baseWDigit (htW l) (w.2.toNat % htLimHiC l) (j + 1) =
                ∑ j ∈ Finset.range k, baseWDigit (htW l) (w.2.toNat % htLimHiC l) (1 + j) :=
              Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
            omega
          omega
        have hpref_lt : carryPrefix l w.1 w.2 < 2 ^ 64 := by
          have h1 := carryPrefix_lt_bound l w.1 w.2
          have h2 : (htL l - 1) * htW l ≤ 22 * 69 := Nat.mul_le_mul (by omega) (by fin_cases l <;> decide)
          omega
        have hs8_5 : s8.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
          rw [hreg78 .x5 (by decide), hreg67 .x5 (by decide), hreg56 .x5 (by decide), hregExt .x5 (by decide), hs4_5]
        have hs8_15 : s8.getReg .x15 = BitVec.ofNat 64 (htW l) := by
          rw [hreg78 .x15 (by decide), hreg67 .x15 (by decide), hreg56 .x15 (by decide), hs5_15]
        have hs8_14 : s8.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
          rw [hreg78 .x14 (by decide), hreg67 .x14 (by decide), hreg56 .x14 (by decide), hregExt .x14 (by decide),
            hreg34 .x14 (by decide), hs3_14]
        have hreg08 : RegsPreserved wotsEvalClob s s8 := fun r hr => by
          rw [hreg78 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg67 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg56 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregExt r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg34 r (by simp),
            hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hst08 := ((((((hst0.trans hst1).trans hst2).trans hstT).trans hstExt).trans hstLo).trans hstSw).trans hstHi
        -- Check `S < pref` (`[48..49]`)
        have hsubCS : CodeAt image (base + BitVec.ofNat 64 (4 * 46)) wedBlkChkS := by
          simpa [wedBlkChkS] using CodeAt.sub hcode 46 2 (by decide)
        have hoblCS : wedSymChkS.res.obligs s8 := by
          simp only [Result.obligs, wedSymChkS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8_5]
          fin_cases l <;> decide
        have hstCS := symRun_reloc wedSymChkS wedIndepChkS hsubCS s8 hs8_pc' hoblCS
        set s9 := wedSymChkS.res.st.toState s8 (wedSymChkS.res.pc.eval s8 + ((base + BitVec.ofNat 64 (4 * 46)) - 0x1000#64)) with hs9
        have hregCS : RegsPreserved [.x6] s8 s9 := SymState.regsPreserved (by decide) s8 _
        have hmemCS : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil wedMemNilChkS s8 _
        have hS_mem : s8.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10)) = BitVec.ofNat 64 (htTargetSum l) := by
          rw [hmem08 _ (fun rng hrng => by simp at hrng; subst hrng; right; simp [DATA_BASE, BitVec.toNat_add]; omega)]
          simpa [htParamField] using hro.htParam l ⟨10, by decide⟩
        have hcmpS : (BitVec.ofNat 64 (htTargetSum l)).ult (BitVec.ofNat 64 (carryPrefix l w.1 w.2)) =
            decide (htTargetSum l < carryPrefix l w.1 w.2) := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt hlt_S, bv_ofNat_toNat_of_lt hpref_lt]
        by_cases hprefOk : carryPrefix l w.1 w.2 ≤ htTargetSum l
        · -- Check `d_last = S - pref < w` (`[50..51]`)
          have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 48) := by
            simp only [hs9, SymState.toState_pc, wedSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs8_5, hs8_31', hX10, hS_mem, hcmpS,
              show ¬ (htTargetSum l < carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hs9_6 : s9.getReg .x6 = BitVec.ofNat 64 (htTargetSum l) := by
            simp only [hs9, SymState.toState_getReg, wedSymChkS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
              hs8_5, hX10, hS_mem]
          have hs9_31 : s9.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by rw [hregCS .x31 (by decide), hs8_31']
          have hs9_15 : s9.getReg .x15 = BitVec.ofNat 64 (htW l) := by rw [hregCS .x15 (by decide), hs8_15]
          have hsubCW : CodeAt image (base + BitVec.ofNat 64 (4 * 48)) wedBlkChkW := by
            simpa [wedBlkChkW] using CodeAt.sub hcode 48 2 (by decide)
          have hstCW := symRun_reloc wedSymChkW wedIndepChkW hsubCW s9 hs9_pc
            (by simp [Result.obligs, wedSymChkW.res, Oblig.all])
          set s10 := wedSymChkW.res.st.toState s9 (wedSymChkW.res.pc.eval s9 + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hs10
          have hregCW : RegsPreserved [.x7] s9 s10 := SymState.regsPreserved (by decide) s9 _
          have hmemCW : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil wedMemNilChkW s9 _
          have hdlast_eq : BitVec.ofNat 64 (htTargetSum l) - BitVec.ofNat 64 (carryPrefix l w.1 w.2) =
              BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := bv_ofNat_sub hprefOk hlt_S
          have hcmpW : (!(BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2)).ult (BitVec.ofNat 64 (htW l))) =
              decide (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) := by
            rw [bv_uge_eq, bv_ofNat_toNat_of_lt hlt_W, bv_ofNat_toNat_of_lt (by omega)]
          by_cases hdlastOk : htTargetSum l - carryPrefix l w.1 w.2 < htW l
          · -- ACCEPT! `[52..54]` + `ret [55]`
            have haccTrue : acc = true := by
              have hval : wotsValidC l w.1 w.2 = true := by
                simp [wotsValidC, hq0, hq1, hprefOk, hdlastOk]
              cases checkTarget with
              | false => exact hval
              | true => simp [acc, wotsAcceptC, hval, htok rfl]
            have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 50) := by
              simp only [hs10, SymState.toState_pc, wedSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                hs9_6, hs9_31, hs9_15, hdlast_eq, hcmpW,
                show ¬ (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hs10_7 : s10.getReg .x7 = BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := by
              simp only [hs10, SymState.toState_getReg, wedSymChkW.res, RegFile.get, E.eval, BinOp.eval,
                hs9_6, hs9_31, hdlast_eq]
            have hs10_30 : s10.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
              rw [hregCW .x30 (by decide), hregCS .x30 (by decide), hs8_30']
            have hs10_14 : s10.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
              rw [hregCW .x14 (by decide), hregCS .x14 (by decide), hs8_14]
            have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) wedBlkOk := by
              simpa [wedBlkOk] using CodeAt.sub hcode 50 3 (by decide)
            have hoblOk : wedSymOk.res.obligs s10 := by
              simp only [Result.obligs, wedSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                hs10_30, BitVec.add_zero, and_true, true_and]
              apply accessValid_of_nat <;> (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            have hstOk := symRun_reloc wedSymOk wedIndepOk hsubOk s10 hs10_pc hoblOk
            set s11 := wedSymOk.res.st.toState s10 (wedSymOk.res.pc.eval s10 + ((base + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hs11
            have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 53) := by
              simp only [hs11, SymState.toState_pc, wedSymOk.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
            have hregOk : RegsPreserved [.x10, .x11] s10 s11 := SymState.regsPreserved (by decide) s10 _
            have hmemOk_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l)] s10 s11 := by
              rw [hs11]; apply SymState.memEqOutside s10 _
              intro kv hkv a ha
              have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l) (by simp)
              simp only [wedSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl
              intro heq; simp only [Addr.eval, E.eval, hs10_30, BitVec.add_zero] at heq
              have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
            have hret := Steps.of_ret hcode 53 rfl s11 hs11_pc
            refine ⟨_, _, s11.setPC (s11.getReg .x1 &&& ~~~1#64),
              by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res, wedSymChkW.res, wedSymOk.res]; omega,
              by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res, wedSymChkW.res, wedSymOk.res]; omega,
              (((hst08.trans hstCS).trans hstCW).trans hstOk).trans hret, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · change s11.getReg .x1 &&& ~~~1#64 = _
              rw [hregOk .x1 (by decide), hregCW .x1 (by decide), hregCS .x1 (by decide), hreg08 .x1 (by decide)]
            · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs11, wedSymOk.res, RegFile.get, E.eval]
            · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs11, wedSymOk.res, RegFile.get, E.eval, hs10_14]
            · intro _ c
              rw [MachineState.getMem_setPC]
              by_cases hclast : c.val < htL l - 1
              · rw [hmemOk_out _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                  hmemCW, hmemCS]
                simp only [extractDigitC, hclast, ↓reduceIte, carryDigit]
                by_cases hclo : c.val < htLLo l
                · rw [if_pos hclo,
                    hmem78 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                    hmem67 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega)]
                  simpa using hs6_mem c.val hclo
                · rw [if_neg hclo]
                  by_cases hceq : c.val = htLLo l
                  · rw [hmem78 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                      hceq, Nat.sub_self]
                    exact hs7_slot
                  · have h1 := hs8_mem (c.val - htLLo l - 1) (by omega)
                    rw [show htLLo l + 1 + (c.val - htLLo l - 1) = c.val by omega,
                      show htLLo l + 1 - htLLo l + (c.val - htLLo l - 1) = c.val - htLLo l by omega] at h1
                    exact h1
              · have hcEq : c.val = htL l - 1 := by have := c.isLt; omega
                simp only [extractDigitC, hclast, ↓reduceIte, hcEq, lt_irrefl]
                simp only [hs11, SymState.toState_getMem, wedSymOk.res, memEval, Addr.eval, E.eval,
                  hs10_30, BitVec.add_zero, ↓reduceIte, hs10_7]
            · intro r hr
              rw [MachineState.getReg_setPC,
                hregOk r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hreg08 r hr]
            · intro a ha
              have h0 := ha (0x1500, 0x1600) (by simp)
              rw [MachineState.getMem_setPC,
                hmemOk_out a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
                hmemCW a, hmemCS a, hmem08 a ha]
          · -- Fail: `d_last ≥ w`
            have haccF : acc = false := by
              have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hdlastOk]
              cases checkTarget <;> simp [acc, wotsAcceptC, hval]
            have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 54) := by
              simp only [hs10, SymState.toState_pc, wedSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                hs9_6, hs9_31, hs9_15, hdlast_eq, hcmpW,
                show htW l ≤ htTargetSum l - carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s10 hs10_pc
            refine ⟨_, _, t,
              by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res, wedSymChkW.res]; omega,
              by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res, wedSymChkW.res]; omega,
              ((hst08.trans hstCS).trans hstCW).trans hstF,
              by rw [htpc, hregCW .x1 (by decide), hregCS .x1 (by decide), hreg08 .x1 (by decide)],
              by rw [haccF, if_neg Bool.false_ne_true, ht10],
              by rw [haccF, if_neg Bool.false_ne_true, ht11],
              fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
              fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
              fun a ha => by rw [hmemF a, hmemCW a, hmemCS a, hmem08 a ha]⟩
        · -- Fail: `pref > S`
          have haccF : acc = false := by
            have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hprefOk]
            cases checkTarget <;> simp [acc, wotsAcceptC, hval]
          have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 54) := by
            simp only [hs9, SymState.toState_pc, wedSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs8_5, hs8_31', hX10, hS_mem, hcmpS,
              show htTargetSum l < carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s9 hs9_pc
          refine ⟨_, _, t,
            by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res]; omega,
            by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSymExt.res, wedSymChkS.res]; omega,
            (hst08.trans hstCS).trans hstF,
            by rw [htpc, hregCS .x1 (by decide), hreg08 .x1 (by decide)],
            by rw [haccF, if_neg Bool.false_ne_true, ht10],
            by rw [haccF, if_neg Bool.false_ne_true, ht11],
            fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
            fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
            fun a ha => by rw [hmemF a, hmemCS a, hmem08 a ha]⟩
      · -- Fail: `checkTarget = true ∧ payload ≠ target`
        have hctT : checkTarget = true := by cases checkTarget <;> simp_all
        have hnePay : payloadC l w.1 w.2 ≠ target := fun h => htok (fun _ => h)
        have haccF : acc = false := by simp [acc, hctT, wotsAcceptC, hnePay]
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
          simp only [hs3, SymState.toState_pc, wedSym2.res, E.eval, CmpOp.eval, hs2_11, hctT]
          exact bv_reloc_off base _ _ _ rfl
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) wedBlk3 := by
          simpa [wedBlk3] using CodeAt.sub hcode 29 1 (by decide)
        have hst3 := symRun_reloc wedSym3 wedIndep3 hsub3 s3 hs3_pc
          (by simp [Result.obligs, wedSym3.res, Oblig.all])
        set s4 := wedSym3.res.st.toState s3 (wedSym3.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs4
        have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 target := by
          rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hreg0 .x12 (by decide), ha2]
        have hneBv : (BitVec.ofNat 64 (payloadC l w.1 w.2) != BitVec.ofNat 64 target) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; apply hnePay
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt hpay_lt, bv_ofNat_toNat_of_lt htgt] at this
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 54) := by
          simp only [hs4, SymState.toState_pc, wedSym3.res, E.eval, CmpOp.eval, hs3_14, hs3_12, hneBv, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hreg34 : RegsPreserved [] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmem34 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil wedMemNil3 s3 _
        obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s4 hs4_pc
        refine ⟨_, _, t,
          by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSym3.res],
          by simp [wedSym0.res, wedSym1.res, wedSym2.res, wedSym3.res],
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
    · -- Fail: `q1 ≥ Q1`
      have haccF : acc = false := by
        have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hq1]
        cases checkTarget <;> simp [acc, wotsAcceptC, hval]
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 54) := by
        simp only [hs2, SymState.toState_pc, wedSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_5, hs1_29, hX7, hX9, hlimHi, hQ1_mem, hq1_eq, hcmp1,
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
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 54) := by
      simp only [hs1, SymState.toState_pc, wedSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        ha0, hsh7, hhtOff6', hhtOff8',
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


/-! ============================================================================
    SECTION 5V: verify's `wots_eval_digest` (`VF_CODE_wots_eval_digest`, 52 insns)

    Digit-first: the digit loop runs over the whole `lo` and `hi` words, so `q0 = lo / W ^ LLo` (saved by
    `[24]` `mv a4, t3` at the switch) and `q1 = hi / W ^ LHiC` (`t3` after the loop) come out of it, and
    `htLimLo` / `htLimHiC` (fields 6, 7) are never read: the spec needs only `RodataAt`. The `q0 < R`,
    `q1 < Q1`, target and checksum checks follow the loop.
    ============================================================================ -/

/-- Base-`W` digit `j` of `x` only depends on `x % W ^ n` for `j < n`. -/
theorem baseWDigit_mod_pow (W x n j : Nat) (hj : j < n) :
    baseWDigit W (x % W ^ n) j = baseWDigit W x j := by
  unfold baseWDigit
  have h1 : W ^ n = W ^ j * W ^ (n - j) := by rw [← pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self W (by omega : n - j ≠ 0))]

private theorem baseWDigit_limLo (l : Fin 4) (x j : Nat) (hj : j < htLLo l) :
    baseWDigit (htW l) (x % htLimLo l) j = baseWDigit (htW l) x j :=
  baseWDigit_mod_pow _ _ _ _ hj

private theorem baseWDigit_limHiC (l : Fin 4) (x j : Nat) (hj : j < htLHiC l) :
    baseWDigit (htW l) (x % htLimHiC l) j = baseWDigit (htW l) x j :=
  baseWDigit_mod_pow _ _ _ _ hj

/-- `carryPrefix` as digit sums of the whole words. -/
private theorem carryPrefix_eq_full (l : Fin 4) (lo hi : Word) :
    carryPrefix l lo hi =
      (∑ j ∈ Finset.range (htLLo l), baseWDigit (htW l) lo.toNat j) +
      (∑ j ∈ Finset.range (htLHiC l), baseWDigit (htW l) hi.toNat j) := by
  rw [carryPrefix_eq_split]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => baseWDigit_limLo l _ j (Finset.mem_range.mp hj)
  · exact Finset.sum_congr rfl fun j hj => baseWDigit_limHiC l _ j (Finset.mem_range.mp hj)

private def wevBlkP : List (BitVec 32) := VF_CODE_wots_eval_digest.take 23
private def wevBlkHd : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 23).take 1
private def wevBlkMv : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 24).take 9
private def wevBlkBody : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 26).take 7
private def wevBlkA : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 33).take 2
private def wevBlkB : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 35).take 2
private def wevBlkC : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 37).take 3
private def wevBlkD : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 40).take 1
private def wevBlkChkS : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 41).take 2
private def wevBlkChkW : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 43).take 2
private def wevBlkOk : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 45).take 3
private def wevBlkFail : List (BitVec 32) := (VF_CODE_wots_eval_digest.drop 49).take 2

shrincs_block wevSymP := symRunGp {} wevBlkP 0x1000#64 32
shrincs_block wevSymHd := symRun {} wevBlkHd 0x1000#64 4
shrincs_block wevSymMv := symRun {} wevBlkMv 0x1000#64 12
shrincs_block wevSymBody := symRun {} wevBlkBody 0x1000#64 10
shrincs_block wevSymA := symRun {} wevBlkA 0x1000#64 4
shrincs_block wevSymB := symRun {} wevBlkB 0x1000#64 4
shrincs_block wevSymC := symRun {} wevBlkC 0x1000#64 6
shrincs_block wevSymD := symRun {} wevBlkD 0x1000#64 4
shrincs_block wevSymChkS := symRun {} wevBlkChkS 0x1000#64 4
shrincs_block wevSymChkW := symRun {} wevBlkChkW 0x1000#64 4
shrincs_block wevSymOk := symRun {} wevBlkOk 0x1000#64 6
shrincs_block wevSymFail := symRun {} wevBlkFail 0x1000#64 4

private theorem wevIndepP : allPcIndep wevBlkP = true := by decide
private theorem wevIndepHd : allPcIndep wevBlkHd = true := by decide
private theorem wevIndepMv : allPcIndep wevBlkMv = true := by decide
private theorem wevIndepBody : allPcIndep wevBlkBody = true := by decide
private theorem wevIndepA : allPcIndep wevBlkA = true := by decide
private theorem wevIndepB : allPcIndep wevBlkB = true := by decide
private theorem wevIndepC : allPcIndep wevBlkC = true := by decide
private theorem wevIndepD : allPcIndep wevBlkD = true := by decide
private theorem wevIndepChkS : allPcIndep wevBlkChkS = true := by decide
private theorem wevIndepChkW : allPcIndep wevBlkChkW = true := by decide
private theorem wevIndepOk : allPcIndep wevBlkOk = true := by decide
private theorem wevIndepFail : allPcIndep wevBlkFail = true := by decide

private theorem wevMemNilP : wevSymP.res.st.mem = [] := rfl
private theorem wevMemNilHd : wevSymHd.res.st.mem = [] := rfl
private theorem wevMemNilA : wevSymA.res.st.mem = [] := rfl
private theorem wevMemNilB : wevSymB.res.st.mem = [] := rfl
private theorem wevMemNilC : wevSymC.res.st.mem = [] := rfl
private theorem wevMemNilD : wevSymD.res.st.mem = [] := rfl
private theorem wevMemNilChkS : wevSymChkS.res.st.mem = [] := rfl
private theorem wevMemNilChkW : wevSymChkW.res.st.mem = [] := rfl
private theorem wevMemNilFail : wevSymFail.res.st.mem = [] := rfl

/-- `rem` iterations of verify's digit loop (`[23]` head `bne a3, a6` taken, then `[26..32]`), for
    iterations `i .. e-1` that avoid the lo/hi switch index `nlo`. Digit `i` is digit `i - o` of `r`;
    `t3` ends as `r / W ^ (e - o)`. -/
private theorem wev_run {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_wots_eval_digest) (W nlo n r o e : Nat) (hr : r < 2 ^ 64)
    (hW0 : 0 < W) (hW : W < 2 ^ 64) (hn : n ≤ 22) (hnlo : nlo ≤ n) (he : e ≤ n) :
    ∀ (rem i pref : Nat) (_hi : i + rem = e) (_hpos : 0 < rem) (_ho : o ≤ i)
      (_havoid : nlo < i ∨ e ≤ nlo) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 23) →
      s.getReg .x28 = BitVec.ofNat 64 (r / W ^ (i - o)) →
      s.getReg .x15 = BitVec.ofNat 64 W →
      s.getReg .x16 = BitVec.ofNat 64 nlo →
      s.getReg .x17 = BitVec.ofNat 64 n →
      s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i) →
      s.getReg .x31 = BitVec.ofNat 64 pref →
      s.getReg .x13 = BitVec.ofNat 64 i →
      ∃ t,
        Steps image s (8 * rem) (14 * rem) t ∧
        (e < n → t.pc = base + BitVec.ofNat 64 (4 * 23)) ∧
        (e = n → t.pc = base + BitVec.ofNat 64 (4 * 33)) ∧
        t.getReg .x28 = BitVec.ofNat 64 (r / W ^ (e - o)) ∧
        t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * e) ∧
        t.getReg .x31 = BitVec.ofNat 64 (pref + ∑ j ∈ Finset.range rem, baseWDigit W r (i - o + j)) ∧
        t.getReg .x13 = BitVec.ofNat 64 e ∧
        (∀ j : Nat, j < rem →
          t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + j))) =
            BitVec.ofNat 64 (baseWDigit W r (i - o + j))) ∧
        RegsPreserved [.x6, .x13, .x28, .x30, .x31] s t ∧
        MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ m ih =>
    intro i pref hi _ hoi havoid s hpc h28 h15 h16 h17 h30 h31 h13
    have hne : i ≠ nlo := by omega
    -- `[23]` head `bne a3, a6, wed_same` (taken)
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) wevBlkHd := by
      simpa [wevBlkHd] using CodeAt.sub hcode 23 1 (by decide)
    have hstH := symRun_reloc wevSymHd wevIndepHd hsubH s hpc (by simp [Result.obligs, wevSymHd.res, Oblig.all])
    set s0 := wevSymHd.res.st.toState s (wevSymHd.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs0
    have hregH : RegsPreserved [] s s0 := SymState.regsPreserved (by decide) s _
    have hmemH : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil wevMemNilHd s _
    have hneBv : (BitVec.ofNat 64 i != BitVec.ofNat 64 nlo) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hne
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [hs0, SymState.toState_pc, wevSymHd.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16, hneBv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have g : ∀ r, s0.getReg r = s.getReg r := fun r => hregH r (by simp)
    have h28' := (g .x28).trans h28
    have h15' := (g .x15).trans h15
    have h17' := (g .x17).trans h17
    have h30' := (g .x30).trans h30
    have h31' := (g .x31).trans h31
    have h13' := (g .x13).trans h13
    -- `[26..32]` body
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) wevBlkBody := by
      simpa [wevBlkBody] using CodeAt.sub hcode 26 7 (by decide)
    have hobl : wevSymBody.res.obligs s0 := by
      simp only [Result.obligs, wevSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30',
        BitVec.add_zero, and_true, true_and]
      apply accessValid_of_nat <;>
        (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hst := symRun_reloc wevSymBody wevIndepBody hsub s0 hs0_pc hobl
    set s1 := wevSymBody.res.st.toState s0 (wevSymBody.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 26)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s0 s1 := SymState.regsPreserved (by decide) s0 _
    have hreg : RegsPreserved [.x6, .x13, .x28, .x30, .x31] s s1 := fun r hr => (hreg1 r hr).trans (g r)
    have hmem_out0 : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1))] s0 s1 := by
      rw [hs1]; apply SymState.memEqOutside s0 _
      intro kv hkv a ha
      have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1)) (by simp)
      simp only [wevSymBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; simp only [Addr.eval, E.eval, h30', BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
    have hmem_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * (i + 1))] s s1 :=
      fun a ha => (hmem_out0 a ha).trans (hmemH a)
    have hr_div_lt : r / W ^ (i - o) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
    have hdig : rv64_remu (BitVec.ofNat 64 (r / W ^ (i - o))) (BitVec.ofNat 64 W) =
        BitVec.ofNat 64 (baseWDigit W r (i - o)) :=
      rv64_remu_ofNat _ _ hr_div_lt hW0 hW
    have hqnext : rv64_divu (BitVec.ofNat 64 (r / W ^ (i - o))) (BitVec.ofNat 64 W) =
        BitVec.ofNat 64 (r / W ^ (i + 1 - o)) := by
      rw [rv64_divu_ofNat _ _ hr_div_lt hW0 hW, Nat.div_div_eq_div_mul, ← pow_succ,
        show i + 1 - o = i - o + 1 by omega]
    have hs1_slot : s1.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (baseWDigit W r (i - o)) := by
      simp only [hs1, SymState.toState_getMem, wevSymBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h28', h15', h30', BitVec.add_zero, ↓reduceIte, hdig]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (r / W ^ (i + 1 - o)) := by
      simp only [hs1, SymState.toState_getReg, wevSymBody.res, RegFile.get, E.eval, BinOp.eval, h28', h15', hqnext]
    have hs1_30 : s1.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (i + 1)) := by
      simp only [hs1, SymState.toState_getReg, wevSymBody.res, RegFile.get, E.eval, BinOp.eval, h30']
      rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
    have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit W r (i - o)) := by
      simp only [hs1, SymState.toState_getReg, wevSymBody.res, RegFile.get, E.eval, BinOp.eval, h28', h15', h31', hdig,
        bv_ofNat_add]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs1, SymState.toState_getReg, wevSymBody.res, RegFile.get, E.eval, BinOp.eval, h13', bv_ofNat_add]
    have hcmp : (BitVec.ofNat 64 i + 1#64).ult (BitVec.ofNat 64 n) = decide (i + 1 < n) := by
      rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hpcT : i + 1 < n → s1.pc = base + BitVec.ofNat 64 (4 * 23) := fun hlt => by
      simp only [hs1, SymState.toState_pc, wevSymBody.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
        hcmp, hlt, decide_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hpcF : i + 1 = n → s1.pc = base + BitVec.ofNat 64 (4 * 33) := fun heq => by
      simp only [hs1, SymState.toState_pc, wevSymBody.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
        hcmp, show ¬ (i + 1 < n) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    cases m with
    | zero =>
      have he1 : i + 1 = e := by omega
      refine ⟨s1, Steps.of_eq (hstH.trans hst) (by decide) (by decide),
        fun h => hpcT (by omega), fun h => hpcF (by omega), by rw [hs1_28, he1],
        by rw [hs1_30, he1], by simpa using hs1_31, by rw [hs1_13, he1], ?_, hreg, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_slot
      · exact hmem_out.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega)
    | succ m' =>
      obtain ⟨t, hstT, htpc1, htpc2, ht28, ht30, ht31, ht13, htmem, hreg1T, hmem1T⟩ :=
        ih (i + 1) (pref + baseWDigit W r (i - o)) (by omega) (by omega) (by omega) (by omega)
          s1 (hpcT (by omega)) hs1_28
          (by rw [hreg .x15 (by decide), h15]) (by rw [hreg .x16 (by decide), h16])
          (by rw [hreg .x17 (by decide), h17]) hs1_30 hs1_31 hs1_13
      refine ⟨t, Steps.of_eq ((hstH.trans hst).trans hstT)
          (by simp [wevSymHd.res, wevSymBody.res]; omega) (by simp [wevSymHd.res, wevSymBody.res]; omega),
        htpc1, htpc2, ht28, ht30, ?_, ht13, ?_, hreg.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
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
          rw [show i + (j' + 1) = i + 1 + j' by omega, show i - o + (j' + 1) = i + 1 - o + j' by omega]
          exact h1
      · refine (hmem_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega
        · intro a ha rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * i, ADDR_WOTS_DIG.toNat + 8 * e) (by simp); omega

/-- The lo/hi switch iteration `i = nlo`: `[23]` head not taken, `[24]` `mv a4, t3` (saves `q`, the
    leftover of the lo word), `[25]` `mv t3, t4`, then `[26..32]`. -/
private theorem wev_switch {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_wots_eval_digest) (W nlo n r pref : Nat) (q : Word) (hr : r < 2 ^ 64)
    (hW0 : 0 < W) (hW : W < 2 ^ 64) (hn : n ≤ 22) (hlt : nlo + 1 < n) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 23))
    (h28 : s.getReg .x28 = q)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 r)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 W)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 nlo)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 n)
    (h30 : s.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * nlo))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 pref)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 nlo) :
    ∃ t, Steps image s 10 16 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 23) ∧
      t.getReg .x14 = q ∧
      t.getReg .x28 = BitVec.ofNat 64 (r / W ^ (nlo + 1 - nlo)) ∧
      t.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (nlo + 1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (pref + baseWDigit W r 0) ∧
      t.getReg .x13 = BitVec.ofNat 64 (nlo + 1) ∧
      t.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * nlo)) = BitVec.ofNat 64 (baseWDigit W r 0) ∧
      RegsPreserved [.x6, .x13, .x14, .x28, .x30, .x31] s t ∧
      MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1))] s t := by
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) wevBlkHd := by
    simpa [wevBlkHd] using CodeAt.sub hcode 23 1 (by decide)
  have hstH := symRun_reloc wevSymHd wevIndepHd hsubH s hpc (by simp [Result.obligs, wevSymHd.res, Oblig.all])
  set s0 := wevSymHd.res.st.toState s (wevSymHd.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs0
  have hregH : RegsPreserved [] s s0 := SymState.regsPreserved (by decide) s _
  have hmemH : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil wevMemNilHd s _
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hs0, SymState.toState_pc, wevSymHd.res, E.eval, BinOp.eval, CmpOp.eval, h13, h16,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  have g : ∀ r, s0.getReg r = s.getReg r := fun r => hregH r (by simp)
  have h28' := (g .x28).trans h28
  have h29' := (g .x29).trans h29
  have h15' := (g .x15).trans h15
  have h17' := (g .x17).trans h17
  have h30' := (g .x30).trans h30
  have h31' := (g .x31).trans h31
  have h13' := (g .x13).trans h13
  -- `[24..32]`: `mv a4, t3`, `mv t3, t4` + body
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) wevBlkMv := by
    simpa [wevBlkMv] using CodeAt.sub hcode 24 9 (by decide)
  have hobl : wevSymMv.res.obligs s0 := by
    simp only [Result.obligs, wevSymMv.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h30',
      BitVec.add_zero, and_true, true_and]
    apply accessValid_of_nat <;>
      (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hst := symRun_reloc wevSymMv wevIndepMv hsub s0 hs0_pc hobl
  set s1 := wevSymMv.res.st.toState s0 (wevSymMv.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x6, .x13, .x14, .x28, .x30, .x31] s0 s1 := SymState.regsPreserved (by decide) s0 _
  have hmem_out0 : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1))] s0 s1 := by
    rw [hs1]; apply SymState.memEqOutside s0 _
    intro kv hkv a ha
    have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * nlo, ADDR_WOTS_DIG.toNat + 8 * (nlo + 1)) (by simp)
    simp only [wevSymMv.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, h30', BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
  have hdig : rv64_remu (BitVec.ofNat 64 r) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (baseWDigit W r 0) := by
    rw [rv64_remu_ofNat _ _ hr hW0 hW]; simp [baseWDigit]
  have hq : rv64_divu (BitVec.ofNat 64 r) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (r / W ^ (nlo + 1 - nlo)) := by
    rw [rv64_divu_ofNat _ _ hr hW0 hW, show nlo + 1 - nlo = 1 by omega, pow_one]
  have hcmp : (BitVec.ofNat 64 nlo + 1#64).ult (BitVec.ofNat 64 n) = decide (nlo + 1 < n) := by
    rw [bv_ult_eq, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨s1, Steps.of_eq (hstH.trans hst) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun r hr => (hreg1 r hr).trans (g r), fun a ha => (hmem_out0 a ha).trans (hmemH a)⟩
  · simp only [hs1, SymState.toState_pc, wevSymMv.res, E.eval, BinOp.eval, CmpOp.eval, h13', h17',
      hcmp, hlt, decide_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  · simp only [hs1, SymState.toState_getReg, wevSymMv.res, RegFile.get, E.eval, h28']
  · simp only [hs1, SymState.toState_getReg, wevSymMv.res, RegFile.get, E.eval, BinOp.eval, h29', h15', hq]
  · simp only [hs1, SymState.toState_getReg, wevSymMv.res, RegFile.get, E.eval, BinOp.eval, h30']
    rw [BitVec.add_assoc, bv_ofNat_add]; exact congrArg (ADDR_WOTS_DIG + BitVec.ofNat 64 ·) (by omega)
  · simp only [hs1, SymState.toState_getReg, wevSymMv.res, RegFile.get, E.eval, BinOp.eval, h29', h15', h31', hdig,
      bv_ofNat_add]
  · simp only [hs1, SymState.toState_getReg, wevSymMv.res, RegFile.get, E.eval, BinOp.eval, h13', bv_ofNat_add]
  · simp only [hs1, SymState.toState_getMem, wevSymMv.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h29', h15', h30', BitVec.add_zero, ↓reduceIte, hdig]

/-- Full specification of verify's `wots_eval_digest` (`VF_CODE_wots_eval_digest`, 52 insns): the statement of
`wotsEvalDigest_spec` on the table without the sign-only dwords (`RodataAt`). -/
theorem wotsEvalDigestV_spec {image : Image} {base : Word}
    (hcode : CodeAt image base VF_CODE_wots_eval_digest) (s : MachineState)
    (hro : RodataAt s) (hpc : s.pc = base) (h3 : s.getReg .x3 = GP) (l : Fin 4)
    (checkTarget : Bool) (target : Nat) (htgt : target < 2 ^ 64) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l.val)
    (ha1 : s.getReg .x11 = if checkTarget then 1#64 else 0#64)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 target)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    let w := merkleWords ans
    let acc := if checkTarget then wotsAcceptC l w.1 w.2 target else wotsValidC l w.1 w.2
    ∃ st cyc t,
      st ≤ 230 ∧ cyc ≤ 680 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if acc then 1#64 else 0#64) ∧
      t.getReg .x11 = (if acc then BitVec.ofNat 64 (payloadC l w.1 w.2) else 0#64) ∧
      (acc = true → WotsDigInMem t l w.1 w.2) ∧
      RegsPreserved wotsEvalClob s t ∧
      MemEqOutside [(0x1500, 0x1600)] s t := by
  intro w acc
  have hpos_ll : 0 < htLimLo l := htLimLo_pos l
  have hpos_lh : 0 < htLimHiC l := htLimHiC_pos l
  have hlt_R : htR l < 2 ^ 64 := by fin_cases l <;> decide
  have hR_le : htR l ≤ 1024 := by fin_cases l <;> decide
  have hlt_Q1 : htQ1 l < 2 ^ 64 := by fin_cases l <;> decide
  have hlt_S : htTargetSum l < 2 ^ 64 := by fin_cases l <;> decide
  have hlt_W : htW l < 2 ^ 64 := by fin_cases l <;> decide
  have hL_le := htL_le_23 l
  have hL_eq := htL_eq l
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hnlo_pos : 0 < htLLo l := by fin_cases l <;> decide
  have hnhi2 : 2 ≤ htLHiC l := by fin_cases l <;> decide
  have hW_pos : 0 < htW l := htW_pos l
  have hn22 : htLLo l + htLHiC l ≤ 22 := by omega
  have hq0_lt : w.1.toNat / htLimLo l < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) w.1.isLt
  have hq1_lt : w.2.toNat / htLimHiC l < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) w.2.isLt
  have hhtOff' : ∀ (f : Fin 16),
      (BitVec.ofNat 64 l.val <<< 7) + BitVec.ofNat 64 (0xfffcb0 + 8 * f.val) =
        DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val) := fun f => by
    apply BitVec.eq_of_toNat_eq
    have := l.isLt; have := f.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat l.val 7 (by decide) (by omega)]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hhtOff3' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcc8#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3) :=
    hhtOff' ⟨3, by decide⟩
  have hhtOff4' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcd0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4) :=
    hhtOff' ⟨4, by decide⟩
  have hhtOff5' : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcd8#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5) :=
    hhtOff' ⟨5, by decide⟩
  -- `t0 = 0x1000000 + 128 l` (`= DATA_BASE + 128 l + 848`); fields are loaded at `t0 - 848 + 8 f`
  have hX : ∀ (f : Nat) (c : Word), f < 16 → c.toNat = 18446744073709551616 - 848 + 8 * f →
      (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + c = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f) := by
    intro f c hf hc
    apply BitVec.eq_of_toNat_eq
    have := l.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, bv_shl_ofNat_toNat l.val 7 (by decide) (by omega), hc]
    simp only [DATA_BASE, BitVec.toNat_ofNat]; omega
  have hX8 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550832#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 8) := hX 8 _ (by decide) rfl
  have hX9 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550840#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9) := hX 9 _ (by decide) rfl
  have hX10 : (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 + 18446744073709550848#64 =
      DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10) := hX 10 _ (by decide) rfl
  -- The fields verify reads (none of them sign-only)
  have hW_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 3)) = BitVec.ofNat 64 (htW l) := by
    simpa [htParamField] using hro.htParam l ⟨3, by decide⟩
  have hnlo_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4)) = BitVec.ofNat 64 (htLLo l) := by
    simpa [htParamField] using hro.htParam l ⟨4, by decide⟩
  have hnhi_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5)) = BitVec.ofNat 64 (htLHiC l) := by
    simpa [htParamField] using hro.htParam l ⟨5, by decide⟩
  have hR_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 8)) = BitVec.ofNat 64 (htR l) := by
    simpa [htParamField] using hro.htParam l ⟨8, by decide⟩
  have hQ1_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9)) = BitVec.ofNat 64 (htQ1 l) := by
    simpa [htParamField] using hro.htParam l ⟨9, by decide⟩
  have hS_mem : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10)) = BitVec.ofNat 64 (htTargetSum l) := by
    simpa [htParamField] using hro.htParam l ⟨10, by decide⟩
  have hfailFrom : ∀ (u : MachineState), u.pc = base + BitVec.ofNat 64 (4 * 49) →
      ∃ t, Steps image u 3 3 t ∧ t.pc = u.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = 0#64 ∧ t.getReg .x11 = 0#64 ∧
        RegsPreserved [.x10, .x11] u t ∧ (∀ a, t.getMem a = u.getMem a) := fun u hupc => by
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) wevBlkFail := by
      simpa [wevBlkFail] using CodeAt.sub hcode 49 2 (by decide)
    have hstF := symRun_reloc wevSymFail wevIndepFail hsubF u hupc
      (by simp [Result.obligs, wevSymFail.res, Oblig.all])
    set u1 := wevSymFail.res.st.toState u (wevSymFail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 51) := by
      simp only [hu1, SymState.toState_pc, wevSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregF : RegsPreserved [.x10, .x11] u u1 := SymState.regsPreserved (by decide) u _
    have hmemF : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil wevMemNilFail u _
    have hret := Steps.of_ret hcode 51 rfl u1 hu1_pc
    refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hstF.trans hret) rfl rfl,
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hregF .x1 (by decide)],
      by rw [MachineState.getReg_setPC]; simp [hu1, wevSymFail.res, RegFile.get, E.eval],
      by rw [MachineState.getReg_setPC]; simp [hu1, wevSymFail.res, RegFile.get, E.eval],
      fun r hr => by rw [MachineState.getReg_setPC, hregF r hr],
      fun a => by rw [MachineState.getMem_setPC, hmemF a]⟩
  -- Helper: merkleWords(ans).2
  have hw1_def : ans.extractLsb' 0 64 = w.1 := rfl
  have hw2_eq : ((ans.extractLsb' 64 64 <<< 3) >>> 3) |||
      (rv64_remu (rv64_remu (ans.extractLsb' 128 64) 5#64 + rv64_remu (ans.extractLsb' 192 64) 5#64) 5#64 <<< 61) = w.2 := by
    rw [digestNodeM_hi_rv64, quintOf_rv64]; rfl
  -- Block P (`[0..22]`): `t3 = lo`, `t4 = hi`, `t0`, `a5 = W`, `a6 = LLo`, `a7 = LLo + LHiC`, `t5`, `t6`, `a3`
  have hsubP : CodeAt image base wevBlkP := by simpa [wevBlkP] using CodeAt.sub hcode 0 23 (by decide)
  have hoblP : wevSymP.res.obligs s := by
    simp only [Result.obligs, wevSymP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    fin_cases l <;> decide
  have hstP := symRunGp_reloc (h3 := by gp3) wevSymP wevIndepP hsubP s hpc hoblP
  set s1 := wevSymP.res.st.toState s (wevSymP.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hregP : RegsPreserved [.x5, .x6, .x7, .x13, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s s1 :=
    SymState.regsPreserved (by decide) s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil wevMemNilP s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [hs1, SymState.toState_pc, wevSymP.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hs1_5 : s1.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
    simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh7]
  have hs1_28 : s1.getReg .x28 = w.1 := by
    simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1040#64 : Word) = ADDR_HOUT from rfl, hm0, hw1_def]
  have hs1_29 : s1.getReg .x29 = w.2 := by
    simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl,
      show (0x1050#64 : Word) = ADDR_HOUT + 16#64 from rfl,
      show (0x1058#64 : Word) = ADDR_HOUT + 24#64 from rfl,
      hm1, hm2, hm3, show (3#64 : Word).toNat % 64 = 3 from rfl,
      show (61#64 : Word).toNat % 64 = 61 from rfl, hw2_eq]
  have hs1_15 : s1.getReg .x15 = BitVec.ofNat 64 (htW l) := by
    simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      ha0, hsh7, hhtOff3', hW_mem]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (htLLo l) := by
    simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      ha0, hsh7, hhtOff4', hnlo_mem]
  have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 (htLLo l + htLHiC l) := by
    have h : s1.getReg .x17 = s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 5)) +
        s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 4)) := by
      simp only [hs1, SymState.toState_getReg, wevSymP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        ha0, hsh7, hhtOff4', hhtOff5']
    rw [h, hnlo_mem, hnhi_mem, bv_ofNat_add, Nat.add_comm]
  have hs1_30 : s1.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * 0) := by
    simp [hs1, wevSymP.res, RegFile.get, E.eval, ADDR_WOTS_DIG]
  have hs1_31 : s1.getReg .x31 = BitVec.ofNat 64 0 := by simp [hs1, wevSymP.res, RegFile.get, E.eval]
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0 := by simp [hs1, wevSymP.res, RegFile.get, E.eval]
  -- Lo phase: iterations `0 .. nlo-1` take digits `0 ..` of the whole `lo`
  obtain ⟨s6, hstLo, hs6_pc, -, hs6_28, hs6_30, hs6_31, hs6_13, hs6_mem, hreg56, hmem56⟩ :=
    wev_run hcode (htW l) (htLLo l) (htLLo l + htLHiC l) w.1.toNat 0 (htLLo l)
      w.1.isLt hW_pos hlt_W hn22 (by omega) (by omega)
      (htLLo l) 0 0 (by simp) hnlo_pos (le_refl 0) (Or.inr le_rfl) s1 hs1_pc
      (by rw [hs1_28]; simp) hs1_15 hs1_16 hs1_17 hs1_30 hs1_31 hs1_13
  -- Switch iteration `nlo`: `a4 = q0`, `mv t3, t4`, then digit 0 of `hi`
  obtain ⟨s7, hstSw, hs7_pc, hs7_14, hs7_28, hs7_30, hs7_31, hs7_13, hs7_slot, hreg67, hmem67⟩ :=
    wev_switch hcode (htW l) (htLLo l) (htLLo l + htLHiC l) w.2.toNat _ _ w.2.isLt hW_pos hlt_W
      hn22 (by omega) s6 (hs6_pc (by omega)) hs6_28
      (by rw [hreg56 .x29 (by decide), hs1_29]; simp)
      (by rw [hreg56 .x15 (by decide), hs1_15]) (by rw [hreg56 .x16 (by decide), hs1_16])
      (by rw [hreg56 .x17 (by decide), hs1_17]) hs6_30 hs6_31 hs6_13
  -- Hi phase: iterations `nlo+1 .. nlo+nhi-1` take digits `1..` of the whole `hi`
  obtain ⟨s8, hstHi, -, hs8_pc, hs8_28, hs8_30, hs8_31, -, hs8_mem, hreg78, hmem78⟩ :=
    wev_run hcode (htW l) (htLLo l) (htLLo l + htLHiC l) w.2.toNat (htLLo l)
      (htLLo l + htLHiC l) w.2.isLt hW_pos hlt_W hn22 (by omega) le_rfl
      (htLHiC l - 1) (htLLo l + 1) _ (by omega) (by omega) (by omega) (Or.inl (by omega)) s7 hs7_pc hs7_28
      (by rw [hreg67 .x15 (by decide), hreg56 .x15 (by decide), hs1_15])
      (by rw [hreg67 .x16 (by decide), hreg56 .x16 (by decide), hs1_16])
      (by rw [hreg67 .x17 (by decide), hreg56 .x17 (by decide), hs1_17])
      hs7_30 hs7_31 hs7_13
  have hs8_pc' := hs8_pc rfl
  have hs8_30' : s8.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
    rw [hs8_30, show htLLo l + htLHiC l = htL l - 1 by omega]
  -- `t3 = q1`, `a4 = q0` after the loop
  have hs8_28' : s8.getReg .x28 = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
    rw [hs8_28, show htLLo l + htLHiC l - htLLo l = htLHiC l by omega]; rfl
  have hs8_14 : s8.getReg .x14 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by
    rw [hreg78 .x14 (by decide), hs7_14, Nat.sub_zero]; rfl
  have hmem08 : MemEqOutside [(0x1500, 0x1600)] s s8 := fun a ha => by
    have h0 := ha (0x1500, 0x1600) (by simp)
    rw [hmem78 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
      hmem67 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
      hmem56 a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
      hmemP a]
  have hs8_31' : s8.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by
    rw [hs8_31, carryPrefix_eq_full]
    simp only [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel_left]
    congr 1
    have hsplit : ∑ j ∈ Finset.range (htLHiC l), baseWDigit (htW l) w.2.toNat j =
        baseWDigit (htW l) w.2.toNat 0 +
          ∑ j ∈ Finset.range (htLHiC l - 1), baseWDigit (htW l) w.2.toNat (1 + j) := by
      obtain ⟨k, hk⟩ : ∃ k, htLHiC l = k + 1 := ⟨htLHiC l - 1, by omega⟩
      rw [hk, Finset.sum_range_succ', Nat.add_sub_cancel]
      have hS : ∑ j ∈ Finset.range k, baseWDigit (htW l) w.2.toNat (j + 1) =
          ∑ j ∈ Finset.range k, baseWDigit (htW l) w.2.toNat (1 + j) :=
        Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
      omega
    omega
  have hpref_lt : carryPrefix l w.1 w.2 < 2 ^ 64 := by
    have h1 := carryPrefix_lt_bound l w.1 w.2
    have h2 : (htL l - 1) * htW l ≤ 22 * 69 := Nat.mul_le_mul (by omega) (by fin_cases l <;> decide)
    omega
  -- The `L - 1` explicit digits are in `ADDR_WOTS_DIG[0..L-2]`
  have hdig8 : ∀ c : Nat, c < htL l - 1 →
      s8.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (carryDigit l w.1 w.2 c) := by
    intro c hc
    simp only [carryDigit]
    by_cases hclo : c < htLLo l
    · rw [if_pos hclo, baseWDigit_limLo l _ _ hclo,
        hmem78 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
        hmem67 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega)]
      simpa using hs6_mem c hclo
    · rw [if_neg hclo, baseWDigit_limHiC l _ _ (by omega)]
      by_cases hceq : c = htLLo l
      · rw [hmem78 _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
          hceq, Nat.sub_self]
        exact hs7_slot
      · have h1 := hs8_mem (c - htLLo l - 1) (by omega)
        rw [show htLLo l + 1 + (c - htLLo l - 1) = c by omega,
          show htLLo l + 1 - htLLo l + (c - htLLo l - 1) = c - htLLo l by omega] at h1
        exact h1
  have hs8_5 : s8.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
    rw [hreg78 .x5 (by decide), hreg67 .x5 (by decide), hreg56 .x5 (by decide), hs1_5]
  have hs8_11 : s8.getReg .x11 = s.getReg .x11 := by
    rw [hreg78 .x11 (by decide), hreg67 .x11 (by decide), hreg56 .x11 (by decide), hregP .x11 (by decide)]
  have hs8_15 : s8.getReg .x15 = BitVec.ofNat 64 (htW l) := by
    rw [hreg78 .x15 (by decide), hreg67 .x15 (by decide), hreg56 .x15 (by decide), hs1_15]
  have hreg08 : RegsPreserved wotsEvalClob s s8 := fun r hr => by
    rw [hreg78 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg67 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg56 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hst08 := ((hstP.trans hstLo).trans hstSw).trans hstHi
  have hfar : ∀ f : Nat, f < 16 → MemEqOutside [(0x1500, 0x1600)] s s8 →
      s8.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f)) =
        s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f)) := fun f hf hm => by
    have := l.isLt
    exact hm _ (fun rng hrng => by simp at hrng; subst hrng; right; simp [DATA_BASE, BitVec.toNat_add]; omega)
  -- Check `q0 < R` (`[33..34]`)
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) wevBlkA := by
    simpa [wevBlkA] using CodeAt.sub hcode 33 2 (by decide)
  have hoblA : wevSymA.res.obligs s8 := by
    simp only [Result.obligs, wevSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs8_5]
    fin_cases l <;> decide
  have hstA := symRun_reloc wevSymA wevIndepA hsubA s8 hs8_pc' hoblA
  set s9 := wevSymA.res.st.toState s8 (wevSymA.res.pc.eval s8 + ((base + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs9
  have hregA : RegsPreserved [.x7] s8 s9 := SymState.regsPreserved (by decide) s8 _
  have hmemA : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil wevMemNilA s8 _
  have hR8 : s8.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 8)) = BitVec.ofNat 64 (htR l) := by
    rw [hfar 8 (by decide) hmem08]; exact hR_mem
  have hcmpA : (!(BitVec.ofNat 64 (w.1.toNat / htLimLo l)).ult (BitVec.ofNat 64 (htR l))) =
      decide (htR l ≤ w.1.toNat / htLimLo l) := by
    rw [bv_uge_eq, bv_ofNat_toNat_of_lt hq0_lt, bv_ofNat_toNat_of_lt hlt_R]
  by_cases hq0 : w.1.toNat / htLimLo l < htR l
  · have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [hs9, SymState.toState_pc, wevSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs8_5, hs8_14, hX8, hR8, hcmpA,
        show ¬ (htR l ≤ w.1.toNat / htLimLo l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hs9_7 : s9.getReg .x7 = BitVec.ofNat 64 (htR l) := by
      simp only [hs9, SymState.toState_getReg, wevSymA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hs8_5, hX8, hR8]
    have hs9_5 : s9.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
      rw [hregA .x5 (by decide), hs8_5]
    -- Check `q1 < Q1` (`[35..36]`)
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) wevBlkB := by
      simpa [wevBlkB] using CodeAt.sub hcode 35 2 (by decide)
    have hoblB : wevSymB.res.obligs s9 := by
      simp only [Result.obligs, wevSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9_5]
      fin_cases l <;> decide
    have hstB := symRun_reloc wevSymB wevIndepB hsubB s9 hs9_pc hoblB
    set s10 := wevSymB.res.st.toState s9 (wevSymB.res.pc.eval s9 + ((base + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs10
    have hregB : RegsPreserved [.x13] s9 s10 := SymState.regsPreserved (by decide) s9 _
    have hmemB : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil wevMemNilB s9 _
    have hQ9 : s9.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 9)) = BitVec.ofNat 64 (htQ1 l) := by
      rw [hmemA, hfar 9 (by decide) hmem08]; exact hQ1_mem
    have hs9_28 : s9.getReg .x28 = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
      rw [hregA .x28 (by decide), hs8_28']
    have hcmpB : (!(BitVec.ofNat 64 (w.2.toNat / htLimHiC l)).ult (BitVec.ofNat 64 (htQ1 l))) =
        decide (htQ1 l ≤ w.2.toNat / htLimHiC l) := by
      rw [bv_uge_eq, bv_ofNat_toNat_of_lt hq1_lt, bv_ofNat_toNat_of_lt hlt_Q1]
    by_cases hq1 : w.2.toNat / htLimHiC l < htQ1 l
    · -- `[37..39]`: `a4 = payloadC`, `beqz a1, wed_ok`
      have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 37) := by
        simp only [hs10, SymState.toState_pc, wevSymB.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs9_5, hs9_28, hX9, hQ9, hcmpB,
          show ¬ (htQ1 l ≤ w.2.toNat / htLimHiC l) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hpay_lt : payloadC l w.1 w.2 < 2 ^ 64 := by
        have h1 : htR l * htQ1 l = 2 ^ htP l := htR_mul_Q1 l
        have h2 : htP l ≤ 14 := htP_le_14 l
        have h3 : htR l * (w.2.toNat / htLimHiC l) ≤ htR l * htQ1 l := Nat.mul_le_mul_left _ (le_of_lt hq1)
        have h4 : 2 ^ htP l ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) h2
        unfold payloadC; omega
      have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) wevBlkC := by
        simpa [wevBlkC] using CodeAt.sub hcode 37 3 (by decide)
      have hstC := symRun_reloc wevSymC wevIndepC hsubC s10 hs10_pc
        (by simp [Result.obligs, wevSymC.res, Oblig.all])
      set s11 := wevSymC.res.st.toState s10 (wevSymC.res.pc.eval s10 + ((base + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hs11
      have hregC : RegsPreserved [.x7, .x14] s10 s11 := SymState.regsPreserved (by decide) s10 _
      have hmemC : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil wevMemNilC s10 _
      have hs10_7 : s10.getReg .x7 = BitVec.ofNat 64 (htR l) := by rw [hregB .x7 (by decide), hs9_7]
      have hs10_28 : s10.getReg .x28 = BitVec.ofNat 64 (w.2.toNat / htLimHiC l) := by
        rw [hregB .x28 (by decide), hs9_28]
      have hs10_14 : s10.getReg .x14 = BitVec.ofNat 64 (w.1.toNat / htLimLo l) := by
        rw [hregB .x14 (by decide), hregA .x14 (by decide), hs8_14]
      have hs10_11 : s10.getReg .x11 = if checkTarget then 1#64 else 0#64 := by
        rw [hregB .x11 (by decide), hregA .x11 (by decide), hs8_11, ha1]
      have hs11_14 : s11.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
        simp only [hs11, SymState.toState_getReg, wevSymC.res, RegFile.get, E.eval, BinOp.eval,
          hs10_7, hs10_28, hs10_14]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        unfold payloadC at hpay_lt ⊢
        have hm_lt : htR l * (w.2.toNat / htLimHiC l) < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_left _ _) hpay_lt
        rw [Nat.mod_eq_of_lt hlt_R, Nat.mod_eq_of_lt hq1_lt, Nat.mod_eq_of_lt hq0_lt, Nat.mod_eq_of_lt hm_lt,
          Nat.mod_eq_of_lt hpay_lt]
      -- `[40]` if `checkTarget = true`, else straight to `[41]`
      have htargetOk : (checkTarget = true → payloadC l w.1 w.2 = target) →
          ∃ stT cycT s12, stT ≤ 1 ∧ cycT ≤ 1 ∧ Steps image s11 stT cycT s12 ∧
            s12.pc = base + BitVec.ofNat 64 (4 * 41) ∧
            RegsPreserved [] s11 s12 ∧ (∀ a, s12.getMem a = s11.getMem a) := fun htok => by
        cases hct : checkTarget with
        | false =>
          have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 41) := by
            simp only [hs11, SymState.toState_pc, wevSymC.res, E.eval, CmpOp.eval, hs10_11, hct]
            exact bv_reloc_off base _ _ _ rfl
          exact ⟨0, 0, s11, by omega, by omega, Steps.refl s11, hs11_pc, RegsPreserved.refl _ _, fun _ => rfl⟩
        | true =>
          have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [hs11, SymState.toState_pc, wevSymC.res, E.eval, CmpOp.eval, hs10_11, hct]
            exact bv_reloc_off base _ _ _ rfl
          have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) wevBlkD := by
            simpa [wevBlkD] using CodeAt.sub hcode 40 1 (by decide)
          have hstD := symRun_reloc wevSymD wevIndepD hsubD s11 hs11_pc
            (by simp [Result.obligs, wevSymD.res, Oblig.all])
          set s12 := wevSymD.res.st.toState s11 (wevSymD.res.pc.eval s11 + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hs12
          have hs11_12 : s11.getReg .x12 = BitVec.ofNat 64 target := by
            rw [hregC .x12 (by decide), hregB .x12 (by decide), hregA .x12 (by decide), hreg08 .x12 (by decide), ha2]
          refine ⟨1, 1, s12, le_rfl, le_rfl, Steps.of_eq hstD rfl rfl, ?_,
            SymState.regsPreserved (by decide) s11 _, SymState.memEq_of_nil wevMemNilD s11 _⟩
          simp only [hs12, SymState.toState_pc, wevSymD.res, E.eval, CmpOp.eval, hs11_14, hs11_12, htok hct,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
      by_cases htok : checkTarget = true → payloadC l w.1 w.2 = target
      · obtain ⟨stT, cycT, s12, hstT_le, hcycT_le, hstT, hs12_pc, hreg1112, hmem1112⟩ := htargetOk htok
        have hreg812 : RegsPreserved [.x7, .x13, .x14] s8 s12 := fun r hr => by
          rw [hreg1112 r (by simp), hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregB r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem812 : ∀ a, s12.getMem a = s8.getMem a := fun a => by
          rw [hmem1112 a, hmemC a, hmemB a, hmemA a]
        have hs12_5 : s12.getReg .x5 = (BitVec.ofNat 64 l.val <<< 7) + 16777216#64 := by
          rw [hreg812 .x5 (by decide), hs8_5]
        have hs12_31 : s12.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by
          rw [hreg812 .x31 (by decide), hs8_31']
        have hs12_15 : s12.getReg .x15 = BitVec.ofNat 64 (htW l) := by rw [hreg812 .x15 (by decide), hs8_15]
        have hs12_30 : s12.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
          rw [hreg812 .x30 (by decide), hs8_30']
        have hs12_14 : s12.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
          rw [hreg1112 .x14 (by simp), hs11_14]
        have hst012 := (((hst08.trans hstA).trans hstB).trans hstC).trans hstT
        have hreg012 : RegsPreserved wotsEvalClob s s12 := fun r hr => by
          rw [hreg812 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr]
        -- Check `S < pref` (`[41..42]`)
        have hsubCS : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) wevBlkChkS := by
          simpa [wevBlkChkS] using CodeAt.sub hcode 41 2 (by decide)
        have hoblCS : wevSymChkS.res.obligs s12 := by
          simp only [Result.obligs, wevSymChkS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs12_5]
          fin_cases l <;> decide
        have hstCS := symRun_reloc wevSymChkS wevIndepChkS hsubCS s12 hs12_pc hoblCS
        set s13 := wevSymChkS.res.st.toState s12 (wevSymChkS.res.pc.eval s12 + ((base + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hs13
        have hregCS : RegsPreserved [.x6] s12 s13 := SymState.regsPreserved (by decide) s12 _
        have hmemCS : ∀ a, s13.getMem a = s12.getMem a := SymState.memEq_of_nil wevMemNilChkS s12 _
        have hS12 : s12.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 10)) = BitVec.ofNat 64 (htTargetSum l) := by
          rw [hmem812, hfar 10 (by decide) hmem08]; exact hS_mem
        have hcmpS : (BitVec.ofNat 64 (htTargetSum l)).ult (BitVec.ofNat 64 (carryPrefix l w.1 w.2)) =
            decide (htTargetSum l < carryPrefix l w.1 w.2) := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt hlt_S, bv_ofNat_toNat_of_lt hpref_lt]
        by_cases hprefOk : carryPrefix l w.1 w.2 ≤ htTargetSum l
        · -- Check `d_last = S - pref < w` (`[43..44]`)
          have hs13_pc : s13.pc = base + BitVec.ofNat 64 (4 * 43) := by
            simp only [hs13, SymState.toState_pc, wevSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs12_5, hs12_31, hX10, hS12, hcmpS,
              show ¬ (htTargetSum l < carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hs13_6 : s13.getReg .x6 = BitVec.ofNat 64 (htTargetSum l) := by
            simp only [hs13, SymState.toState_getReg, wevSymChkS.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
              hs12_5, hX10, hS12]
          have hs13_31 : s13.getReg .x31 = BitVec.ofNat 64 (carryPrefix l w.1 w.2) := by
            rw [hregCS .x31 (by decide), hs12_31]
          have hs13_15 : s13.getReg .x15 = BitVec.ofNat 64 (htW l) := by rw [hregCS .x15 (by decide), hs12_15]
          have hsubCW : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) wevBlkChkW := by
            simpa [wevBlkChkW] using CodeAt.sub hcode 43 2 (by decide)
          have hstCW := symRun_reloc wevSymChkW wevIndepChkW hsubCW s13 hs13_pc
            (by simp [Result.obligs, wevSymChkW.res, Oblig.all])
          set s14 := wevSymChkW.res.st.toState s13 (wevSymChkW.res.pc.eval s13 + ((base + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hs14
          have hregCW : RegsPreserved [.x7] s13 s14 := SymState.regsPreserved (by decide) s13 _
          have hmemCW : ∀ a, s14.getMem a = s13.getMem a := SymState.memEq_of_nil wevMemNilChkW s13 _
          have hdlast_eq : BitVec.ofNat 64 (htTargetSum l) - BitVec.ofNat 64 (carryPrefix l w.1 w.2) =
              BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := bv_ofNat_sub hprefOk hlt_S
          have hcmpW : (!(BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2)).ult (BitVec.ofNat 64 (htW l))) =
              decide (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) := by
            rw [bv_uge_eq, bv_ofNat_toNat_of_lt hlt_W, bv_ofNat_toNat_of_lt (by omega)]
          by_cases hdlastOk : htTargetSum l - carryPrefix l w.1 w.2 < htW l
          · -- ACCEPT: `[45..47]` + `ret [48]`
            have haccTrue : acc = true := by
              have hval : wotsValidC l w.1 w.2 = true := by
                simp [wotsValidC, hq0, hq1, hprefOk, hdlastOk]
              cases checkTarget with
              | false => exact hval
              | true => simp [acc, wotsAcceptC, hval, htok rfl]
            have hs14_pc : s14.pc = base + BitVec.ofNat 64 (4 * 45) := by
              simp only [hs14, SymState.toState_pc, wevSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                hs13_6, hs13_31, hs13_15, hdlast_eq, hcmpW,
                show ¬ (htW l ≤ htTargetSum l - carryPrefix l w.1 w.2) by omega, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hs14_7 : s14.getReg .x7 = BitVec.ofNat 64 (htTargetSum l - carryPrefix l w.1 w.2) := by
              simp only [hs14, SymState.toState_getReg, wevSymChkW.res, RegFile.get, E.eval, BinOp.eval,
                hs13_6, hs13_31, hdlast_eq]
            have hs14_30 : s14.getReg .x30 = ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * (htL l - 1)) := by
              rw [hregCW .x30 (by decide), hregCS .x30 (by decide), hs12_30]
            have hs14_14 : s14.getReg .x14 = BitVec.ofNat 64 (payloadC l w.1 w.2) := by
              rw [hregCW .x14 (by decide), hregCS .x14 (by decide), hs12_14]
            have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) wevBlkOk := by
              simpa [wevBlkOk] using CodeAt.sub hcode 45 3 (by decide)
            have hoblOk : wevSymOk.res.obligs s14 := by
              simp only [Result.obligs, wevSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                hs14_30, BitVec.add_zero, and_true, true_and]
              apply accessValid_of_nat <;> (simp only [ADDR_WOTS_DIG, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            have hstOk := symRun_reloc wevSymOk wevIndepOk hsubOk s14 hs14_pc hoblOk
            set s15 := wevSymOk.res.st.toState s14 (wevSymOk.res.pc.eval s14 + ((base + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hs15
            have hs15_pc : s15.pc = base + BitVec.ofNat 64 (4 * 48) := by
              simp only [hs15, SymState.toState_pc, wevSymOk.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
            have hregOk : RegsPreserved [.x10, .x11] s14 s15 := SymState.regsPreserved (by decide) s14 _
            have hmemOk_out : MemEqOutside [(ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l)] s14 s15 := by
              rw [hs15]; apply SymState.memEqOutside s14 _
              intro kv hkv a ha
              have h0 := ha (ADDR_WOTS_DIG.toNat + 8 * (htL l - 1), ADDR_WOTS_DIG.toNat + 8 * htL l) (by simp)
              simp only [wevSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl
              intro heq; simp only [Addr.eval, E.eval, hs14_30, BitVec.add_zero] at heq
              have := congrArg BitVec.toNat heq; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega
            have hret := Steps.of_ret hcode 48 rfl s15 hs15_pc
            refine ⟨_, _, s15.setPC (s15.getReg .x1 &&& ~~~1#64),
              by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res, wevSymChkW.res, wevSymOk.res]; omega,
              by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res, wevSymChkW.res, wevSymOk.res]; omega,
              (((hst012.trans hstCS).trans hstCW).trans hstOk).trans hret, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · change s15.getReg .x1 &&& ~~~1#64 = _
              rw [hregOk .x1 (by decide), hregCW .x1 (by decide), hregCS .x1 (by decide), hreg012 .x1 (by decide)]
            · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs15, wevSymOk.res, RegFile.get, E.eval]
            · rw [haccTrue, if_pos rfl, MachineState.getReg_setPC]; simp [hs15, wevSymOk.res, RegFile.get, E.eval, hs14_14]
            · intro _ c
              rw [MachineState.getMem_setPC]
              by_cases hclast : c.val < htL l - 1
              · rw [hmemOk_out _ (fun rng hrng => by simp at hrng; subst hrng; left; simp [ADDR_WOTS_DIG, BitVec.toNat_add]; omega),
                  hmemCW, hmemCS, hmem812]
                simp only [extractDigitC, hclast, ↓reduceIte]
                exact hdig8 c.val hclast
              · have hcEq : c.val = htL l - 1 := by have := c.isLt; omega
                simp only [extractDigitC, hclast, ↓reduceIte, hcEq, lt_irrefl]
                simp only [hs15, SymState.toState_getMem, wevSymOk.res, memEval, Addr.eval, E.eval,
                  hs14_30, BitVec.add_zero, ↓reduceIte, hs14_7]
            · intro r hr
              rw [MachineState.getReg_setPC,
                hregOk r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hreg012 r hr]
            · intro a ha
              have h0 := ha (0x1500, 0x1600) (by simp)
              rw [MachineState.getMem_setPC,
                hmemOk_out a (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_WOTS_DIG, BitVec.toNat_ofNat]; omega),
                hmemCW a, hmemCS a, hmem812 a, hmem08 a ha]
          · -- Fail: `d_last ≥ w`
            have haccF : acc = false := by
              have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hdlastOk]
              cases checkTarget <;> simp [acc, wotsAcceptC, hval]
            have hs14_pc : s14.pc = base + BitVec.ofNat 64 (4 * 49) := by
              simp only [hs14, SymState.toState_pc, wevSymChkW.res, E.eval, BinOp.eval, CmpOp.eval,
                hs13_6, hs13_31, hs13_15, hdlast_eq, hcmpW,
                show htW l ≤ htTargetSum l - carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s14 hs14_pc
            refine ⟨_, _, t,
              by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res, wevSymChkW.res]; omega,
              by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res, wevSymChkW.res]; omega,
              ((hst012.trans hstCS).trans hstCW).trans hstF,
              by rw [htpc, hregCW .x1 (by decide), hregCS .x1 (by decide), hreg012 .x1 (by decide)],
              by rw [haccF, if_neg Bool.false_ne_true, ht10],
              by rw [haccF, if_neg Bool.false_ne_true, ht11],
              fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
              fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCW r (fun hm => hr (reg_mem_of_subset rfl hm)),
                hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg012 r hr],
              fun a ha => by rw [hmemF a, hmemCW a, hmemCS a, hmem812 a, hmem08 a ha]⟩
        · -- Fail: `pref > S`
          have haccF : acc = false := by
            have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hprefOk]
            cases checkTarget <;> simp [acc, wotsAcceptC, hval]
          have hs13_pc : s13.pc = base + BitVec.ofNat 64 (4 * 49) := by
            simp only [hs13, SymState.toState_pc, wevSymChkS.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              hs12_5, hs12_31, hX10, hS12, hcmpS,
              show htTargetSum l < carryPrefix l w.1 w.2 by omega, decide_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s13 hs13_pc
          refine ⟨_, _, t,
            by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res]; omega,
            by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymChkS.res]; omega,
            (hst012.trans hstCS).trans hstF,
            by rw [htpc, hregCS .x1 (by decide), hreg012 .x1 (by decide)],
            by rw [haccF, if_neg Bool.false_ne_true, ht10],
            by rw [haccF, if_neg Bool.false_ne_true, ht11],
            fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
            fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregCS r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg012 r hr],
            fun a ha => by rw [hmemF a, hmemCS a, hmem812 a, hmem08 a ha]⟩
      · -- Fail: `checkTarget = true ∧ payload ≠ target` (`[40]`)
        have hctT : checkTarget = true := by cases checkTarget <;> simp_all
        have hnePay : payloadC l w.1 w.2 ≠ target := fun h => htok (fun _ => h)
        have haccF : acc = false := by simp [acc, hctT, wotsAcceptC, hnePay]
        have hs11_pc : s11.pc = base + BitVec.ofNat 64 (4 * 40) := by
          simp only [hs11, SymState.toState_pc, wevSymC.res, E.eval, CmpOp.eval, hs10_11, hctT]
          exact bv_reloc_off base _ _ _ rfl
        have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) wevBlkD := by
          simpa [wevBlkD] using CodeAt.sub hcode 40 1 (by decide)
        have hstD := symRun_reloc wevSymD wevIndepD hsubD s11 hs11_pc
          (by simp [Result.obligs, wevSymD.res, Oblig.all])
        set s12 := wevSymD.res.st.toState s11 (wevSymD.res.pc.eval s11 + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hs12
        have hs11_12 : s11.getReg .x12 = BitVec.ofNat 64 target := by
          rw [hregC .x12 (by decide), hregB .x12 (by decide), hregA .x12 (by decide), hreg08 .x12 (by decide), ha2]
        have hneBv : (BitVec.ofNat 64 (payloadC l w.1 w.2) != BitVec.ofNat 64 target) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; apply hnePay
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt hpay_lt, bv_ofNat_toNat_of_lt htgt] at this
        have hs12_pc : s12.pc = base + BitVec.ofNat 64 (4 * 49) := by
          simp only [hs12, SymState.toState_pc, wevSymD.res, E.eval, CmpOp.eval, hs11_14, hs11_12, hneBv, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hregD : RegsPreserved [] s11 s12 := SymState.regsPreserved (by decide) s11 _
        have hmemD : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil wevMemNilD s11 _
        obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s12 hs12_pc
        refine ⟨_, _, t,
          by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymD.res]; omega,
          by simp [wevSymP.res, wevSymA.res, wevSymB.res, wevSymC.res, wevSymD.res]; omega,
          ((((hst08.trans hstA).trans hstB).trans hstC).trans hstD).trans hstF,
          by rw [htpc, hregD .x1 (by decide), hregC .x1 (by decide), hregB .x1 (by decide), hregA .x1 (by decide),
            hreg08 .x1 (by decide)],
          by rw [haccF, if_neg Bool.false_ne_true, ht10],
          by rw [haccF, if_neg Bool.false_ne_true, ht11],
          fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
          fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)), hregD r (by simp),
            hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregB r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregA r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
          fun a ha => by rw [hmemF a, hmemD a, hmemC a, hmemB a, hmemA a, hmem08 a ha]⟩
    · -- Fail: `q1 ≥ Q1`
      have haccF : acc = false := by
        have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hq1]
        cases checkTarget <;> simp [acc, wotsAcceptC, hval]
      have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 49) := by
        simp only [hs10, SymState.toState_pc, wevSymB.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs9_5, hs9_28, hX9, hQ9, hcmpB,
          show htQ1 l ≤ w.2.toNat / htLimHiC l by omega, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s10 hs10_pc
      refine ⟨_, _, t, by simp [wevSymP.res, wevSymA.res, wevSymB.res]; omega,
        by simp [wevSymP.res, wevSymA.res, wevSymB.res]; omega,
        ((hst08.trans hstA).trans hstB).trans hstF,
        by rw [htpc, hregB .x1 (by decide), hregA .x1 (by decide), hreg08 .x1 (by decide)],
        by rw [haccF, if_neg Bool.false_ne_true, ht10],
        by rw [haccF, if_neg Bool.false_ne_true, ht11],
        fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
        fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregB r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregA r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
        fun a ha => by rw [hmemF a, hmemB a, hmemA a, hmem08 a ha]⟩
  · -- Fail: `q0 ≥ R`
    have haccF : acc = false := by
      have hval : wotsValidC l w.1 w.2 = false := by simp [wotsValidC, hq0]
      cases checkTarget <;> simp [acc, wotsAcceptC, hval]
    have hs9_pc : s9.pc = base + BitVec.ofNat 64 (4 * 49) := by
      simp only [hs9, SymState.toState_pc, wevSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs8_5, hs8_14, hX8, hR8, hcmpA,
        show htR l ≤ w.1.toNat / htLimLo l by omega, decide_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    obtain ⟨t, hstF, htpc, ht10, ht11, hregF, hmemF⟩ := hfailFrom s9 hs9_pc
    refine ⟨_, _, t, by simp [wevSymP.res, wevSymA.res]; omega, by simp [wevSymP.res, wevSymA.res]; omega,
      (hst08.trans hstA).trans hstF,
      by rw [htpc, hregA .x1 (by decide), hreg08 .x1 (by decide)],
      by rw [haccF, if_neg Bool.false_ne_true, ht10],
      by rw [haccF, if_neg Bool.false_ne_true, ht11],
      fun h => absurd (haccF.symm.trans h) Bool.false_ne_true,
      fun r hr => by rw [hregF r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregA r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg08 r hr],
      fun a ha => by rw [hmemF a, hmemA a, hmem08 a ha]⟩

end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
