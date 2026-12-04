import ShrincsGolfCandidate.RiscvSignLoops
import ShrincsGolfCandidate.RiscvVerifyProof

/-!
# RV64I Sign Refinement Proof (`RiscvSignProof`)

Proves end-to-end refinement of `signImage` against `Spec.signSpec`:
1. Packed counter tail invariants (`tailLoOf`, `tailHiOf`) & `sigWords_of_parts`
2. `sign_phase1_runs` (`signPhase1[0..51]`: top leaves, `pk`, `r`, `mHash`)
3. `sign_phase2_runs` (`signPhase2[0..46]`: PoW grind + digest unpack)
4. `sign_phase4_tail` (`signPhase4[18..35]`: `qForsCompress` + `CUR`)
5. `sign_ht_layers_loop` (`signPhase5[0..56]`: layers `0..3`, matching `Spec.signLayersLoop`)
6. `sign_phase6_runs` (`signPhase6[0..34]`: layer `4` grind, WOTS sig, copy top leaves, auth path, halt 0)
7. `sign_runs` & `sign_refines` (exact `Option.map encodeSig <$> signSpec sk msg`, exact compressions, `< CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.RiscvSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
open ShrincsGolfCandidate.SpecCounts
open ShrincsGolfCandidate.RiscvAsm ShrincsGolfCandidate.RiscvHoare
open ShrincsGolfCandidate.RiscvStep ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2
open ShrincsGolfCandidate.RiscvPrograms ShrincsGolfCandidate.RiscvKeygenProof
open ShrincsGolfCandidate.RiscvVerifyLoops ShrincsGolfCandidate.RiscvVerifyProof
open ShrincsGolfCandidate.RiscvSignLoops

/-! ### 1. Packed Tail & Signature Buffer Bridges -/

private theorem pos_shift_layerTree_leaf (pos l : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (hl : l < HT_LAYERS) :
    let cur := pos >>> (9 * l)
    let hp := layerHp l
    cur < 2 ^ 64 ∧
    cur >>> hp = layerTree pos l ∧
    cur % 2 ^ hp = layerLeaf pos l ∧
    (l < 4 → cur >>> hp = pos >>> (9 * (l + 1))) := by
  dsimp [HT_HEIGHT, HT_LAYERS] at hpos hl
  have hcur_lt : pos >>> (9 * l) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine ⟨hcur_lt, ?_, ?_, ?_⟩
  · unfold layerTree
    split_ifs with hl4
    · have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
      rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 9 * l + 9 = 9 * (l + 1) by omega]
    · have hl4_eq : l = 4 := by omega
      subst hl4_eq
      have hhp : layerHp 4 = 7 := rfl
      rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
      exact Nat.div_eq_of_lt (by omega)
  · unfold layerLeaf
    split_ifs with hl4
    · have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
      rw [hhp]; rfl
    · have hl4_eq : l = 4 := by omega
      subst hl4_eq
      have hhp : layerHp 4 = 7 := rfl
      rw [hhp]; rfl
  · intro hl4
    have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
    rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 9 * l + 9 = 9 * (l + 1) by omega]

private theorem bv64_andi_pow2_sub1 (n k : Nat) (hn : n < 2 ^ 64) (hk : 2 ^ k - 1 < 2048) (hk64 : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega)]
  have hmod_lt : n % 2 ^ k < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) hk64)
  rw [Nat.mod_eq_of_lt hmod_lt, Nat.and_two_pow_sub_one_eq_mod]

def tailLoOf (gCtr : BitVec 32) (wctrs : Fin HT_LAYERS → BitVec 16) (l : Nat) : Word :=
  BitVec.ofNat 64 gCtr.toNat |||
  (if 0 < l then BitVec.ofNat 64 (wctrs ⟨0, by decide⟩).toNat <<< 32 else 0#64) |||
  (if 1 < l then BitVec.ofNat 64 (wctrs ⟨1, by decide⟩).toNat <<< 48 else 0#64)

def tailHiOf (wctrs : Fin HT_LAYERS → BitVec 16) (l : Nat) : Word :=
  (if 2 < l then BitVec.ofNat 64 (wctrs ⟨2, by decide⟩).toNat else 0#64) |||
  (if 3 < l then BitVec.ofNat 64 (wctrs ⟨3, by decide⟩).toNat <<< 16 else 0#64)

theorem tailLoOf_zero (gCtr : BitVec 32) (wctrs : Fin HT_LAYERS → BitVec 16) :
    tailLoOf gCtr wctrs 0 = BitVec.ofNat 64 gCtr.toNat := by
  simp [tailLoOf]

theorem tailHiOf_zero (wctrs : Fin HT_LAYERS → BitVec 16) :
    tailHiOf wctrs 0 = 0#64 := by
  simp [tailHiOf]

private theorem testBit_ofNat_lt_two_pow {n k i : Nat} (hn : n < 2 ^ k) (hi : k ≤ i) :
    n.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi))

theorem tailLoOf_update (gCtr : BitVec 32) (wctrs : Fin HT_LAYERS → BitVec 16)
    (l : Nat) (hl : l < 2) (w : BitVec 16) :
    (tailLoOf gCtr wctrs l ||| (BitVec.ofNat 64 w.toNat <<< (l * 16 + 32))) =
      tailLoOf gCtr (Function.update wctrs ⟨l, by dsimp [HT_LAYERS]; omega⟩ w) (l + 1) := by
  have hlt2 : l = 0 ∨ l = 1 := by omega
  rcases hlt2 with rfl | rfl
  · simp [tailLoOf]
  · simp only [tailLoOf, show (0 : Nat) < 1 by decide, show ¬ ((1 : Nat) < 1) by decide,
      show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceIte, BitVec.or_zero]
    rw [Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin HT_LAYERS) ≠ ⟨1, by decide⟩),
        Function.update_self]

theorem tailHiOf_update (wctrs : Fin HT_LAYERS → BitVec 16)
    (l : Nat) (hl1 : 2 ≤ l) (hl2 : l < 4) (w : BitVec 16) :
    (tailHiOf wctrs l ||| (BitVec.ofNat 64 w.toNat <<< ((l - 2) * 16))) =
      tailHiOf (Function.update wctrs ⟨l, by dsimp [HT_LAYERS]; omega⟩ w) (l + 1) := by
  have h23 : l = 2 ∨ l = 3 := by omega
  rcases h23 with rfl | rfl
  · simp [tailHiOf]
  · simp only [tailHiOf, show (2 : Nat) < 3 by decide, show ¬ ((3 : Nat) < 3) by decide,
      show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte, BitVec.or_zero]
    rw [Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin HT_LAYERS) ≠ ⟨3, by decide⟩),
        Function.update_self]

theorem tailLoOf_pres (gCtr : BitVec 32) (wctrs : Fin HT_LAYERS → BitVec 16)
    (l : Nat) (hl1 : 2 ≤ l) (hl2 : l < 4) (w : BitVec 16) :
    tailLoOf gCtr wctrs l =
      tailLoOf gCtr (Function.update wctrs ⟨l, by dsimp [HT_LAYERS]; omega⟩ w) (l + 1) := by
  have hne0 : (⟨0, by decide⟩ : Fin HT_LAYERS) ≠ ⟨l, by dsimp [HT_LAYERS]; omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hne1 : (⟨1, by decide⟩ : Fin HT_LAYERS) ≠ ⟨l, by dsimp [HT_LAYERS]; omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp only [tailLoOf, show 0 < l by omega, show 1 < l by omega, show 0 < l + 1 by omega,
    show 1 < l + 1 by omega, ↓reduceIte, Function.update_of_ne hne0, Function.update_of_ne hne1]

theorem tailHiOf_pres (wctrs : Fin HT_LAYERS → BitVec 16)
    (l : Nat) (hl : l < 2) (w : BitVec 16) :
    tailHiOf wctrs l =
      tailHiOf (Function.update wctrs ⟨l, by dsimp [HT_LAYERS]; omega⟩ w) (l + 1) := by
  simp only [tailHiOf, show ¬ (2 < l) by omega, show ¬ (3 < l) by omega,
    show ¬ (2 < l + 1) by omega, show ¬ (3 < l + 1) by omega, ↓reduceIte]

private theorem ht_layer_hi_eq (l : Nat) :
    2112 + 480 * l + 336 + 16 * 9 ≤ 2112 + 480 * (l + 1) := by omega

private theorem outside_sub {lo1 hi1 lo2 hi2 x : Nat} (h : Outside lo1 hi1 x)
    (hlo : lo1 ≤ lo2) (hhi : hi2 ≤ hi1) : Outside lo2 hi2 x :=
  h.elim (fun h1 => Or.inl (Nat.lt_of_lt_of_le h1 hlo))
         (fun h2 => Or.inr (Nat.le_trans hhi h2))

private theorem runsP_bind_pure_unit {img : Riscv.Image} {s : MachineState} {α : Type}
    {oa : OracleComp HashSpec α} {P : α → MachineState → Prop} {Q : MachineState → Prop}
    {steps1 cycs1 steps2 cycs2 : Nat}
    (h1 : RunsP img s (pure ()) (fun _ s' => Q s') steps1 cycs1)
    (h2 : ∀ s', Q s' → RunsP img s' oa P steps2 cycs2) :
    RunsP img s oa P (steps1 + steps2) (cycs1 + cycs2) := by
  rw [← pure_bind () (fun _ => oa)]
  exact RunsP.bind h1 (fun _ s' hq => h2 s' hq)

theorem tailLo_extracts (gCtr : BitVec 32) (wctrs : Fin HT_LAYERS → BitVec 16) :
    (tailLoOf gCtr wctrs 4).extractLsb' 0 32 = gCtr ∧
    (tailLoOf gCtr wctrs 4).extractLsb' 32 16 = wctrs ⟨0, by decide⟩ ∧
    (tailLoOf gCtr wctrs 4).extractLsb' 48 16 = wctrs ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [tailLoOf, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, Nat.zero_add, show i < 64 by omega,
      show i < 48 by omega, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
    rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : gCtr.toNat.testBit (32 + i) = false := testBit_ofNat_lt_two_pow gCtr.isLt (by omega)
    simp only [tailLoOf, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, show i < 64 by omega, show 32 + i < 64 by omega,
      show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega, show 32 + i < 48 by omega,
      h1, decide_false, Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
    rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : gCtr.toNat.testBit (48 + i) = false := testBit_ofNat_lt_two_pow gCtr.isLt (by omega)
    have h2 : (wctrs ⟨0, by decide⟩).toNat.testBit (48 + i - 32) = false :=
      testBit_ofNat_lt_two_pow (wctrs ⟨0, by decide⟩).isLt (by omega)
    simp only [tailLoOf, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, show i < 64 by omega, show 48 + i < 64 by omega,
      show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 48) by omega, show 48 + i - 32 < 64 by omega,
      show 48 + i - 48 = i by omega, h1, h2, decide_false, Bool.not_false, Bool.and_false, Bool.false_or]
    rfl

theorem tailHi_extracts (wctrs : Fin HT_LAYERS → BitVec 16) (w4 : BitVec 16) :
    let hi := tailHiOf wctrs 4 ||| (BitVec.ofNat 64 w4.toNat <<< 32)
    hi.extractLsb' 0 16 = wctrs ⟨2, by decide⟩ ∧
    hi.extractLsb' 16 16 = wctrs ⟨3, by decide⟩ ∧
    hi.extractLsb' 32 16 = w4 := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [tailHiOf, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, Nat.zero_add, show i < 64 by omega,
      show i < 32 by omega, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
    rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (wctrs ⟨2, by decide⟩).toNat.testBit (16 + i) = false :=
      testBit_ofNat_lt_two_pow (wctrs ⟨2, by decide⟩).isLt (by omega)
    simp only [tailHiOf, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, show i < 64 by omega, show 16 + i < 64 by omega,
      show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega, show 16 + i < 32 by omega,
      h1, decide_false, Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false]
    rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (wctrs ⟨2, by decide⟩).toNat.testBit (32 + i) = false :=
      testBit_ofNat_lt_two_pow (wctrs ⟨2, by decide⟩).isLt (by omega)
    have h2 : (wctrs ⟨3, by decide⟩).toNat.testBit (32 + i - 16) = false :=
      testBit_ofNat_lt_two_pow (wctrs ⟨3, by decide⟩).isLt (by omega)
    simp only [tailHiOf, show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, show i < 64 by omega, show 32 + i < 64 by omega,
      show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 32) by omega, show 32 + i - 16 < 64 by omega,
      show 32 + i - 32 = i by omega, h1, h2, decide_false, Bool.not_false, Bool.and_false, Bool.false_or]
    rfl

theorem sigWords_of_parts (s : MachineState) (sig : Sig)
    (hr : s.getMem 80#64 = nodeLo sig.r ∧ s.getMem 88#64 = nodeHi sig.r)
    (hfs : ∀ t : Fin FORS_TREES,
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val)) = nodeLo (sig.forsSk t) ∧
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 8)) = nodeHi (sig.forsSk t))
    (hfa : ∀ (t : Fin FORS_TREES) (h : Fin FORS_HEIGHT),
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * h.val)) = nodeLo (sig.forsAuth t h) ∧
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * h.val + 8)) = nodeHi (sig.forsAuth t h))
    (hws : ∀ (l : Fin HT_LAYERS) (j : Fin WOTS_LEN),
      s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 16 * j.val)) = nodeLo (sig.wotsSig l j) ∧
      s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 16 * j.val + 8)) = nodeHi (sig.wotsSig l j))
    (hha : ∀ (l : Fin HT_LAYERS) (h : Fin (layerHp l.val)),
      s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 336 + 16 * h.val)) = nodeLo (sig.htAuth l h) ∧
      s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 336 + 16 * h.val + 8)) = nodeHi (sig.htAuth l h)) :
    ∀ w : Fin 550, s.getMem (BitVec.ofNat 64 (80 + 8 * w.val)) = sigWords sig w := by
  intro w
  unfold sigWords
  dsimp only
  by_cases h0 : w.val = 0
  · rw [if_pos h0, h0]; exact hr.1
  · rw [if_neg h0]
    by_cases h1 : w.val = 1
    · rw [if_pos h1, h1]; exact hr.2
    · rw [if_neg h1]
      by_cases h254 : w.val < 254
      · rw [dif_pos h254]
        have ht : (w.val - 2) / 28 < FORS_TREES := by dsimp [FORS_TREES]; omega
        have hdm : 28 * ((w.val - 2) / 28) + (w.val - 2) % 28 = w.val - 2 := Nat.div_add_mod (w.val - 2) 28
        by_cases hrem : (w.val - 2) % 28 < 2
        · rw [if_pos hrem]
          by_cases hr0 : (w.val - 2) % 28 = 0
          · rw [if_pos hr0]
            rw [show 80 + 8 * w.val = 96 + 224 * ((w.val - 2) / 28) by omega]; exact (hfs ⟨(w.val - 2) / 28, ht⟩).1
          · rw [if_neg hr0]
            rw [show 80 + 8 * w.val = 96 + 224 * ((w.val - 2) / 28) + 8 by omega]; exact (hfs ⟨(w.val - 2) / 28, ht⟩).2
        · rw [if_neg hrem]
          have hh : ((w.val - 2) % 28 - 2) / 2 < FORS_HEIGHT := by dsimp [FORS_HEIGHT]; omega
          have hdm2 : 2 * (((w.val - 2) % 28 - 2) / 2) + ((w.val - 2) % 28 - 2) % 2 = (w.val - 2) % 28 - 2 :=
            Nat.div_add_mod ((w.val - 2) % 28 - 2) 2
          by_cases hm : ((w.val - 2) % 28 - 2) % 2 = 0
          · rw [if_pos hm]
            rw [show 80 + 8 * w.val = 96 + 224 * ((w.val - 2) / 28) + 16 + 16 * (((w.val - 2) % 28 - 2) / 2) by omega]
            exact (hfa ⟨(w.val - 2) / 28, ht⟩ ⟨((w.val - 2) % 28 - 2) / 2, hh⟩).1
          · rw [if_neg hm]
            rw [show 80 + 8 * w.val = 96 + 224 * ((w.val - 2) / 28) + 16 + 16 * (((w.val - 2) % 28 - 2) / 2) + 8 by omega]
            exact (hfa ⟨(w.val - 2) / 28, ht⟩ ⟨((w.val - 2) % 28 - 2) / 2, hh⟩).2
      · rw [dif_neg h254]
        have hw550 := w.isLt
        have hl : (w.val - 254) / 60 < HT_LAYERS := by dsimp [HT_LAYERS]; omega
        have hdm : 60 * ((w.val - 254) / 60) + (w.val - 254) % 60 = w.val - 254 := Nat.div_add_mod (w.val - 254) 60
        by_cases hrem : (w.val - 254) % 60 < 42
        · rw [dif_pos hrem]
          have hj : (w.val - 254) % 60 / 2 < WOTS_LEN := by dsimp [WOTS_LEN]; omega
          have hdm2 : 2 * ((w.val - 254) % 60 / 2) + (w.val - 254) % 60 % 2 = (w.val - 254) % 60 :=
            Nat.div_add_mod ((w.val - 254) % 60) 2
          by_cases hm : (w.val - 254) % 60 % 2 = 0
          · rw [if_pos hm]
            rw [show 80 + 8 * w.val = 2112 + 480 * ((w.val - 254) / 60) + 16 * ((w.val - 254) % 60 / 2) by omega]
            exact (hws ⟨(w.val - 254) / 60, hl⟩ ⟨(w.val - 254) % 60 / 2, hj⟩).1
          · rw [if_neg hm]
            rw [show 80 + 8 * w.val = 2112 + 480 * ((w.val - 254) / 60) + 16 * ((w.val - 254) % 60 / 2) + 8 by omega]
            exact (hws ⟨(w.val - 254) / 60, hl⟩ ⟨(w.val - 254) % 60 / 2, hj⟩).2
        · rw [dif_neg hrem]
          have hh : ((w.val - 254) % 60 - 42) / 2 < layerHp ((w.val - 254) / 60) := by
            unfold layerHp; split_ifs <;> omega
          have hdm2 : 2 * (((w.val - 254) % 60 - 42) / 2) + ((w.val - 254) % 60 - 42) % 2 = (w.val - 254) % 60 - 42 :=
            Nat.div_add_mod ((w.val - 254) % 60 - 42) 2
          by_cases hm : ((w.val - 254) % 60 - 42) % 2 = 0
          · rw [if_pos hm]
            rw [show 80 + 8 * w.val = 2112 + 480 * ((w.val - 254) / 60) + 336 + 16 * (((w.val - 254) % 60 - 42) / 2) by omega]
            exact (hha ⟨(w.val - 254) / 60, hl⟩ ⟨((w.val - 254) % 60 - 42) / 2, hh⟩).1
          · rw [if_neg hm]
            rw [show 80 + 8 * w.val = 2112 + 480 * ((w.val - 254) / 60) + 336 + 16 * (((w.val - 254) % 60 - 42) / 2) + 8 by omega]
            exact (hha ⟨(w.val - 254) / 60, hl⟩ ⟨((w.val - 254) % 60 - 42) / 2, hh⟩).2

/-! ### 2. `sign_phase1_runs` (`signPhase1[0..51]`, `0x1000` -> `0x10d0`) -/

def SIGN_P1_STEPS : Nat :=
  8 + 2 ^ 7 * SIGN_TOP_LEAF_STEPS + 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 17 + 6 + 11 + 6
def SIGN_P1_CYCS  : Nat :=
  8 + 2 ^ 7 * SIGN_TOP_LEAF_CYCS + 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) +
  17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 11 + (5 + ORACLE_QUERY_RISCV_CYCLES)

set_option maxHeartbeats 1200000 in
theorem sign_phase1_runs (sk : SecretKey) (msg : Message) :
    let s0 := initialState submission .sign (sk, msg)
    RunsP signImage s0
      (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0) >>= fun topLeaves =>
        merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0 >>= fun topTree =>
          hashNode (qPrfMsg sk msg) >>= fun r =>
            queryH (qPrehash topTree.1 msg) >>= fun mHash =>
              pure (topLeaves, r, mHash))
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 (0x10d0 + 4 * 0) ∧
        s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
        s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
        SignInputsMem sk msg s' ∧
        (∀ i : Fin (2 ^ 7),
          s'.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val)) = nodeLo (res.1 i) ∧
          s'.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
        s'.getMem 80#64 = nodeLo res.2.1 ∧
        s'.getMem 88#64 = nodeHi res.2.1 ∧
        s'.getMem 0x2008#64 = 0#64 ∧
        s'.getMem 0x2040#64 = wordOf256 res.2.2 0 ∧
        s'.getMem 0x2048#64 = wordOf256 res.2.2 1 ∧
        s'.getMem 0x2050#64 = wordOf256 res.2.2 2 ∧
        s'.getMem 0x2058#64 = wordOf256 res.2.2 3)
      SIGN_P1_STEPS SIGN_P1_CYCS := by
  obtain ⟨hs0_pc, hs0_sp, hsin0⟩ := initialState_sign sk msg
  set s0 := initialState submission .sign (sk, msg)
  have hbd : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
      0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
      0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
      0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
      0x20B0 + 8 ≤ MEMORY_BYTES ∧ 0x20B8 + 8 ≤ MEMORY_BYTES ∧
      16 + 8 ≤ MEMORY_BYTES ∧ 24 + 8 ≤ MEMORY_BYTES ∧
      32 + 8 ≤ MEMORY_BYTES ∧ 40 + 8 ≤ MEMORY_BYTES ∧
      48 + 8 ≤ MEMORY_BYTES ∧ 56 + 8 ≤ MEMORY_BYTES ∧
      80 + 8 ≤ MEMORY_BYTES ∧ 88 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  set restS := 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + (17 + (6 + (11 + 6)))
  set restC := 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) +
    (17 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + (5 + ORACLE_QUERY_RISCV_CYCLES))))
  rw [show SIGN_P1_STEPS = (((((((((2 ^ 7 * SIGN_TOP_LEAF_STEPS + restS) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
        dsimp [SIGN_P1_STEPS, restS]; omega,
      show SIGN_P1_CYCS = (((((((((2 ^ 7 * SIGN_TOP_LEAF_CYCS + restC) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
        dsimp [SIGN_P1_CYCS, restC]; omega]
  -- [0..7] init
  refine RunsP.step_alu codeAt_sign_p1 (k := 0) rfl (by simpa using hs0_pc) (by decide) trivial (by decide) rfl ?_
  set s1 := execInstrBr s0 (.LUI rGp 2#20)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1) := by simp only [s1, execInstrBr, hs0_pc, pc_setPC, bv64_add_4 0x1000 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rS3 rZero (imm12 4))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1000 1 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
  set s3 := execInstrBr s2 (.ADDI rS4 rZero (imm12 0))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x1000 2 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 3) rfl hs3_pc (by decide) trivial (by decide) rfl ?_
  set s4 := execInstrBr s3 (.ADDI rS5 rZero (imm12 0))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 4) := by simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul 0x1000 3 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
  set s5 := execInstrBr s4 (.ADDI rS6 rZero (imm12 0))
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 5) := by simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x1000 4 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 5) rfl hs5_pc (by decide) trivial (by decide) rfl ?_
  set s6 := execInstrBr s5 (.LUI rS7 4#20)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul 0x1000 5 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
  set s7 := execInstrBr s6 (.LUI rS8 16#20)
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x1000 6 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
  set s8 := execInstrBr s7 (.ADDI rS9 rZero (imm12 128))
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x1000 7 (by decide)]
  have hs8_mem : ∀ a, s8.getMem a = s0.getMem a := fun a => by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Run `sign_top_leaves_loop`!
  have htl := sign_top_leaves_loop sk msg (2 ^ 7) 0 (by decide) (by decide) (fun _ => 0) s8 hs8_pc
    (by simp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rS8 ≠ rGp by decide),
          reg_ne_get (show rS7 ≠ rGp by decide), reg_ne_get (show rS6 ≠ rGp by decide),
          reg_ne_get (show rS5 ≠ rGp by decide), reg_ne_get (show rS4 ≠ rGp by decide),
          reg_ne_get (show rS3 ≠ rGp by decide), reg_eq_get (show rGp ≠ .x0 by decide), lui_val 2 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rS8 ≠ rSp by decide),
          reg_ne_get (show rS7 ≠ rSp by decide), reg_ne_get (show rS6 ≠ rSp by decide),
          reg_ne_get (show rS5 ≠ rSp by decide), reg_ne_get (show rS4 ≠ rSp by decide),
          reg_ne_get (show rS3 ≠ rSp by decide), reg_ne_get (show rGp ≠ rSp by decide), hs0_sp])
    (by simp only [s8, s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS3 by decide), reg_ne_get (show rS8 ≠ rS3 by decide),
          reg_ne_get (show rS7 ≠ rS3 by decide), reg_ne_get (show rS6 ≠ rS3 by decide),
          reg_ne_get (show rS5 ≠ rS3 by decide), reg_ne_get (show rS4 ≠ rS3 by decide),
          reg_eq_get (show rS3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 4 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS4 by decide), reg_ne_get (show rS8 ≠ rS4 by decide),
          reg_ne_get (show rS7 ≠ rS4 by decide), reg_ne_get (show rS6 ≠ rS4 by decide),
          reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS5 by decide), reg_ne_get (show rS8 ≠ rS5 by decide),
          reg_ne_get (show rS7 ≠ rS5 by decide), reg_ne_get (show rS6 ≠ rS5 by decide),
          reg_eq_get (show rS5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s8, s7, s6, s5, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS6 by decide), reg_ne_get (show rS8 ≠ rS6 by decide),
          reg_ne_get (show rS7 ≠ rS6 by decide), reg_eq_get (show rS6 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s8, s7, s6, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
          reg_eq_get (show rS7 ≠ .x0 by decide), lui_val 4 (by decide)])
    (by simp only [s8, s7, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS9 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide), lui_val 16 (by decide)])
    (by simp only [s8, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS9 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 128 (by decide)])
    (hsin0.of_memAgree (fun a _ => hs8_mem a) (fun _ _ => trivial))
    (fun i hi => absurd hi (Nat.not_lt_zero i.val))
  refine RunsP.bind htl ?_
  intro topLeaves s17 hs17
  rcases hs17 with ⟨hs17_pc, hs17_gp, hs17_sp, hsin17, htl17⟩
  -- [17..23] (7 steps) -> JAL subMerkleReduce (`0x175c`)
  rw [show restS = (((((((((14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + (17 + (6 + (11 + 6)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
        decide,
      show restC = (((((((((14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) +
        (17 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + (5 + ORACLE_QUERY_RISCV_CYCLES))))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
        dsimp [restC]; omega]
  refine RunsP.step_alu codeAt_sign_p1 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
  set s18 := execInstrBr s17 (.ADDI rA3 rZero (imm12 1035))
  have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1000 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x1000 17 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
  set s19 := execInstrBr s18 (.ADDI rA4 rZero (imm12 0))
  have hs19_pc : s19.pc = BitVec.ofNat 64 (0x1000 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x1000 18 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
  set s20 := execInstrBr s19 (.ADDI rA5 rZero (imm12 7))
  have hs20_pc : s20.pc = BitVec.ofNat 64 (0x1000 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x1000 19 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
  set s21 := execInstrBr s20 (.ADDI rA6 rZero (imm12 0))
  have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1000 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x1000 20 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 21) rfl hs21_pc (by decide) trivial (by decide) rfl ?_
  set s22 := execInstrBr s21 (.ADDI rA7 rZero (imm12 16))
  have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1000 + 4 * 22) := by simp only [s22, execInstrBr, hs21_pc, pc_setPC, bv64_add_4_mul 0x1000 21 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 22) rfl hs22_pc (by decide) trivial (by decide) rfl ?_
  set s23 := execInstrBr s22 (.ADDI rS2 rZero (imm12 0))
  have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1000 + 4 * 23) := by simp only [s23, execInstrBr, hs22_pc, pc_setPC, bv64_add_4_mul 0x1000 22 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 23) rfl hs23_pc (by decide)
    (supported_of_codeAt codeAt_sign_p1 (k := 23) rfl) (by decide) rfl ?_
  set s24_call := execInstrBr s23 (.JAL rRa (imm21 1792))
  have hs24c_pc : s24_call.pc = BitVec.ofNat 64 0x175c := by
    simp only [s24_call, execInstrBr, pc_setPC, hs23_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 23) 1792 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs24c_reg : ∀ r, r ≠ rRa → r ≠ rS2 → r ≠ rA7 → r ≠ rA6 → r ≠ rA5 → r ≠ rA4 → r ≠ rA3 →
      s24_call.getReg r = s17.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
    simp only [s24_call, s23, s22, s21, s20, s19, s18, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm, reg_ne_get h4.symm,
      reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm]
  have hs24c_mem : ∀ a, s24_call.getMem a = s17.getMem a := fun a => by
    simp only [s24_call, s23, s22, s21, s20, s19, s18, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hmr := subMerkleReduce_runs (retPC := 0x1000 + 4 * 24) (tree := 0) (H := 7) (target := 0)
    (hShift := 16) (authPtr := 0) (baseHdr := BitVec.ofNat 64 1035) (nodes := topLeaves)
    codeAt_sign_merkleReduce (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl rfl) (qXmssNode_hdr_bridge 4 0 (by decide) (by decide)) hs24c_pc
    (by rw [hs24c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs17_gp])
    (by simp only [s24_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs23_pc, bv64_add_4_mul 0x1000 23 (by decide)])
    (by simp only [s24_call, s23, s22, s21, s20, s19, s18, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rS2 ≠ rA3 by decide),
          reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
          reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
          reg_eq_get (show rA3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1035 (by decide)])
    (by simp only [s24_call, s23, s22, s21, s20, s19, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rS2 ≠ rA4 by decide),
          reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
          reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s24_call, s23, s22, s21, s20, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rS2 ≠ rA5 by decide),
          reg_ne_get (show rA7 ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
          reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 7 (by decide)])
    (by simp only [s24_call, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
          reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s24_call, s23, s22, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA7 by decide), reg_ne_get (show rS2 ≠ rA7 by decide),
          reg_eq_get (show rA7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 16 (by decide)])
    (by simp only [s24_call, s23, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (fun i => by rw [hs24c_mem, hs24c_mem]; exact ⟨(htl17 i).2.2.1, (htl17 i).2.2.2⟩)
  refine RunsP.bind hmr ?_
  intro topTree s24 hs24
  rcases hs24 with ⟨hs24_pc, hs24_s0, hs24_s1, _, _, hs24_reg, hs24_agree⟩
  have hs24_gp : s24.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs24_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs24c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs17_gp]
  have hs24_sp : s24.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hs24_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hs24c_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs17_sp]
  have hs24_out17 : MemAgree OutsideScratchMerkle s17 s24 := fun a ha => by
    rw [hs24_agree a ⟨ha, Or.inl rfl⟩, hs24c_mem]
  have hsin24 : SignInputsMem sk msg s24 := hsin17.of_memAgree hs24_out17 fun a ha =>
    ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩
  -- Unfold `hashNode (qPrfMsg sk msg)` -> `queryH (qPrfMsg sk msg)`
  simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  -- [24..40] (17 steps): store pk -> 0x20B0/0x20B8, build qPrfMsg -> JAL subHash1 (`0x14c0`)
  rw [show (40 : Nat) =
        ((((((((((((((((((6 + (11 + 6)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by decide,
      show 17 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + (5 + ORACLE_QUERY_RISCV_CYCLES))) =
        (((((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + (5 + ORACLE_QUERY_RISCV_CYCLES))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega]
  refine RunsP.step_sd codeAt_sign_p1 (k := 24) (addr := 0x20B0) rfl hs24_pc (by decide)
    (by rw [hs24_gp, sext12_nat 176 (by decide), bv64_add_ofNat GP_BASE 176 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s25 := (s24.setMem 0x20B0#64 (s24.getReg rS0)).setPC (s24.pc + 4)
  have hs25_pc : s25.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x1000 24 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 25) (addr := 0x20B8) rfl hs25_pc (by decide)
    (by simp only [s25, MachineState.getReg_setPC, getReg_setMem, hs24_gp, sext12_nat 184 (by decide), bv64_add_ofNat GP_BASE 184 (by decide)])
    (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s26 := (s25.setMem 0x20B8#64 (s25.getReg rS1)).setPC (s25.pc + 4)
  have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1000 + 4 * 26) := by simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul 0x1000 25 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 26) (addr := 0x2000) rfl hs26_pc (by decide)
    (by simp only [s26, s25, MachineState.getReg_setPC, getReg_setMem, hs24_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
  set s27 := (s26.setMem 0x2000#64 (s26.getReg rZero)).setPC (s26.pc + 4)
  have hs27_pc : s27.pc = BitVec.ofNat 64 (0x1000 + 4 * 27) := by simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul 0x1000 26 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 27) (addr := 0x2008) rfl hs27_pc (by decide)
    (by simp only [s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, hs24_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)]) (by decide) hbd.2.1 ?_
  set s28 := (s27.setMem 0x2008#64 (s27.getReg rZero)).setPC (s27.pc + 4)
  have hs28_pc : s28.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul 0x1000 27 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 28) (addr := 16) rfl hs28_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 16 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s29 := (s28.setReg rT1 (s28.getMem 16#64)).setPC (s28.pc + 4)
  have hs29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, hs28_pc, pc_setPC, bv64_add_4_mul 0x1000 28 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 29) (addr := 0x2010) rfl hs29_pc (by decide)
    (by simp only [s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s30 := (s29.setMem 0x2010#64 (s29.getReg rT1)).setPC (s29.pc + 4)
  have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul 0x1000 29 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 30) (addr := 24) rfl hs30_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 24 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s31 := (s30.setReg rT1 (s30.getMem 24#64)).setPC (s30.pc + 4)
  have hs31_pc : s31.pc = BitVec.ofNat 64 (0x1000 + 4 * 31) := by simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul 0x1000 30 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 31) (addr := 0x2018) rfl hs31_pc (by decide)
    (by simp only [s31, s30, s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s32 := (s31.setMem 0x2018#64 (s31.getReg rT1)).setPC (s31.pc + 4)
  have hs32_pc : s32.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul 0x1000 31 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 32) (addr := 32) rfl hs32_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 32 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s33 := (s32.setReg rT1 (s32.getMem 32#64)).setPC (s32.pc + 4)
  have hs33_pc : s33.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x1000 32 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 33) (addr := 0x2020) rfl hs33_pc (by decide)
    (by simp only [s33, s32, s31, s30, s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
  set s34 := (s33.setMem 0x2020#64 (s33.getReg rT1)).setPC (s33.pc + 4)
  have hs34_pc : s34.pc = BitVec.ofNat 64 (0x1000 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x1000 33 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 34) (addr := 40) rfl hs34_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 40 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s35 := (s34.setReg rT1 (s34.getMem 40#64)).setPC (s34.pc + 4)
  have hs35_pc : s35.pc = BitVec.ofNat 64 (0x1000 + 4 * 35) := by simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul 0x1000 34 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 35) (addr := 0x2028) rfl hs35_pc (by decide)
    (by simp only [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s36 := (s35.setMem 0x2028#64 (s35.getReg rT1)).setPC (s35.pc + 4)
  have hs36_pc : s36.pc = BitVec.ofNat 64 (0x1000 + 4 * 36) := by simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul 0x1000 35 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 36) (addr := 48) rfl hs36_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 48 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s37 := (s36.setReg rT1 (s36.getMem 48#64)).setPC (s36.pc + 4)
  have hs37_pc : s37.pc = BitVec.ofNat 64 (0x1000 + 4 * 37) := by simp only [s37, hs36_pc, pc_setPC, bv64_add_4_mul 0x1000 36 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 37) (addr := 0x2030) rfl hs37_pc (by decide)
    (by simp only [s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s38 := (s37.setMem 0x2030#64 (s37.getReg rT1)).setPC (s37.pc + 4)
  have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1000 + 4 * 38) := by simp only [s38, hs37_pc, pc_setPC, bv64_add_4_mul 0x1000 37 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 38) (addr := 56) rfl hs38_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 56 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s39 := (s38.setReg rT1 (s38.getMem 56#64)).setPC (s38.pc + 4)
  have hs39_pc : s39.pc = BitVec.ofNat 64 (0x1000 + 4 * 39) := by simp only [s39, hs38_pc, pc_setPC, bv64_add_4_mul 0x1000 38 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 39) (addr := 0x2038) rfl hs39_pc (by decide)
    (by simp only [s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs24_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.1 ?_
  set s40 := (s39.setMem 0x2038#64 (s39.getReg rT1)).setPC (s39.pc + 4)
  have hs40_pc : s40.pc = BitVec.ofNat 64 (0x1000 + 4 * 40) := by simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul 0x1000 39 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 40) rfl hs40_pc (by decide)
    (supported_of_codeAt codeAt_sign_p1 (k := 40) rfl) (by decide) rfl ?_
  set s41_call := execInstrBr s40 (.JAL rRa (imm21 1056))
  have hs41c_pc : s41_call.pc = BitVec.ofNat 64 0x14c0 := by
    simp only [s41_call, execInstrBr, pc_setPC, hs40_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 40) 1056 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs41c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → s41_call.getReg r = s24.getReg r := fun r h1 h2 => by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm]
  have hs41c_out : MemAgree (fun a => Outside 0x2000 0x20C0 a) s24 s41_call := fun a ha => by
    have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x20C0 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      dsimp [Outside] at ha; omega
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x20B8 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x20B0 (by decide) (by decide))]
  have hs41c_pk0 : s41_call.getMem 0x20B0#64 = nodeLo topTree.1 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2038#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2030#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2028#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x20B8#64), MachineState.getMem_setMem_eq, hs24_s0]
  have hs41c_pk1 : s41_call.getMem 0x20B8#64 = nodeHi topTree.1 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2038#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2030#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2028#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs24_s1]
  have hs41c_q1 : s41_call.getMem 0x2008#64 = 0#64 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64), MachineState.getMem_setMem_eq, getReg_x0]
  have hs41c_m0 : s41_call.getMem 0x2020#64 = wordOf256 msg 0 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
      MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
      MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64), MachineState.getMem_setMem_eq,
      MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x20B8#64),
      MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x20B0#64), hsin24.msg0]
  have hs41c_m1 : s41_call.getMem 0x2028#64 = wordOf256 msg 1 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
      MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64), MachineState.getMem_setMem_eq,
      MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x20B8#64),
      MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x20B0#64), hsin24.msg1]
  have hs41c_m2 : s41_call.getMem 0x2030#64 = wordOf256 msg 2 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64), MachineState.getMem_setMem_eq,
      MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2028#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x20B8#64),
      MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x20B0#64), hsin24.msg2]
  have hs41c_m3 : s41_call.getMem 0x2038#64 = wordOf256 msg 3 := by
    simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_eq,
      MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2030#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2028#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2020#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2018#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2010#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2008#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2000#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x20B8#64),
      MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x20B0#64), hsin24.msg3]
  have hs41c_q : qbuf1Query s41_call = qPrfMsg sk msg := by
    unfold qbuf1Query qPrfMsg
    have hw0 : s41_call.getMem 0x2000#64 = 0#64 := by
      simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64), MachineState.getMem_setMem_eq, getReg_x0]
    have hw2 : s41_call.getMem 0x2010#64 = wordOf256 sk 2 := by
      simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
        execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2000#64),
        MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x20B8#64),
        MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x20B0#64), hsin24.sk2]
    have hw3 : s41_call.getMem 0x2018#64 = wordOf256 sk 3 := by
      simp only [s41_call, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25,
        execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2000#64),
        MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x20B8#64),
        MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x20B0#64), hsin24.sk3]
    rw [hw0, hs41c_q1, hw2, hw3, hs41c_m0, hs41c_m1, hs41c_m2, hs41c_m3]; rfl
  refine RunsP.bind (subHash1_runs (retPC := 0x1000 + 4 * 41) codeAt_sign_hash1 (by decide) hs41c_pc
    (by rw [hs41c_reg rGp (by decide) (by decide), hs24_gp])
    (by simp only [s41_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs40_pc, bv64_add_4_mul 0x1000 40 (by decide)])
    (by decide) (by decide) hs41c_q) ?_
  intro ansR s41 hs41
  rcases hs41 with ⟨hs41_pc, hs41_h0, hs41_h1, _, _, hs41_reg, hs41_agree⟩
  have hs41_gp : s41.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs41_reg rGp (by decide) (by decide) (by decide) (by decide), hs41c_reg rGp (by decide) (by decide), hs24_gp]
  have hs41_sp : s41.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hs41_reg rSp (by decide) (by decide) (by decide) (by decide), hs41c_reg rSp (by decide) (by decide), hs24_sp]
  -- [41..51] (11 steps): store r -> 80/88, overwrite QBUF1[0]=3, QBUF1[2..3]=pk -> JAL subHash1 (`0x14c0`)
  rw [show (17 : Nat) = (((((((((((6 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega,
      show 11 + (5 + ORACLE_QUERY_RISCV_CYCLES) =
        ((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega]
  refine RunsP.step_ld codeAt_sign_p1 (k := 41) (addr := 0x2040) rfl hs41_pc (by decide)
    (by rw [hs41_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s42 := (s41.setReg rT1 (s41.getMem 0x2040#64)).setPC (s41.pc + 4)
  have hs42_pc : s42.pc = BitVec.ofNat 64 (0x1000 + 4 * 42) := by simp only [s42, hs41_pc, pc_setPC, bv64_add_4_mul 0x1000 41 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 42) (addr := 80) rfl hs42_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 80 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s43 := (s42.setMem 80#64 (s42.getReg rT1)).setPC (s42.pc + 4)
  have hs43_pc : s43.pc = BitVec.ofNat 64 (0x1000 + 4 * 43) := by simp only [s43, hs42_pc, pc_setPC, bv64_add_4_mul 0x1000 42 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 43) (addr := 0x2048) rfl hs43_pc (by decide)
    (by simp only [s43, s42, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs41_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s44 := (s43.setReg rT1 (s43.getMem 0x2048#64)).setPC (s43.pc + 4)
  have hs44_pc : s44.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by simp only [s44, hs43_pc, pc_setPC, bv64_add_4_mul 0x1000 43 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 44) (addr := 88) rfl hs44_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 88 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  set s45 := (s44.setMem 88#64 (s44.getReg rT1)).setPC (s44.pc + 4)
  have hs45_pc : s45.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by simp only [s45, hs44_pc, pc_setPC, bv64_add_4_mul 0x1000 44 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 45) rfl hs45_pc (by decide) trivial (by decide) rfl ?_
  set s46 := execInstrBr s45 (.ADDI rT1 rZero (imm12 3))
  have hs46_pc : s46.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) := by simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul 0x1000 45 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 46) (addr := 0x2000) rfl hs46_pc (by decide)
    (by simp only [s46, s45, s44, s43, s42, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rGp by decide), hs41_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
  set s47 := (s46.setMem 0x2000#64 (s46.getReg rT1)).setPC (s46.pc + 4)
  have hs47_pc : s47.pc = BitVec.ofNat 64 (0x1000 + 4 * 47) := by simp only [s47, hs46_pc, pc_setPC, bv64_add_4_mul 0x1000 46 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 47) (addr := 0x20B0) rfl hs47_pc (by decide)
    (by simp only [s47, s46, s45, s44, s43, s42, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rGp by decide), hs41_gp, sext12_nat 176 (by decide), bv64_add_ofNat GP_BASE 176 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s48 := (s47.setReg rT1 (s47.getMem 0x20B0#64)).setPC (s47.pc + 4)
  have hs48_pc : s48.pc = BitVec.ofNat 64 (0x1000 + 4 * 48) := by simp only [s48, hs47_pc, pc_setPC, bv64_add_4_mul 0x1000 47 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 48) (addr := 0x2010) rfl hs48_pc (by decide)
    (by simp only [s48, s47, s46, s45, s44, s43, s42, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rGp by decide), hs41_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s49 := (s48.setMem 0x2010#64 (s48.getReg rT1)).setPC (s48.pc + 4)
  have hs49_pc : s49.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by simp only [s49, hs48_pc, pc_setPC, bv64_add_4_mul 0x1000 48 (by decide)]
  refine RunsP.step_ld codeAt_sign_p1 (k := 49) (addr := 0x20B8) rfl hs49_pc (by decide)
    (by simp only [s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rGp by decide), hs41_gp, sext12_nat 184 (by decide), bv64_add_ofNat GP_BASE 184 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s50 := (s49.setReg rT1 (s49.getMem 0x20B8#64)).setPC (s49.pc + 4)
  have hs50_pc : s50.pc = BitVec.ofNat 64 (0x1000 + 4 * 50) := by simp only [s50, hs49_pc, pc_setPC, bv64_add_4_mul 0x1000 49 (by decide)]
  refine RunsP.step_sd codeAt_sign_p1 (k := 50) (addr := 0x2018) rfl hs50_pc (by decide)
    (by simp only [s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rGp by decide), hs41_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s51 := (s50.setMem 0x2018#64 (s50.getReg rT1)).setPC (s50.pc + 4)
  have hs51_pc : s51.pc = BitVec.ofNat 64 (0x1000 + 4 * 51) := by simp only [s51, hs50_pc, pc_setPC, bv64_add_4_mul 0x1000 50 (by decide)]
  refine RunsP.step_alu codeAt_sign_p1 (k := 51) rfl hs51_pc (by decide)
    (supported_of_codeAt codeAt_sign_p1 (k := 51) rfl) (by decide) rfl ?_
  set s52_call := execInstrBr s51 (.JAL rRa (imm21 1012))
  have hs52c_pc : s52_call.pc = BitVec.ofNat 64 0x14c0 := by
    simp only [s52_call, execInstrBr, pc_setPC, hs51_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 51) 1012 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs52c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → s52_call.getReg r = s41.getReg r := fun r h1 h2 => by
    simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm]
  have hs52c_mem_ne : ∀ a, a ≠ 80#64 → a ≠ 88#64 → a ≠ 0x2000#64 → a ≠ 0x2010#64 → a ≠ 0x2018#64 →
      s52_call.getMem a = s41.getMem a := fun a h1 h2 h3 h4 h5 => by
    simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_ne h5,
      MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
  have hs52c_q1 : s52_call.getMem 0x2008#64 = 0#64 := by
    rw [hs52c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hs41_agree _ (by dsimp [Outside]; decide), hs41c_q1]
  have hs52c_q : qbuf1Query s52_call = qPrehash topTree.1 msg := by
    unfold qbuf1Query qPrehash
    have hw0 : s52_call.getMem 0x2000#64 = hdr0 3 0 0 0 := by
      simp only [s52_call, s51, s50, s49, s48, s47, s46, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 3 (by decide)]; rfl
    have hw2 : s52_call.getMem 0x2010#64 = nodeLo topTree.1 := by
      simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 0x2000#64),
        MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 88#64),
        MachineState.getMem_setMem_ne (by decide : 0x20B0#64 ≠ 80#64)]
      rw [hs41_agree _ (by dsimp [Outside]; decide), hs41c_pk0]
    have hw3 : s52_call.getMem 0x2018#64 = nodeHi topTree.1 := by
      simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 0x2000#64),
        MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 88#64),
        MachineState.getMem_setMem_ne (by decide : 0x20B8#64 ≠ 80#64)]
      rw [hs41_agree _ (by dsimp [Outside]; decide), hs41c_pk1]
    rw [hw0, hs52c_q1, hw2, hw3,
        hs52c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs41_agree _ (by dsimp [Outside]; decide), hs41c_m0,
        hs52c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs41_agree _ (by dsimp [Outside]; decide), hs41c_m1,
        hs52c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs41_agree _ (by dsimp [Outside]; decide), hs41c_m2,
        hs52c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs41_agree _ (by dsimp [Outside]; decide), hs41c_m3]; rfl
  rw [← Nat.add_zero 6, ← Nat.add_zero (5 + ORACLE_QUERY_RISCV_CYCLES)]
  refine RunsP.bind (s1 := 6) (s2 := 0) (c1 := 5 + ORACLE_QUERY_RISCV_CYCLES) (c2 := 0)
    (subHash1_runs (retPC := 0x10d0 + 4 * 0) codeAt_sign_hash1 (by decide) hs52c_pc
    (by rw [hs52c_reg rGp (by decide) (by decide), hs41_gp])
    (by simp only [s52_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs51_pc, bv64_add_4_mul 0x1000 51 (by decide)])
    (by decide) (by decide) hs52c_q) ?_
  intro mHash s52 hs52
  rcases hs52 with ⟨hs52_pc, hs52_h0, hs52_h1, hs52_h2, hs52_h3, hs52_reg, hs52_agree⟩
  have hs52_out17 : MemAgree (fun a => Outside 0x2000 0x20C0 a ∧ Outside MERKLE_BUF_BASE (MERKLE_BUF_BASE + 0x20000) a ∧ a ≠ 80 ∧ a ≠ 88) s17 s52 := fun a ha => by
    have ha_out : Outside 0x2040 0x2060 a.toNat := by have := ha.1; dsimp [Outside] at this ⊢; omega
    have hne : ∀ m : Nat, (m = 80 ∨ m = 88 ∨ m = 0x2000 ∨ m = 0x2010 ∨ m = 0x2018) → a ≠ BitVec.ofNat 64 m := fun m hm he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide)] at this
      have := ha.1; dsimp [Outside] at this
      rcases hm with rfl|rfl|rfl|rfl|rfl <;> omega
    rw [hs52_agree a ha_out, hs52c_mem_ne a (hne 80 (by simp)) (hne 88 (by simp)) (hne 0x2000 (by simp))
          (hne 0x2010 (by simp)) (hne 0x2018 (by simp)),
        hs41_agree a ha_out, hs41c_out a ha.1,
        hs24_out17 a ⟨by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega, ha.2.1⟩]
  refine RunsP.ret ⟨hs52_pc,
    by rw [hs52_reg rGp (by decide) (by decide) (by decide) (by decide), hs52c_reg rGp (by decide) (by decide), hs41_gp],
    by rw [hs52_reg rSp (by decide) (by decide) (by decide) (by decide), hs52c_reg rSp (by decide) (by decide), hs41_sp],
    hsin17.of_memAgree hs52_out17 (fun a ha => ⟨by dsimp [Outside]; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega, by omega, by omega⟩),
    fun i => by
      have hi := i.isLt
      have hok : ∀ m : Nat, 0x4000 ≤ m → m < 0x4800 →
          s52.getMem (BitVec.ofNat 64 m) = s17.getMem (BitVec.ofNat 64 m) := fun m h1 h2 =>
        hs52_out17 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                         exact ⟨by dsimp [Outside]; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega, by omega, by omega⟩)
      rw [hok _ (by omega) (by omega), hok _ (by omega) (by omega)]
      exact ⟨(htl17 i).1, (htl17 i).2.1⟩,
    by rw [hs52_agree 80#64 (by dsimp [Outside]; decide)]
       simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
         MachineState.getMem_setPC, MachineState.getMem_setReg,
         MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 0x2018#64),
         MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 0x2010#64),
         MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 0x2000#64),
         MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 88#64), MachineState.getMem_setMem_eq,
         MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hs41_h0]
       exact wordOf256_0_eq_nodeLo ansR,
    by rw [hs52_agree 88#64 (by dsimp [Outside]; decide)]
       simp only [s52_call, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, execInstrBr,
         MachineState.getMem_setPC, MachineState.getMem_setReg,
         MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2018#64),
         MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2010#64),
         MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2000#64), MachineState.getMem_setMem_eq,
         MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
         MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 80#64), hs41_h1]
       exact wordOf256_1_eq_nodeHi ansR,
    by rw [hs52_agree 0x2008#64 (by dsimp [Outside]; decide), hs52c_q1],
    hs52_h0, hs52_h1, hs52_h2, hs52_h3⟩

/-! ### 3. `sign_phase2_runs` (`signPhase2[0..46]`, `0x10d0` -> `0x118c` or fail) -/

def SIGN_P2_STEPS : Nat := 18 + (POW_MAX_CTR * SIGN_POW_ITER_STEPS + 4) + 19
def SIGN_P2_CYCS  : Nat := 18 + (POW_MAX_CTR * SIGN_POW_ITER_CYCS + 4) + 19

set_option maxHeartbeats 1200000 in
theorem sign_phase2_runs (r : Node) (mHash : BitVec 256) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x10d0 + 4 * 0))
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hsp : s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES)
    (hr0 : s.getMem 80#64 = nodeLo r) (hr1 : s.getMem 88#64 = nodeHi r)
    (hq1 : s.getMem 0x2008#64 = 0#64)
    (hm0 : s.getMem 0x2040#64 = wordOf256 mHash 0)
    (hm1 : s.getMem 0x2048#64 = wordOf256 mHash 1)
    (hm2 : s.getMem 0x2050#64 = wordOf256 mHash 2)
    (hm3 : s.getMem 0x2058#64 = wordOf256 mHash 3) :
    RunsP signImage s (grindPow r mHash)
      (fun res s' =>
        match res with
        | none => fetch signImage s' = some (.base .ECALL) ∧ s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 1#64
        | some (gCtr, dig) =>
          let pos := digestPos dig
          s'.pc = BitVec.ofNat 64 (0x118c + 4 * 0) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
          s'.getReg rS3 = BitVec.ofNat 64 (layerTree pos 0) ∧
          s'.getReg rS4 = BitVec.ofNat 64 (layerLeaf pos 0) ∧
          s'.getReg rS5 = 0#64 ∧
          s'.getReg rS6 = BitVec.ofNat 64 0x2410 ∧
          s'.getReg rS7 = nodeLo ((dig >>> 60).extractLsb' 0 128) ∧
          s'.getReg rS8 = nodeHi ((dig >>> 60).extractLsb' 0 128) ∧
          s'.getReg rS9 = BitVec.ofNat 64 pos ∧
          s'.getReg rS11 = BitVec.ofNat 64 96 ∧
          s'.getMem 0x2080#64 = BitVec.ofNat 64 gCtr.toNat ∧
          s'.getMem 0x2088#64 = 0#64 ∧
          MemAgree (fun a => OutsideScratch a ∧ Outside 0x2080 0x2090 a) s s')
      SIGN_P2_STEPS SIGN_P2_CYCS := by
  have hbd : 80 + 8 ≤ MEMORY_BYTES ∧ 88 + 8 ≤ MEMORY_BYTES ∧
      0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
      0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
      0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
      0x2050 + 8 ≤ MEMORY_BYTES ∧ 0x2058 + 8 ≤ MEMORY_BYTES ∧
      0x2080 + 8 ≤ MEMORY_BYTES ∧ 0x2088 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show SIGN_P2_STEPS =
        (((((((((((((((((((POW_MAX_CTR * SIGN_POW_ITER_STEPS + 4) + 19) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [SIGN_P2_STEPS]; omega,
      show SIGN_P2_CYCS =
        (((((((((((((((((((POW_MAX_CTR * SIGN_POW_ITER_CYCS + 4) + 19) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [SIGN_P2_CYCS]; omega]
  -- [0..17] (18 steps)
  refine RunsP.step_ld codeAt_sign_p2 (k := 0) (addr := 80) rfl hpc (by decide)
    (by simp only [getReg_x0, sext12_nat 80 (by decide), BitVec.zero_add]) (by decide) hbd.1 ?_
  set s1 := (s.setReg rT1 (s.getMem 80#64)).setPC (s.pc + 4)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x10d0 + 4 * 1) := by simp only [s1, hpc, pc_setPC, bv64_add_4_mul 0x10d0 0 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 1) (addr := 0x2010) rfl hs1_pc (by decide)
    (by simp only [s1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rGp by decide), hgp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
    (by decide) hbd.2.2.1 ?_
  set s2 := (s1.setMem 0x2010#64 (s1.getReg rT1)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x10d0 + 4 * 2) := by simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul 0x10d0 1 (by decide)]
  refine RunsP.step_ld codeAt_sign_p2 (k := 2) (addr := 88) rfl hs2_pc (by decide)
    (by simp only [getReg_x0, sext12_nat 88 (by decide), BitVec.zero_add]) (by decide) hbd.2.1 ?_
  set s3 := (s2.setReg rT1 (s2.getMem 88#64)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x10d0 + 4 * 3) := by simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul 0x10d0 2 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 3) (addr := 0x2018) rfl hs3_pc (by decide)
    (by simp only [s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s4 := (s3.setMem 0x2018#64 (s3.getReg rT1)).setPC (s3.pc + 4)
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x10d0 + 4 * 4) := by simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul 0x10d0 3 (by decide)]
  refine RunsP.step_ld codeAt_sign_p2 (k := 4) (addr := 0x2040) rfl hs4_pc (by decide)
    (by simp only [s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s5 := (s4.setReg rT1 (s4.getMem 0x2040#64)).setPC (s4.pc + 4)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x10d0 + 4 * 5) := by simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul 0x10d0 4 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 5) (addr := 0x2020) rfl hs5_pc (by decide)
    (by simp only [s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
  set s6 := (s5.setMem 0x2020#64 (s5.getReg rT1)).setPC (s5.pc + 4)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x10d0 + 4 * 6) := by simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul 0x10d0 5 (by decide)]
  refine RunsP.step_ld codeAt_sign_p2 (k := 6) (addr := 0x2048) rfl hs6_pc (by decide)
    (by simp only [s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s7 := (s6.setReg rT1 (s6.getMem 0x2048#64)).setPC (s6.pc + 4)
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x10d0 + 4 * 7) := by simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul 0x10d0 6 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 7) (addr := 0x2028) rfl hs7_pc (by decide)
    (by simp only [s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s8 := (s7.setMem 0x2028#64 (s7.getReg rT1)).setPC (s7.pc + 4)
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x10d0 + 4 * 8) := by simp only [s8, hs7_pc, pc_setPC, bv64_add_4_mul 0x10d0 7 (by decide)]
  refine RunsP.step_ld codeAt_sign_p2 (k := 8) (addr := 0x2050) rfl hs8_pc (by decide)
    (by simp only [s8, s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s9 := (s8.setReg rT1 (s8.getMem 0x2050#64)).setPC (s8.pc + 4)
  have hs9_pc : s9.pc = BitVec.ofNat 64 (0x10d0 + 4 * 9) := by simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul 0x10d0 8 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 9) (addr := 0x2030) rfl hs9_pc (by decide)
    (by simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s10 := (s9.setMem 0x2030#64 (s9.getReg rT1)).setPC (s9.pc + 4)
  have hs10_pc : s10.pc = BitVec.ofNat 64 (0x10d0 + 4 * 10) := by simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x10d0 9 (by decide)]
  refine RunsP.step_ld codeAt_sign_p2 (k := 10) (addr := 0x2058) rfl hs10_pc (by decide)
    (by simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 88 (by decide), bv64_add_ofNat GP_BASE 88 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s11 := (s10.setReg rT1 (s10.getMem 0x2058#64)).setPC (s10.pc + 4)
  have hs11_pc : s11.pc = BitVec.ofNat 64 (0x10d0 + 4 * 11) := by simp only [s11, hs10_pc, pc_setPC, bv64_add_4_mul 0x10d0 10 (by decide)]
  refine RunsP.step_sd codeAt_sign_p2 (k := 11) (addr := 0x2038) rfl hs11_pc (by decide)
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.1 ?_
  set s12 := (s11.setMem 0x2038#64 (s11.getReg rT1)).setPC (s11.pc + 4)
  have hs12_pc : s12.pc = BitVec.ofNat 64 (0x10d0 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x10d0 11 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 12) rfl hs12_pc (by decide) trivial (by decide) rfl ?_
  set s13 := execInstrBr s12 (.ADDI rS9 rZero (imm12 0))
  have hs13_pc : s13.pc = BitVec.ofNat 64 (0x10d0 + 4 * 13) := by simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul 0x10d0 12 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
  set s14 := execInstrBr s13 (.LUI rS10 8594#20)
  have hs14_pc : s14.pc = BitVec.ofNat 64 (0x10d0 + 4 * 14) := by simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x10d0 13 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
  set s15 := execInstrBr s14 (.ADDI rT0 rZero (imm12 0))
  have hs15_pc : s15.pc = BitVec.ofNat 64 (0x10d0 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x10d0 14 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
  set s16 := execInstrBr s15 (.ADDI rA0 rGp (imm12 0))
  have hs16_pc : s16.pc = BitVec.ofNat 64 (0x10d0 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x10d0 15 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 16) rfl hs16_pc (by decide) trivial (by decide) rfl ?_
  set s17 := execInstrBr s16 (.ADDI rA1 rZero (imm12 64))
  have hs17_pc : s17.pc = BitVec.ofNat 64 (0x10d0 + 4 * 17) := by simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul 0x10d0 16 (by decide)]
  refine RunsP.step_alu codeAt_sign_p2 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
  set s18 := execInstrBr s17 (.ADDI rA2 rGp (imm12 64))
  have hs18_pc : s18.pc = BitVec.ofNat 64 (0x10d0 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x10d0 17 (by decide)]
  have hs18_reg : ∀ r, r ≠ rA2 → r ≠ rA1 → r ≠ rA0 → r ≠ rT0 → r ≠ rS10 → r ≠ rS9 → r ≠ rT1 →
      s18.getReg r = s.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm,
      reg_ne_get h3.symm, reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm]
  have hs18_out : MemAgree OutsideScratch s s18 := fun a ha => by
    have hne : ∀ m : Nat, 0x2010 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold OutsideScratch Outside QBUF1_BASE at ha; omega
    simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide))]
  have hpow := sign_pow_loop r mHash POW_MAX_CTR 0 (by decide) (by decide) s18 hs18_pc
    (by rw [hs18_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
    (by simp only [s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
          reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rA2 ≠ rA0 by decide),
          reg_ne_get (show rA1 ≠ rA0 by decide), reg_eq_get (show rA0 ≠ .x0 by decide),
          reg_ne_get (show rT0 ≠ rGp by decide), reg_ne_get (show rS10 ≠ rGp by decide),
          reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 0 (by decide), BitVec.add_zero])
    (by simp only [s18, s17, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA2 ≠ rA1 by decide),
          reg_eq_get (show rA1 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 64 (by decide)])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_eq_get (show rA2 ≠ .x0 by decide),
          reg_ne_get (show rA1 ≠ rGp by decide), reg_ne_get (show rA0 ≠ rGp by decide),
          reg_ne_get (show rT0 ≠ rGp by decide), reg_ne_get (show rS10 ≠ rGp by decide),
          reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rT1 ≠ rGp by decide),
          hgp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
    (by simp only [s18, s17, s16, s15, s14, s13, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rS9 by decide), reg_ne_get (show rA1 ≠ rS9 by decide),
          reg_ne_get (show rA0 ≠ rS9 by decide), reg_ne_get (show rT0 ≠ rS9 by decide),
          reg_ne_get (show rS10 ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rS10 by decide), reg_ne_get (show rA1 ≠ rS10 by decide),
          reg_ne_get (show rA0 ≠ rS10 by decide), reg_ne_get (show rT0 ≠ rS10 by decide),
          reg_eq_get (show rS10 ≠ .x0 by decide), lui_val 8594 (by decide)]
        exact congrArg (BitVec.ofNat 64) (by unfold POW_MAX_CTR; decide))
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64), hq1])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hr0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64), MachineState.getMem_setMem_eq,
          MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2010#64), hr1])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64), MachineState.getMem_setMem_eq,
          MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2010#64), hm0])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64), MachineState.getMem_setMem_eq,
          MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2010#64), hm1])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64), MachineState.getMem_setMem_eq,
          MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2010#64), hm2])
    (by simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_eq,
          MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2010#64), hm3])
  rw [show grindPow r mHash = grindPowLoop r mHash POW_MAX_CTR 0 >>= pure from (bind_pure _).symm]
  refine RunsP.bind (s1 := POW_MAX_CTR * SIGN_POW_ITER_STEPS + 4) (s2 := 19)
    (c1 := POW_MAX_CTR * SIGN_POW_ITER_CYCS + 4) (c2 := 19) hpow ?_
  intro res s28 hs28
  cases res with
  | none =>
    exact (RunsP.ret hs28).conseq (fun _ _ h => h) (by omega) (by omega)
  | some p =>
    rcases p with ⟨gCtr, dig⟩
    rcases hs28 with ⟨hs28_pc, hs28_gp, hs28_s9, hs28_h0, hs28_h1, hs28_h2, _, hs28_reg, hs28_agree⟩
    have hs28_sp : s28.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
      rw [hs28_reg rSp (by decide) (by decide) (by decide),
          hs18_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp]
    -- [28..46] (19 steps)
    rw [show (19 : Nat) = ((((((((((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by decide]
    refine RunsP.step_sd codeAt_sign_p2 (k := 28) (addr := 0x2080) rfl hs28_pc (by decide)
      (by rw [hs28_gp, sext12_nat 128 (by decide), bv64_add_ofNat GP_BASE 128 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s29 := (s28.setMem 0x2080#64 (s28.getReg rS9)).setPC (s28.pc + 4)
    have hs29_pc : s29.pc = BitVec.ofNat 64 (0x10d0 + 4 * 29) := by simp only [s29, hs28_pc, pc_setPC, bv64_add_4_mul 0x10d0 28 (by decide)]
    refine RunsP.step_sd codeAt_sign_p2 (k := 29) (addr := 0x2088) rfl hs29_pc (by decide)
      (by simp only [s29, MachineState.getReg_setPC, getReg_setMem, hs28_gp, sext12_nat 136 (by decide), bv64_add_ofNat GP_BASE 136 (by decide)])
      (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
    set s30 := (s29.setMem 0x2088#64 (s29.getReg rZero)).setPC (s29.pc + 4)
    have hs30_pc : s30.pc = BitVec.ofNat 64 (0x10d0 + 4 * 30) := by simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul 0x10d0 29 (by decide)]
    refine RunsP.step_ld codeAt_sign_p2 (k := 30) (addr := 0x2040) rfl hs30_pc (by decide)
      (by simp only [s30, s29, MachineState.getReg_setPC, getReg_setMem, hs28_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
    set s31 := (s30.setReg rT1 (s30.getMem 0x2040#64)).setPC (s30.pc + 4)
    have hs31_pc : s31.pc = BitVec.ofNat 64 (0x10d0 + 4 * 31) := by simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul 0x10d0 30 (by decide)]
    refine RunsP.step_ld codeAt_sign_p2 (k := 31) (addr := 0x2048) rfl hs31_pc (by decide)
      (by simp only [s31, s30, s29, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs28_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
    set s32 := (s31.setReg rT2 (s31.getMem 0x2048#64)).setPC (s31.pc + 4)
    have hs32_pc : s32.pc = BitVec.ofNat 64 (0x10d0 + 4 * 32) := by simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul 0x10d0 31 (by decide)]
    refine RunsP.step_ld codeAt_sign_p2 (k := 32) (addr := 0x2050) rfl hs32_pc (by decide)
      (by simp only [s32, s31, s30, s29, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
            reg_ne_get (show rT1 ≠ rGp by decide), hs28_gp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)])
      (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s33 := (s32.setReg rT3 (s32.getMem 0x2050#64)).setPC (s32.pc + 4)
    have hs33_pc : s33.pc = BitVec.ofNat 64 (0x10d0 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x10d0 32 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 33) rfl hs33_pc (by decide) trivial (by decide) rfl ?_
    set s34 := execInstrBr s33 (.SRLI rS9 rT1 17#6)
    have hs34_pc : s34.pc = BitVec.ofNat 64 (0x10d0 + 4 * 34) := by simp only [s34, execInstrBr, hs33_pc, pc_setPC, bv64_add_4_mul 0x10d0 33 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 34) rfl hs34_pc (by decide) trivial (by decide) rfl ?_
    set s35 := execInstrBr s34 (.SLLI rS9 rS9 21#6)
    have hs35_pc : s35.pc = BitVec.ofNat 64 (0x10d0 + 4 * 35) := by simp only [s35, execInstrBr, hs34_pc, pc_setPC, bv64_add_4_mul 0x10d0 34 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 35) rfl hs35_pc (by decide) trivial (by decide) rfl ?_
    set s36 := execInstrBr s35 (.SRLI rS9 rS9 21#6)
    have hs36_pc : s36.pc = BitVec.ofNat 64 (0x10d0 + 4 * 36) := by simp only [s36, execInstrBr, hs35_pc, pc_setPC, bv64_add_4_mul 0x10d0 35 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 36) rfl hs36_pc (by decide) trivial (by decide) rfl ?_
    set s37 := execInstrBr s36 (.SRLI rS7 rT1 60#6)
    have hs37_pc : s37.pc = BitVec.ofNat 64 (0x10d0 + 4 * 37) := by simp only [s37, execInstrBr, hs36_pc, pc_setPC, bv64_add_4_mul 0x10d0 36 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 37) rfl hs37_pc (by decide) trivial (by decide) rfl ?_
    set s38 := execInstrBr s37 (.SLLI rT4 rT2 4#6)
    have hs38_pc : s38.pc = BitVec.ofNat 64 (0x10d0 + 4 * 38) := by simp only [s38, execInstrBr, hs37_pc, pc_setPC, bv64_add_4_mul 0x10d0 37 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 38) rfl hs38_pc (by decide) trivial (by decide) rfl ?_
    set s39 := execInstrBr s38 (.OR rS7 rS7 rT4)
    have hs39_pc : s39.pc = BitVec.ofNat 64 (0x10d0 + 4 * 39) := by simp only [s39, execInstrBr, hs38_pc, pc_setPC, bv64_add_4_mul 0x10d0 38 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 39) rfl hs39_pc (by decide) trivial (by decide) rfl ?_
    set s40 := execInstrBr s39 (.SRLI rS8 rT2 60#6)
    have hs40_pc : s40.pc = BitVec.ofNat 64 (0x10d0 + 4 * 40) := by simp only [s40, execInstrBr, hs39_pc, pc_setPC, bv64_add_4_mul 0x10d0 39 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 40) rfl hs40_pc (by decide) trivial (by decide) rfl ?_
    set s41 := execInstrBr s40 (.SLLI rT4 rT3 4#6)
    have hs41_pc : s41.pc = BitVec.ofNat 64 (0x10d0 + 4 * 41) := by simp only [s41, execInstrBr, hs40_pc, pc_setPC, bv64_add_4_mul 0x10d0 40 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 41) rfl hs41_pc (by decide) trivial (by decide) rfl ?_
    set s42 := execInstrBr s41 (.OR rS8 rS8 rT4)
    have hs42_pc : s42.pc = BitVec.ofNat 64 (0x10d0 + 4 * 42) := by simp only [s42, execInstrBr, hs41_pc, pc_setPC, bv64_add_4_mul 0x10d0 41 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
    set s43 := execInstrBr s42 (.SRLI rS3 rS9 9#6)
    have hs43_pc : s43.pc = BitVec.ofNat 64 (0x10d0 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x10d0 42 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 43) rfl hs43_pc (by decide) trivial (by decide) rfl ?_
    set s44 := execInstrBr s43 (.ANDI rS4 rS9 (imm12 511))
    have hs44_pc : s44.pc = BitVec.ofNat 64 (0x10d0 + 4 * 44) := by simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul 0x10d0 43 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 44) rfl hs44_pc (by decide) trivial (by decide) rfl ?_
    set s45 := execInstrBr s44 (.ADDI rS5 rZero (imm12 0))
    have hs45_pc : s45.pc = BitVec.ofNat 64 (0x10d0 + 4 * 45) := by simp only [s45, execInstrBr, hs44_pc, pc_setPC, bv64_add_4_mul 0x10d0 44 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 45) rfl hs45_pc (by decide) trivial (by decide) rfl ?_
    set s46 := execInstrBr s45 (.ADDI rS6 rGp (imm12 1040))
    have hs46_pc : s46.pc = BitVec.ofNat 64 (0x10d0 + 4 * 46) := by simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul 0x10d0 45 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 46) rfl hs46_pc (by decide) trivial (by decide) rfl ?_
    set s47 := execInstrBr s46 (.ADDI rS11 rZero (imm12 96))
    have hs47_pc : s47.pc = BitVec.ofNat 64 (0x118c + 4 * 0) := by
      simp only [s47, execInstrBr, hs46_pc, pc_setPC, bv64_add_4_mul 0x10d0 46 (by decide)]
    set pos := digestPos dig
    have hpos_64 : pos < 2 ^ 64 := lt_trans (by unfold pos digestPos; exact Nat.mod_lt _ (Nat.pow_pos (by decide))) (by unfold HT_HEIGHT; decide)
    have hs33_t1 : s33.getReg rT1 = wordOf256 dig 0 := by
      simp only [s33, s32, s31, s30, s29, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT3 ≠ rT1 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), MachineState.getMem_setPC,
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2088#64),
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2080#64), hs28_h0]
    have hs33_t2 : s33.getReg rT2 = wordOf256 dig 1 := by
      simp only [s33, s32, s31, s30, s29, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2088#64),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2080#64), hs28_h1]
    have hs33_t3 : s33.getReg rT3 = wordOf256 dig 2 := by
      simp only [s33, s32, s31, s30, s29, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rT3 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2088#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2080#64), hs28_h2]
    have hs36_s9 : s36.getReg rS9 = BitVec.ofNat 64 pos := by
      simp only [s36, s35, s34, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS9 ≠ .x0 by decide),
        hs33_t1, show (17#6 : BitVec 6).toNat = 17 by decide, show (21#6 : BitVec 6).toNat = 21 by decide]
      exact (digestPos_eq_shifts dig).symm
    have hs47_reg_ne : ∀ r, r ≠ rS11 → r ≠ rS6 → r ≠ rS5 → r ≠ rS4 → r ≠ rS3 → r ≠ rS8 →
        r ≠ rT4 → r ≠ rS7 → r ≠ rS9 → r ≠ rT3 → r ≠ rT2 → r ≠ rT1 → s47.getReg r = s28.getReg r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
        simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29,
          execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm,
          reg_ne_get h3.symm, reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm,
          reg_ne_get h8.symm, reg_ne_get h9.symm, reg_ne_get h10.symm, reg_ne_get h11.symm, reg_ne_get h12.symm]
    have hfi := forsInit_eq dig
    refine RunsP.ret ⟨hs47_pc,
      by rw [hs47_reg_ne rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_gp],
      by rw [hs47_reg_ne rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_sp],
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, execInstrBr, MachineState.getReg_setPC,
           reg_ne_get (show rS11 ≠ rS3 by decide), reg_ne_get (show rS6 ≠ rS3 by decide),
           reg_ne_get (show rS5 ≠ rS3 by decide), reg_ne_get (show rS4 ≠ rS3 by decide),
           reg_eq_get (show rS3 ≠ .x0 by decide), reg_ne_get (show rS8 ≠ rS9 by decide),
           reg_ne_get (show rT4 ≠ rS9 by decide), reg_ne_get (show rS7 ≠ rS9 by decide), hs36_s9,
           show (9#6 : BitVec 6).toNat = 9 by decide, bv64_shr_ofNat pos 9 hpos_64, ← Nat.shiftRight_eq_div_pow]; rfl,
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, execInstrBr, MachineState.getReg_setPC,
           reg_ne_get (show rS11 ≠ rS4 by decide), reg_ne_get (show rS6 ≠ rS4 by decide),
           reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide),
           reg_ne_get (show rS3 ≠ rS9 by decide), reg_ne_get (show rS8 ≠ rS9 by decide),
           reg_ne_get (show rT4 ≠ rS9 by decide), reg_ne_get (show rS7 ≠ rS9 by decide), hs36_s9, sext12_nat 511 (by decide)]
         have h1 := bv64_andi_pow2_sub1 pos 9 hpos_64 (by decide) (by decide)
         simpa [layerLeaf] using h1,
      by simp only [s47, s46, s45, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS5 by decide),
           reg_ne_get (show rS6 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)],
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29,
           execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rS6 by decide),
           reg_eq_get (show rS6 ≠ .x0 by decide), reg_ne_get (show rS5 ≠ rGp by decide),
           reg_ne_get (show rS4 ≠ rGp by decide), reg_ne_get (show rS3 ≠ rGp by decide),
           reg_ne_get (show rS8 ≠ rGp by decide), reg_ne_get (show rT4 ≠ rGp by decide),
           reg_ne_get (show rS7 ≠ rGp by decide), reg_ne_get (show rS9 ≠ rGp by decide),
           reg_ne_get (show rT3 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
           reg_ne_get (show rT1 ≠ rGp by decide), hs28_gp, sext12_nat 1040 (by decide), bv64_add_ofNat GP_BASE 1040 (by decide)],
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, execInstrBr,
           MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS7 by decide), reg_ne_get (show rS6 ≠ rS7 by decide),
           reg_ne_get (show rS5 ≠ rS7 by decide), reg_ne_get (show rS4 ≠ rS7 by decide),
           reg_ne_get (show rS3 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
           reg_ne_get (show rT4 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
           reg_eq_get (show rT4 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rT2 by decide),
           reg_ne_get (show rS9 ≠ rT2 by decide), reg_ne_get (show rS9 ≠ rT1 by decide),
           hs33_t1, hs33_t2, show (60#6 : BitVec 6).toNat = 60 by decide, show (4#6 : BitVec 6).toNat = 4 by decide]
         exact hfi.1,
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, execInstrBr,
           MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS8 by decide), reg_ne_get (show rS6 ≠ rS8 by decide),
           reg_ne_get (show rS5 ≠ rS8 by decide), reg_ne_get (show rS4 ≠ rS8 by decide),
           reg_ne_get (show rS3 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
           reg_eq_get (show rT4 ≠ .x0 by decide), reg_ne_get (show rT4 ≠ rS8 by decide),
           reg_ne_get (show rS8 ≠ rT3 by decide), reg_ne_get (show rS7 ≠ rT3 by decide),
           reg_ne_get (show rT4 ≠ rT3 by decide), reg_ne_get (show rS9 ≠ rT3 by decide),
           reg_ne_get (show rS7 ≠ rT2 by decide), reg_ne_get (show rT4 ≠ rT2 by decide),
           reg_ne_get (show rS9 ≠ rT2 by decide), hs33_t2, hs33_t3,
           show (60#6 : BitVec 6).toNat = 60 by decide, show (4#6 : BitVec 6).toNat = 4 by decide]
         exact hfi.2,
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, execInstrBr, MachineState.getReg_setPC,
           reg_ne_get (show rS11 ≠ rS9 by decide), reg_ne_get (show rS6 ≠ rS9 by decide),
           reg_ne_get (show rS5 ≠ rS9 by decide), reg_ne_get (show rS4 ≠ rS9 by decide),
           reg_ne_get (show rS3 ≠ rS9 by decide), reg_ne_get (show rS8 ≠ rS9 by decide),
           reg_ne_get (show rT4 ≠ rS9 by decide), reg_ne_get (show rS7 ≠ rS9 by decide), hs36_s9]; rfl,
      by simp only [s47, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS11 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 96 (by decide)],
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29,
           execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
           MachineState.getMem_setMem_ne (by decide : 0x2080#64 ≠ 0x2088#64), MachineState.getMem_setMem_eq, hs28_s9],
      by simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30,
           execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_eq, getReg_x0],
      fun a ha => by
        have hne0 : a ≠ 0x2080#64 := fun h => by
          have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
          have := ha.2; dsimp [Outside] at this; omega
        have hne1 : a ≠ 0x2088#64 := fun h => by
          have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
          have := ha.2; dsimp [Outside] at this; omega
        simp only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, s34, s33, s32, s31, s30, s29,
          execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0]
        rw [hs28_agree a ha.1, hs18_out a ha.1]⟩

/-! ### 4. `sign_phase4_tail` (`signPhase4[18..35]`, `0x12b0 + 4*18` -> `0x1340`) -/

set_option maxHeartbeats 600000 in
theorem sign_phase4_tail (tree0 leaf0 : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512)
    (forsRoots : Fin FORS_TREES → Node) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x12b0 + 4 * 18))
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hs3 : s.getReg rS3 = BitVec.ofNat 64 tree0)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 leaf0)
    (hfr : ∀ i : Fin FORS_TREES,
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (forsRoots i) ∧
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (forsRoots i)) :
    RunsP signImage s (hashNode (qForsCompress tree0 leaf0 forsRoots))
      (fun forsRoot s' =>
        s'.pc = BitVec.ofNat 64 (0x1340 + 4 * 0) ∧
        s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
        s'.getReg rS3 = 0#64 ∧
        s'.getMem 0x20A0#64 = nodeLo forsRoot ∧
        s'.getMem 0x20A8#64 = nodeHi forsRoot ∧
        (∀ r, r = rSp ∨ r = rS9 ∨ r = rS11 → s'.getReg r = s.getReg r) ∧
        MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧ Outside 0x20A0 0x20B0 a) s s')
      18 (17 + 3 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hbd : 0x2400 + 8 ≤ MEMORY_BYTES ∧ 0x2408 + 8 ≤ MEMORY_BYTES ∧
      0x24A0 + 8 ≤ MEMORY_BYTES ∧ 0x24A8 + 8 ≤ MEMORY_BYTES ∧
      0x24B0 + 8 ≤ MEMORY_BYTES ∧ 0x24B8 + 8 ≤ MEMORY_BYTES ∧
      0x2400 + 192 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
      0x20A0 + 8 ≤ MEMORY_BYTES ∧ 0x20A8 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show (18 : Nat) = (((((((((((((5 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by decide,
      show 17 + 3 * ORACLE_QUERY_RISCV_CYCLES =
        (((((((((((((5 + 3 * ORACLE_QUERY_RISCV_CYCLES) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega]
  refine RunsP.step_alu codeAt_sign_p4 (k := 18) rfl hpc (by decide) trivial (by decide) rfl ?_
  set s19 := execInstrBr s (.SLLI rT1 rS4 16#6)
  have hs19_pc : s19.pc = BitVec.ofNat 64 (0x12b0 + 4 * 19) := by simp only [s19, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x12b0 18 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
  set s20 := execInstrBr s19 (.ORI rT1 rT1 (imm12 8))
  have hs20_pc : s20.pc = BitVec.ofNat 64 (0x12b0 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x12b0 19 (by decide)]
  have hs20_t1 : s20.getReg rT1 = hdr0 8 0 leaf0 0 := by
    simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      hs4, show (16#6 : BitVec 6).toNat = 16 by decide, sext12_nat 8 (by decide)]
    exact hdr0_forsCompress_eq leaf0 hl0
  have hs20_reg : ∀ r, r ≠ rT1 → s20.getReg r = s.getReg r := fun r hr => by
    simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
  have hs20_mem : ∀ a, s20.getMem a = s.getMem a := fun a => by
    simp only [s20, s19, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs20_gp : s20.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs20_reg rGp (by decide), hgp]
  refine RunsP.step_sd codeAt_sign_p4 (k := 20) (addr := 0x2400) rfl hs20_pc (by decide)
    (by rw [hs20_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]) (by decide) hbd.1 ?_
  set s21 := (s20.setMem 0x2400#64 (s20.getReg rT1)).setPC (s20.pc + 4)
  have hs21_pc : s21.pc = BitVec.ofNat 64 (0x12b0 + 4 * 21) := by simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul 0x12b0 20 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 21) (addr := 0x2408) rfl hs21_pc (by decide)
    (by simp only [s21, MachineState.getReg_setPC, getReg_setMem, hs20_gp, sext12_nat 1032 (by decide), bv64_add_ofNat GP_BASE 1032 (by decide)]) (by decide) hbd.2.1 ?_
  set s22 := (s21.setMem 0x2408#64 (s21.getReg rS3)).setPC (s21.pc + 4)
  have hs22_pc : s22.pc = BitVec.ofNat 64 (0x12b0 + 4 * 22) := by simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul 0x12b0 21 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 22) (addr := 0x24A0) rfl hs22_pc (by decide)
    (by simp only [s22, s21, MachineState.getReg_setPC, getReg_setMem, hs20_gp, sext12_nat 1184 (by decide), bv64_add_ofNat GP_BASE 1184 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s23 := (s22.setMem 0x24A0#64 (s22.getReg rZero)).setPC (s22.pc + 4)
  have hs23_pc : s23.pc = BitVec.ofNat 64 (0x12b0 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x12b0 22 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 23) (addr := 0x24A8) rfl hs23_pc (by decide)
    (by simp only [s23, s22, s21, MachineState.getReg_setPC, getReg_setMem, hs20_gp, sext12_nat 1192 (by decide), bv64_add_ofNat GP_BASE 1192 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s24 := (s23.setMem 0x24A8#64 (s23.getReg rZero)).setPC (s23.pc + 4)
  have hs24_pc : s24.pc = BitVec.ofNat 64 (0x12b0 + 4 * 24) := by simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul 0x12b0 23 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 24) (addr := 0x24B0) rfl hs24_pc (by decide)
    (by simp only [s24, s23, s22, s21, MachineState.getReg_setPC, getReg_setMem, hs20_gp, sext12_nat 1200 (by decide), bv64_add_ofNat GP_BASE 1200 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
  set s25 := (s24.setMem 0x24B0#64 (s24.getReg rZero)).setPC (s24.pc + 4)
  have hs25_pc : s25.pc = BitVec.ofNat 64 (0x12b0 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x12b0 24 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 25) (addr := 0x24B8) rfl hs25_pc (by decide)
    (by simp only [s25, s24, s23, s22, s21, MachineState.getReg_setPC, getReg_setMem, hs20_gp, sext12_nat 1208 (by decide), bv64_add_ofNat GP_BASE 1208 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s26 := (s25.setMem 0x24B8#64 (s25.getReg rZero)).setPC (s25.pc + 4)
  have hs26_pc : s26.pc = BitVec.ofNat 64 (0x12b0 + 4 * 26) := by simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul 0x12b0 25 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 26) rfl hs26_pc (by decide) trivial (by decide) rfl ?_
  set s27 := execInstrBr s26 (.ADDI rT0 rZero (imm12 0))
  have hs27_pc : s27.pc = BitVec.ofNat 64 (0x12b0 + 4 * 27) := by simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul 0x12b0 26 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 27) rfl hs27_pc (by decide) trivial (by decide) rfl ?_
  set s28 := execInstrBr s27 (.ADDI rA0 rGp (imm12 1024))
  have hs28_pc : s28.pc = BitVec.ofNat 64 (0x12b0 + 4 * 28) := by simp only [s28, execInstrBr, hs27_pc, pc_setPC, bv64_add_4_mul 0x12b0 27 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 28) rfl hs28_pc (by decide) trivial (by decide) rfl ?_
  set s29 := execInstrBr s28 (.ADDI rA1 rZero (imm12 192))
  have hs29_pc : s29.pc = BitVec.ofNat 64 (0x12b0 + 4 * 29) := by simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul 0x12b0 28 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 29) rfl hs29_pc (by decide) trivial (by decide) rfl ?_
  set s30 := execInstrBr s29 (.ADDI rA2 rGp (imm12 64))
  have hs30_pc : s30.pc = BitVec.ofNat 64 (0x12b0 + 4 * 30) := by simp only [s30, execInstrBr, hs29_pc, pc_setPC, bv64_add_4_mul 0x12b0 29 (by decide)]
  have hs30_t0 : s30.getReg rT0 = 0#64 := by
    simp only [s30, s29, s28, s27, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA2 ≠ rT0 by decide),
      reg_ne_get (show rA1 ≠ rT0 by decide), reg_ne_get (show rA0 ≠ rT0 by decide),
      reg_eq_get (show rT0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs30_a0 : s30.getReg rA0 = BitVec.ofNat 64 0x2400 := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
      reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs20_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]
  have hs30_a1 : s30.getReg rA1 = BitVec.ofNat 64 192 := by
    simp only [s30, s29, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA2 ≠ rA1 by decide),
      reg_eq_get (show rA1 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 192 (by decide)]
  have hs30_a2 : s30.getReg rA2 = BitVec.ofNat 64 0x2040 := by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
      reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs20_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]
  have hs30_val : hashArgumentsValid s30 = true :=
    hashArgumentsValid_of_nat s30 0x2400 192 0x2040 hs30_a0 hs30_a1 hs30_a2 (by decide) (by decide) (by decide)
      hbd.2.2.2.2.2.2.1 (by decide) hbd.2.2.2.2.2.2.2.1
  have hs30_mem_ne : ∀ a, a ≠ 0x2400#64 → a ≠ 0x2408#64 → a ≠ 0x24A0#64 → a ≠ 0x24A8#64 →
      a ≠ 0x24B0#64 → a ≠ 0x24B8#64 → s30.getMem a = s.getMem a := fun a h1 h2 h3 h4 h5 h6 => by
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne h6, MachineState.getMem_setMem_ne h5,
      MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hs20_mem]
  have hs30_in : hashInput s30 = qForsCompress tree0 leaf0 forsRoots := by
    apply hashInput_qbuf6_fors s30 tree0 leaf0 forsRoots hs30_a0 hs30_a1
    · simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24A8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24A0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2408#64), MachineState.getMem_setMem_eq, hs20_t1]
    · simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24A8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24A0#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, getReg_setMem, hs20_reg rS3 (by decide), hs3]
    · intro i; have hi := i.isLt; dsimp [FORS_TREES] at hi
      rw [hs30_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
          hs30_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))]
      exact hfr i
    · simp only [s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24A8#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s30, s29, s28, s27, s26, s25, s24, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24A8#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A8#64 ≠ 0x24B0#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s30, s29, s28, s27, s26, s25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24B0#64 ≠ 0x24B8#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s30, s29, s28, s27, s26, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, getReg_x0]
  simp only [hashNode, map_eq_bind_pure_comp, Function.comp_def]
  refine RunsP.hash_at codeAt_sign_p4 (k := 30) rfl hs30_pc (by decide) hs30_t0 hs30_val hs30_in fun ans => ?_
  set s31 := writeHash s30 ans
  have hs31_pc : s31.pc = BitVec.ofNat 64 (0x12b0 + 4 * 31) := by rw [pc_writeHash, hs30_pc, bv64_add_4_mul 0x12b0 30 (by decide)]
  have hs31_reg : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s31.getReg r = s.getReg r := fun r h1 h2 h3 h4 h5 => by
    rw [writeHash_getReg]
    simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h1.symm, hs20_reg r h2]
  have hs31_gp : s31.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs31_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
  -- [31..35] (5 steps): copy HOUT -> CUR, s3 = 0 -> `0x1340`
  rw [show (5 : Nat) = ((((0 + 1) + 1) + 1) + 1) + 1 by decide]
  refine RunsP.step_ld codeAt_sign_p4 (k := 31) (addr := 0x2040) rfl hs31_pc (by decide)
    (by rw [hs31_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s32 := (s31.setReg rT1 (s31.getMem 0x2040#64)).setPC (s31.pc + 4)
  have hs32_pc : s32.pc = BitVec.ofNat 64 (0x12b0 + 4 * 32) := by simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul 0x12b0 31 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 32) (addr := 0x20A0) rfl hs32_pc (by decide)
    (by simp only [s32, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rGp by decide), hs31_gp,
          sext12_nat 160 (by decide), bv64_add_ofNat GP_BASE 160 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s33 := (s32.setMem 0x20A0#64 (s32.getReg rT1)).setPC (s32.pc + 4)
  have hs33_pc : s33.pc = BitVec.ofNat 64 (0x12b0 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x12b0 32 (by decide)]
  refine RunsP.step_ld codeAt_sign_p4 (k := 33) (addr := 0x2048) rfl hs33_pc (by decide)
    (by simp only [s33, s32, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs31_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s34 := (s33.setReg rT1 (s33.getMem 0x2048#64)).setPC (s33.pc + 4)
  have hs34_pc : s34.pc = BitVec.ofNat 64 (0x12b0 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x12b0 33 (by decide)]
  refine RunsP.step_sd codeAt_sign_p4 (k := 34) (addr := 0x20A8) rfl hs34_pc (by decide)
    (by simp only [s34, s33, s32, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs31_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2 ?_
  set s35 := (s34.setMem 0x20A8#64 (s34.getReg rT1)).setPC (s34.pc + 4)
  have hs35_pc : s35.pc = BitVec.ofNat 64 (0x12b0 + 4 * 35) := by simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul 0x12b0 34 (by decide)]
  refine RunsP.step_alu codeAt_sign_p4 (k := 35) rfl hs35_pc (by decide) trivial (by decide) rfl ?_
  set s36 := execInstrBr s35 (.ADDI rS3 rZero (imm12 0))
  have hs36_pc : s36.pc = BitVec.ofNat 64 (0x1340 + 4 * 0) := by
    simp only [s36, execInstrBr, hs35_pc, pc_setPC, bv64_add_4_mul 0x12b0 35 (by decide)]
  have hs36_reg_ne : ∀ r, r ≠ rS3 → r ≠ rT1 → s36.getReg r = s31.getReg r := fun r h1 h2 => by
    simp only [s36, s35, s34, s33, s32, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h1.symm, reg_ne_get h2.symm]
  refine RunsP.ret ⟨hs36_pc,
    by rw [hs36_reg_ne rGp (by decide) (by decide), hs31_gp],
    by simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)],
    by simp only [s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
         MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x20A8#64), MachineState.getMem_setMem_eq,
         MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide)]
       rw [writeHash_getMem_0 s30 ans 0x2040 hs30_a2 hbd.2.2.2.2.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans,
    by simp only [s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
         MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
         MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x20A0#64)]
       rw [writeHash_getMem_1 s30 ans 0x2040 hs30_a2 hbd.2.2.2.2.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans,
    fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        rw [hs36_reg_ne _ (by decide) (by decide), hs31_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)],
    fun a ha => by
      have hne_c : a ≠ 0x20A0#64 ∧ a ≠ 0x20A8#64 := ⟨fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
        have := ha.2.2; dsimp [Outside] at this; omega, fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
        have := ha.2.2; dsimp [Outside] at this; omega⟩
      have hne_q6 : ∀ m : Nat, 0x2400 ≤ m → m < 0x2500 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have := ha.2.1; dsimp [Outside] at this; omega
      simp only [s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne_c.2, MachineState.getMem_setMem_ne hne_c.1]
      have hwh := MemAgree.writeHash (P := OutsideScratch) (ans := ans) hs30_a2 hbd.2.2.2.2.2.2.2.1
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
      rw [hwh a ha.1]
      exact hs30_mem_ne a (hne_q6 0x2400 (by decide) (by decide)) (hne_q6 0x2408 (by decide) (by decide))
        (hne_q6 0x24A0 (by decide) (by decide)) (hne_q6 0x24A8 (by decide) (by decide))
        (hne_q6 0x24B0 (by decide) (by decide)) (hne_q6 0x24B8 (by decide) (by decide))⟩

/-! ### 5. `sign_ht_layers_loop` (`signPhase5[0..56]`, 4 layers matching `Spec.signLayersLoop`) -/

def SIGN_HT_LAYER_STEPS : Nat :=
  3 + GW_MAX_STEPS + 1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_STEPS + 12 + (14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + 7
def SIGN_HT_LAYER_CYCS  : Nat :=
  3 + GW_MAX_CYCS + 1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_CYCS + 12 + (14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + 7

set_option maxHeartbeats 1600000 in
theorem sign_ht_layers_loop (sk : SecretKey) (msg : Message)
    (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (gCtr : BitVec 32) :
    ∀ (rem l : Nat) (_hrem : 0 < rem) (_hsum : l + rem = 4)
      (curRoot : Node)
      (wsigs : Fin HT_LAYERS → Fin WOTS_LEN → Node)
      (auths : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
      (wctrs : Fin HT_LAYERS → BitVec 16) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1340 + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg rS3 = BitVec.ofNat 64 l →
      s.getReg rS9 = BitVec.ofNat 64 (pos >>> (9 * l)) →
      s.getReg rS11 = BitVec.ofNat 64 (2112 + 480 * l) →
      s.getMem 0x20A0#64 = nodeLo curRoot →
      s.getMem 0x20A8#64 = nodeHi curRoot →
      s.getMem 0x2080#64 = tailLoOf gCtr wctrs l →
      s.getMem 0x2088#64 = tailHiOf wctrs l →
      SignInputsMem sk msg s →
      (∀ i : Fin HT_LAYERS, i.val < l →
        (∀ j : Fin WOTS_LEN,
          s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val)) = nodeLo (wsigs i j) ∧
          s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val + 8)) = nodeHi (wsigs i j)) ∧
        (∀ h : Fin (layerHp i.val),
          s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val)) = nodeLo (auths i h) ∧
          s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val + 8)) = nodeHi (auths i h))) →
      RunsP signImage s
        (signLayersLoop sk pos rem l curRoot wsigs auths wctrs)
        (fun res s' =>
          match res with
          | none => fetch signImage s' = some (.base .ECALL) ∧ s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 1#64
          | some (root4, wsigs4, auths4, wctrs4) =>
            s'.pc = BitVec.ofNat 64 (0x1424 + 4 * 0) ∧
            s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
            s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
            s'.getReg rS9 = BitVec.ofNat 64 (pos >>> 36) ∧
            s'.getReg rS11 = BitVec.ofNat 64 4032 ∧
            s'.getMem 0x20A0#64 = nodeLo root4 ∧
            s'.getMem 0x20A8#64 = nodeHi root4 ∧
            s'.getMem 0x2080#64 = tailLoOf gCtr wctrs4 4 ∧
            s'.getMem 0x2088#64 = tailHiOf wctrs4 4 ∧
            (∀ i : Fin HT_LAYERS, i.val < 4 →
              (∀ j : Fin WOTS_LEN,
                s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val)) = nodeLo (wsigs4 i j) ∧
                s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val + 8)) = nodeHi (wsigs4 i j)) ∧
              (∀ h : Fin (layerHp i.val),
                s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val)) = nodeLo (auths4 i h) ∧
                s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val + 8)) = nodeHi (auths4 i h))) ∧
            MemAgree (fun a => OutsideSignScratch a ∧ Outside 2112 4032 a ∧ Outside 0x2080 0x20B0 a) s s')
        (rem * SIGN_HT_LAYER_STEPS) (rem * SIGN_HT_LAYER_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro l _ hsum curRoot wsigs auths wctrs s hpc hgp hsp hs3 hs9 hs11 hcur0 hcur1 htl0 htl1 hsin hprev
    have hl4 : l < 4 := by omega
    have hl5 : l < HT_LAYERS := by dsimp [HT_LAYERS]; omega
    have hhp9 : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
    have hpow512 : 2 ^ layerHp l = 512 := by rw [hhp9]; decide
    obtain ⟨hcur_lt, htr_eq, hlf_eq, hnext_pos⟩ := pos_shift_layerTree_leaf pos l hpos hl5
    set tree := layerTree pos l
    set leaf := layerLeaf pos l
    have htr_lt : tree < 2 ^ 64 := by
      rw [← htr_eq, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
    have hlf_lt : leaf < 512 := by rw [← hlf_eq, hhp9]; exact Nat.mod_lt _ (by decide)
    have hspec :
        signLayersLoop sk pos (k + 1) l curRoot wsigs auths wctrs =
        (grindWots l tree leaf curRoot >>= fun gres =>
          match gres with
          | none => pure none
          | some (wctr, d) =>
            xmssLeavesLoop l tree leaf d sk (2 ^ layerHp l) 0 (fun _ => 0) (fun _ => 0) >>= fun lres =>
              merkleReduce (qXmssNode l tree) (layerHp l) 0 lres.1 leaf >>= fun mres =>
                let wsigs' := Function.update wsigs ⟨l, hl5⟩ lres.2
                let wctrs' := Function.update wctrs ⟨l, hl5⟩ wctr
                let auths' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
                  if heq : i = ⟨l, hl5⟩ then heq ▸ mres.2 else auths i
                signLayersLoop sk pos k (l + 1) mres.1 wsigs' auths' wctrs') := by
      conv_lhs => unfold signLayersLoop
      rw [dif_pos hl4]
      simp only [xmssTreeSign, bind_assoc, pure_bind, tree, leaf]
      apply congrArg (Bind.bind (grindWots l (layerTree pos l) (layerLeaf pos l) curRoot))
      funext gres; cases gres with | none => rfl | some p => rfl
    rw [hspec]
    set afterGwS := 1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_STEPS + 12 + (14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + 7 + k * SIGN_HT_LAYER_STEPS
    set afterGwC := 1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_CYCS + 12 + (14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + 7 + k * SIGN_HT_LAYER_CYCS
    have hiterS : SIGN_HT_LAYER_STEPS = 3 + GW_MAX_STEPS + (1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_STEPS + 12 + (14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + 7) := rfl
    have hiterC : SIGN_HT_LAYER_CYCS = 3 + GW_MAX_CYCS + (1 + 9 + 8 + 512 * SIGN_XMSS_LEAF_CYCS + 12 + (14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + 7) := rfl
    have h3_add : ∀ n : Nat, 3 + n = ((n + 1) + 1) + 1 := fun n => by omega
    have hS3 : (k + 1) * SIGN_HT_LAYER_STEPS = 3 + (GW_MAX_STEPS + afterGwS) := by
      rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterS]
      dsimp only [afterGwS]; ac_rfl
    have hC3 : (k + 1) * SIGN_HT_LAYER_CYCS = 3 + (GW_MAX_CYCS + afterGwC) := by
      rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterC]
      dsimp only [afterGwC]; ac_rfl
    rw [hS3, hC3, h3_add (GW_MAX_STEPS + afterGwS), h3_add (GW_MAX_CYCS + afterGwC)]
    -- [0..2]: SRLI s4, s9, 9; ANDI s5, s9, 511; JAL ra, subGrindWots (`0x1830`)
    refine RunsP.step_alu codeAt_sign_p5 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
    set s1 := execInstrBr s (.SRLI rS4 rS9 9#6)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1340 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1340 0 (by decide)]
    refine RunsP.step_alu codeAt_sign_p5 (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
    set s2 := execInstrBr s1 (.ANDI rS5 rS9 (imm12 511))
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1340 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1340 1 (by decide)]
    refine RunsP.step_alu codeAt_sign_p5 (k := 2) rfl hs2_pc (by decide)
      (supported_of_codeAt codeAt_sign_p5 (k := 2) rfl) (by decide) rfl ?_
    set s3_call := execInstrBr s2 (.JAL rRa (imm21 1256))
    have hs3c_pc : s3_call.pc = BitVec.ofNat 64 0x1830 := by
      simp only [s3_call, execInstrBr, pc_setPC, hs2_pc]
      rw [bv64_add_sext21 (0x1340 + 4 * 2) 1256 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs3c_reg : ∀ r, r ≠ rRa → r ≠ rS5 → r ≠ rS4 → s3_call.getReg r = s.getReg r := fun r h1 h2 h3 => by
      simp only [s3_call, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
    have hs3c_mem : ∀ a, s3_call.getMem a = s.getMem a := fun a => by
      simp only [s3_call, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs3c_s4 : s3_call.getReg rS4 = BitVec.ofNat 64 tree := by
      simp only [s3_call, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS4 by decide),
        reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide), hs9,
        show (9#6 : BitVec 6).toNat = 9 by decide, bv64_shr_ofNat (pos >>> (9 * l)) 9 hcur_lt, ← Nat.shiftRight_eq_div_pow]
      rw [← htr_eq, hhp9]
    have hs3c_s5 : s3_call.getReg rS5 = BitVec.ofNat 64 leaf := by
      simp only [s3_call, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS5 by decide),
        reg_eq_get (show rS5 ≠ .x0 by decide), reg_ne_get (show rS4 ≠ rS9 by decide), hs9, sext12_nat 511 (by decide)]
      have h1 := bv64_andi_pow2_sub1 (pos >>> (9 * l)) 9 hcur_lt (by decide) (by decide)
      rw [← hlf_eq, hhp9]; simpa using h1
    have hgw := subGrindWots_runs (retPC := 0x1340 + 4 * 3) (layer := l) (tree := tree) (leaf := leaf)
      (sp0 := MEMORY_BYTES) (root := curRoot)
      codeAt_sign_grindWots codeAt_sign_hash1 codeAt_sign_wotsSum
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) htr_lt
      (by decide) (by dsimp [MEMORY_BYTES]; omega) (le_refl _) hs3c_pc
      (by rw [hs3c_reg rGp (by decide) (by decide) (by decide), hgp])
      (by simp only [s3_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hs2_pc, bv64_add_4_mul 0x1340 2 (by decide)])
      (by rw [hs3c_reg rSp (by decide) (by decide) (by decide), hsp])
      (by rw [hs3c_reg rS3 (by decide) (by decide) (by decide), hs3])
      hs3c_s4 hs3c_s5 (by rw [hs3c_mem, hcur0]) (by rw [hs3c_mem, hcur1])
    refine RunsP.bind hgw ?_
    intro gres s3 hs3_post
    rcases hs3_post with ⟨hs3_pc, hs3_res, hs3_reg, hs3_agree⟩
    cases gres with
    | none =>
      -- BEQ a0, x0, +360 -> `sign_fail_runs` (`3` steps ≤ `afterGwS`)!
      refine RunsP.conseq (s1 := 3) (c1 := 3) ?_ (fun _ _ h => h) (by dsimp [afterGwS]; omega) (by dsimp [afterGwC]; omega)
      rw [show (3 : Nat) = 2 + 1 by decide]
      refine RunsP.step_alu codeAt_sign_p5 (k := 3) rfl hs3_pc (by decide)
        (supported_of_codeAt codeAt_sign_p5 (k := 3) rfl) (by decide) rfl ?_
      refine (sign_fail_runs ?_).conseq_post fun res _ h => by rcases h with ⟨rfl, h⟩; exact h
      simp only [execInstrBr, hs3_res, getReg_x0, beq_self_eq_true, ↓reduceIte, pc_setPC, hs3_pc]
      rw [bv64_add_sext13 (0x1340 + 4 * 3) 360 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    | some p =>
      rcases p with ⟨wctr, d⟩
      rcases hs3_res with ⟨hs3_a0, hs3_a1, hs3_s0, hs3_s1⟩
      set wsigs' := Function.update wsigs ⟨l, hl5⟩
      set wctrs' := Function.update wctrs ⟨l, hl5⟩ wctr
      have hs3_gp : s3.getReg rGp = BitVec.ofNat 64 GP_BASE := by
        rw [hs3_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3c_reg rGp (by decide) (by decide) (by decide), hgp]
      have hs3_sp : s3.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
        rw [hs3_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3c_reg rSp (by decide) (by decide) (by decide), hsp]
      have hs3_s3 : s3.getReg rS3 = BitVec.ofNat 64 l := by
        rw [hs3_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3c_reg rS3 (by decide) (by decide) (by decide), hs3]
      have hs3_s4 : s3.getReg rS4 = BitVec.ofNat 64 tree := by
        rw [hs3_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3c_s4]
      have hs3_s5 : s3.getReg rS5 = BitVec.ofNat 64 leaf := by
        rw [hs3_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3c_s5]
      have hs3_s9 : s3.getReg rS9 = BitVec.ofNat 64 (pos >>> (9 * l)) := by
        rw [hs3_reg rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3c_reg rS9 (by decide) (by decide) (by decide), hs9]
      have hs3_s11 : s3.getReg rS11 = BitVec.ofNat 64 (2112 + 480 * l) := by
        rw [hs3_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs3c_reg rS11 (by decide) (by decide) (by decide), hs11]
      have hs3_out : MemAgree (fun a => OutsideScratch a ∧ Outside (MEMORY_BYTES - 24) MEMORY_BYTES a) s s3 := fun a ha => by
        rw [hs3_agree a ha, hs3c_mem]
      -- `[3]` BEQ not taken -> `[4]`
      set afterTailS := 8 + 512 * SIGN_XMSS_LEAF_STEPS + 12 + (14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + 7 + k * SIGN_HT_LAYER_STEPS
      set afterTailC := 8 + 512 * SIGN_XMSS_LEAF_CYCS + 12 + (14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + 7 + k * SIGN_HT_LAYER_CYCS
      rw [show afterGwS = (9 + afterTailS) + 1 by dsimp [afterGwS, afterTailS]; omega,
          show afterGwC = (9 + afterTailC) + 1 by dsimp [afterGwC, afterTailC]; omega]
      refine RunsP.step_alu codeAt_sign_p5 (k := 3) rfl hs3_pc (by decide)
        (supported_of_codeAt codeAt_sign_p5 (k := 3) rfl) (by decide) rfl ?_
      set s4 := execInstrBr s3 (.BEQ rA0 rZero (imm13 360))
      have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1340 + 4 * 4) := by
        simp only [s4, execInstrBr, hs3_a0, getReg_x0, show (1#64 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs3_pc, bv64_add_4_mul 0x1340 3 (by decide)]
      have hs4_reg : ∀ r, s4.getReg r = s3.getReg r := fun r => by
        simp only [s4, execInstrBr, hs3_a0, getReg_x0, show (1#64 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs4_mem : ∀ a, s4.getMem a = s3.getMem a := fun a => by
        simp only [s4, execInstrBr, hs3_a0, getReg_x0, show (1#64 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      -- Factor out common continuation from `[19]` (`0x1340 + 4*19`) after packing `wctr` into `TAIL`!
      have hfrom19 : ∀ s19 : MachineState,
          s19.pc = BitVec.ofNat 64 (0x1340 + 4 * 19) →
          s19.getReg rGp = BitVec.ofNat 64 GP_BASE →
          s19.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
          s19.getReg rS0 = nodeLo d → s19.getReg rS1 = nodeHi d →
          s19.getReg rS3 = BitVec.ofNat 64 l →
          s19.getReg rS4 = BitVec.ofNat 64 tree →
          s19.getReg rS5 = BitVec.ofNat 64 leaf →
          s19.getReg rS9 = BitVec.ofNat 64 (pos >>> (9 * l)) →
          s19.getReg rS11 = BitVec.ofNat 64 (2112 + 480 * l) →
          s19.getMem 0x2080#64 = tailLoOf gCtr wctrs' (l + 1) →
          s19.getMem 0x2088#64 = tailHiOf wctrs' (l + 1) →
          MemAgree (fun a => OutsideScratch a ∧ Outside 0x2080 0x2090 a ∧ Outside (MEMORY_BYTES - 24) MEMORY_BYTES a) s s19 →
          RunsP signImage s19
            (xmssLeavesLoop l tree leaf d sk (2 ^ layerHp l) 0 (fun _ => 0) (fun _ => 0) >>= fun lres =>
              merkleReduce (qXmssNode l tree) (layerHp l) 0 lres.1 leaf >>= fun mres =>
                let auths' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
                  if heq : i = ⟨l, hl5⟩ then heq ▸ mres.2 else auths i
                signLayersLoop sk pos k (l + 1) mres.1 (wsigs' lres.2) auths' wctrs')
            (fun res s' =>
              match res with
              | none => fetch signImage s' = some (.base .ECALL) ∧ s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 1#64
              | some (root4, wsigs4, auths4, wctrs4) =>
                s'.pc = BitVec.ofNat 64 (0x1424 + 4 * 0) ∧
                s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
                s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
                s'.getReg rS9 = BitVec.ofNat 64 (pos >>> 36) ∧
                s'.getReg rS11 = BitVec.ofNat 64 4032 ∧
                s'.getMem 0x20A0#64 = nodeLo root4 ∧
                s'.getMem 0x20A8#64 = nodeHi root4 ∧
                s'.getMem 0x2080#64 = tailLoOf gCtr wctrs4 4 ∧
                s'.getMem 0x2088#64 = tailHiOf wctrs4 4 ∧
                (∀ i : Fin HT_LAYERS, i.val < 4 →
                  (∀ j : Fin WOTS_LEN,
                    s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val)) = nodeLo (wsigs4 i j) ∧
                    s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val + 8)) = nodeHi (wsigs4 i j)) ∧
                  (∀ h : Fin (layerHp i.val),
                    s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val)) = nodeLo (auths4 i h) ∧
                    s'.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val + 8)) = nodeHi (auths4 i h))) ∧
                MemAgree (fun a => OutsideSignScratch a ∧ Outside 2112 4032 a ∧ Outside 0x2080 0x20B0 a) s s')
            afterTailS afterTailC := by
        intro s19 hs19_pc hs19_gp hs19_sp hs19_s0 hs19_s1 hs19_s3 hs19_s4 hs19_s5 hs19_s9 hs19_s11 hs19_tlo hs19_thi hs19_out
        -- [19..26] (8 steps): s7=s0, s8=s1, push s5, s9, s11, s5=0, s10=0x10000
        set remL_S := 12 + ((14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + (7 + k * SIGN_HT_LAYER_STEPS))
        set remL_C := 12 + ((14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + (7 + k * SIGN_HT_LAYER_CYCS))
        rw [show afterTailS = (((((((((512 * SIGN_XMSS_LEAF_STEPS + remL_S) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
              dsimp [afterTailS, remL_S]; omega,
            show afterTailC = (((((((((512 * SIGN_XMSS_LEAF_CYCS + remL_C) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
              dsimp [afterTailC, remL_C]; omega]
        refine RunsP.step_alu codeAt_sign_p5 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
        set s20 := execInstrBr s19 (.ADDI rS7 rS0 (imm12 0))
        have hs20_pc : s20.pc = BitVec.ofNat 64 (0x1340 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x1340 19 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
        set s21 := execInstrBr s20 (.ADDI rS8 rS1 (imm12 0))
        have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1340 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x1340 20 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 21) rfl hs21_pc (by decide) trivial (by decide) rfl ?_
        set s22 := execInstrBr s21 (.ADDI rSp rSp (imm12 (-24)))
        have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1340 + 4 * 22) := by simp only [s22, execInstrBr, hs21_pc, pc_setPC, bv64_add_4_mul 0x1340 21 (by decide)]
        have hs22_sp : s22.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) := by
          simp only [s22, s21, s20, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide),
            reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide), hs19_sp]
          rw [bv64_add_sext12 MEMORY_BYTES (-24) (by dsimp [MEMORY_BYTES]; omega) (by omega) (by omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)]; rfl
        refine RunsP.step_sd codeAt_sign_p5 (k := 22) (addr := MEMORY_BYTES - 24) rfl hs22_pc (by decide)
          (by rw [hs22_sp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s23 := (s22.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) (s22.getReg rS5)).setPC (s22.pc + 4)
        have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1340 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x1340 22 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 23) (addr := MEMORY_BYTES - 16) rfl hs23_pc (by decide)
          (by simp only [s23, MachineState.getReg_setPC, getReg_setMem, hs22_sp, sext12_nat 8 (by decide),
                bv64_add_ofNat (MEMORY_BYTES - 24) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s24 := (s23.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) (s23.getReg rS9)).setPC (s23.pc + 4)
        have hs24_pc : s24.pc = BitVec.ofNat 64 (0x1340 + 4 * 24) := by simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul 0x1340 23 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 24) (addr := MEMORY_BYTES - 8) rfl hs24_pc (by decide)
          (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_sp, sext12_nat 16 (by decide),
                bv64_add_ofNat (MEMORY_BYTES - 24) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s25 := (s24.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) (s24.getReg rS11)).setPC (s24.pc + 4)
        have hs25_pc : s25.pc = BitVec.ofNat 64 (0x1340 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x1340 24 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 25) rfl hs25_pc (by decide) trivial (by decide) rfl ?_
        set s26 := execInstrBr s25 (.ADDI rS5 rZero (imm12 0))
        have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1340 + 4 * 26) := by simp only [s26, execInstrBr, hs25_pc, pc_setPC, bv64_add_4_mul 0x1340 25 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 26) rfl hs26_pc (by decide) trivial (by decide) rfl ?_
        set s27 := execInstrBr s26 (.LUI rS10 16#20)
        have hs27_pc : s27.pc = BitVec.ofNat 64 (0x1340 + 4 * 27) := by simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul 0x1340 26 (by decide)]
        have hs27_reg : ∀ r, r ≠ rS10 → r ≠ rS5 → r ≠ rSp → r ≠ rS8 → r ≠ rS7 → s27.getReg r = s19.getReg r := fun r h1 h2 h3 h4 h5 => by
          simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm, reg_ne_get h4.symm, reg_ne_get h5.symm]
        have hs27_out : MemAgree (fun a => Outside (MEMORY_BYTES - 24) MEMORY_BYTES a) s19 s27 := fun a ha => by
          have hne : ∀ d' : Nat, 0 < d' → d' ≤ 24 → a ≠ BitVec.ofNat 64 (MEMORY_BYTES - d') := fun d' hd0 hd' he => by
            have h1 := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)] at h1
            dsimp [Outside, MEMORY_BYTES] at ha h1; omega
          simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (hne 8 (by decide) (by decide)),
            MachineState.getMem_setMem_ne (hne 16 (by decide) (by decide)),
            MachineState.getMem_setMem_ne (hne 24 (by decide) (by decide))]
        have hne_stk24_8 : BitVec.ofNat 64 (MEMORY_BYTES - 24) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) :=
          bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
        have hne_stk24_16 : BitVec.ofNat 64 (MEMORY_BYTES - 24) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 16) :=
          bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
        have hne_stk16_8 : BitVec.ofNat 64 (MEMORY_BYTES - 16) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) :=
          bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
        have hxl := sign_xmss_leaves_loop sk msg l tree leaf hl4 htr_lt hlf_lt d (BitVec.ofNat 64 (pos >>> (9 * l)))
          (2 ^ layerHp l) 0 (by omega) (by omega) (fun _ => 0) (fun _ => 0) s27 hs27_pc
          (by rw [hs27_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hs19_gp])
          (by simp only [s27, s26, s25, s24, s23, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                reg_ne_get (show rS10 ≠ rSp by decide), reg_ne_get (show rS5 ≠ rSp by decide), hs22_sp])
          (by rw [hs27_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide), hs19_s3])
          (by rw [hs27_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide), hs19_s4])
          (by simp only [s27, s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS10 ≠ rS5 by decide),
                reg_eq_get (show rS5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
          (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                reg_ne_get (show rS10 ≠ rS7 by decide), reg_ne_get (show rS5 ≠ rS7 by decide),
                reg_ne_get (show rSp ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
                reg_eq_get (show rS7 ≠ .x0 by decide), hs19_s0, sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                reg_ne_get (show rS10 ≠ rS8 by decide), reg_ne_get (show rS5 ≠ rS8 by decide),
                reg_ne_get (show rSp ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
                reg_ne_get (show rS7 ≠ rS1 by decide), hs19_s1, sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [s27, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS10 ≠ .x0 by decide),
                lui_val 16 (by decide)])
          (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                MachineState.getMem_setMem_ne hne_stk24_8, MachineState.getMem_setMem_ne hne_stk24_16,
                MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS5 by decide),
                reg_ne_get (show rS8 ≠ rS5 by decide), reg_ne_get (show rS7 ≠ rS5 by decide), hs19_s5])
          (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                MachineState.getMem_setMem_ne hne_stk16_8,
                MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rSp ≠ rS9 by decide),
                reg_ne_get (show rS8 ≠ rS9 by decide), reg_ne_get (show rS7 ≠ rS9 by decide), hs19_s9])
          (by simp only [s27, s26, s25, s24, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rSp ≠ rS11 by decide),
                reg_ne_get (show rS8 ≠ rS11 by decide), reg_ne_get (show rS7 ≠ rS11 by decide), hs19_s11])
          (hsin.of_memAgree (hs19_out.trans (hs27_out.mono fun _ ha => ha.2.2)) fun a ha =>
            ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩)
          (fun i hi => absurd hi (Nat.not_lt_zero i.val))
          (fun h => absurd h (Nat.not_lt_zero leaf))
        refine RunsP.bind (hxl.conseq (fun _ _ h => h) (by rw [hpow512]) (by rw [hpow512])) ?_
        intro lres s38 hs38
        rcases hs38 with ⟨hs38_pc, hs38_gp, hs38_sp, hs38_s3, hs38_s4, hs38_st0, hs38_st1, hs38_st2, hs38_leaves, hs38_wsig, hs38_agree⟩
        -- [38..49] (12 steps): pop s5, s9, s11, sp+=24, setup subMerkleReduce -> JAL `0x175c`
        have h12_add : ∀ n : Nat, 12 + n = (((((((((((n + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := fun n => by omega
        dsimp only [remL_S, remL_C]
        rw [h12_add ((14 + 19 * 9 + 20 * (2 ^ 9 - 1)) + (7 + k * SIGN_HT_LAYER_STEPS)),
            h12_add ((14 + 19 * 9 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 9 - 1)) + (7 + k * SIGN_HT_LAYER_CYCS))]
        refine RunsP.step_ld codeAt_sign_p5 (k := 38) (addr := MEMORY_BYTES - 24) rfl hs38_pc (by decide)
          (by rw [hs38_sp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s39 := (s38.setReg rS5 (s38.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)))).setPC (s38.pc + 4)
        have hs39_pc : s39.pc = BitVec.ofNat 64 (0x1340 + 4 * 39) := by simp only [s39, hs38_pc, pc_setPC, bv64_add_4_mul 0x1340 38 (by decide)]
        refine RunsP.step_ld codeAt_sign_p5 (k := 39) (addr := MEMORY_BYTES - 16) rfl hs39_pc (by decide)
          (by simp only [s39, MachineState.getReg_setPC, reg_ne_get (show rS5 ≠ rSp by decide), hs38_sp,
                sext12_nat 8 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s40 := (s39.setReg rS9 (s39.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)))).setPC (s39.pc + 4)
        have hs40_pc : s40.pc = BitVec.ofNat 64 (0x1340 + 4 * 40) := by simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul 0x1340 39 (by decide)]
        refine RunsP.step_ld codeAt_sign_p5 (k := 40) (addr := MEMORY_BYTES - 8) rfl hs40_pc (by decide)
          (by simp only [s40, s39, MachineState.getReg_setPC, reg_ne_get (show rS9 ≠ rSp by decide),
                reg_ne_get (show rS5 ≠ rSp by decide), hs38_sp, sext12_nat 16 (by decide),
                bv64_add_ofNat (MEMORY_BYTES - 24) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s41 := (s40.setReg rS11 (s40.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)))).setPC (s40.pc + 4)
        have hs41_pc : s41.pc = BitVec.ofNat 64 (0x1340 + 4 * 41) := by simp only [s41, hs40_pc, pc_setPC, bv64_add_4_mul 0x1340 40 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 41) rfl hs41_pc (by decide) trivial (by decide) rfl ?_
        set s42 := execInstrBr s41 (.ADDI rSp rSp (imm12 24))
        have hs42_pc : s42.pc = BitVec.ofNat 64 (0x1340 + 4 * 42) := by simp only [s42, execInstrBr, hs41_pc, pc_setPC, bv64_add_4_mul 0x1340 41 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
        set s43 := execInstrBr s42 (.SLLI rA3 rS3 8#6)
        have hs43_pc : s43.pc = BitVec.ofNat 64 (0x1340 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x1340 42 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 43) rfl hs43_pc (by decide) trivial (by decide) rfl ?_
        set s44 := execInstrBr s43 (.ORI rA3 rA3 (imm12 11))
        have hs44_pc : s44.pc = BitVec.ofNat 64 (0x1340 + 4 * 44) := by simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul 0x1340 43 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 44) rfl hs44_pc (by decide) trivial (by decide) rfl ?_
        set s45 := execInstrBr s44 (.ADDI rA4 rS4 (imm12 0))
        have hs45_pc : s45.pc = BitVec.ofNat 64 (0x1340 + 4 * 45) := by simp only [s45, execInstrBr, hs44_pc, pc_setPC, bv64_add_4_mul 0x1340 44 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 45) rfl hs45_pc (by decide) trivial (by decide) rfl ?_
        set s46 := execInstrBr s45 (.ADDI rA5 rZero (imm12 9))
        have hs46_pc : s46.pc = BitVec.ofNat 64 (0x1340 + 4 * 46) := by simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul 0x1340 45 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 46) rfl hs46_pc (by decide) trivial (by decide) rfl ?_
        set s47 := execInstrBr s46 (.ADDI rA6 rS5 (imm12 0))
        have hs47_pc : s47.pc = BitVec.ofNat 64 (0x1340 + 4 * 47) := by simp only [s47, execInstrBr, hs46_pc, pc_setPC, bv64_add_4_mul 0x1340 46 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 47) rfl hs47_pc (by decide) trivial (by decide) rfl ?_
        set s48 := execInstrBr s47 (.ADDI rA7 rZero (imm12 16))
        have hs48_pc : s48.pc = BitVec.ofNat 64 (0x1340 + 4 * 48) := by simp only [s48, execInstrBr, hs47_pc, pc_setPC, bv64_add_4_mul 0x1340 47 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 48) rfl hs48_pc (by decide) trivial (by decide) rfl ?_
        set s49 := execInstrBr s48 (.ADDI rS2 rS11 (imm12 336))
        have hs49_pc : s49.pc = BitVec.ofNat 64 (0x1340 + 4 * 49) := by simp only [s49, execInstrBr, hs48_pc, pc_setPC, bv64_add_4_mul 0x1340 48 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 49) rfl hs49_pc (by decide)
          (supported_of_codeAt codeAt_sign_p5 (k := 49) rfl) (by decide) rfl ?_
        set s50_call := execInstrBr s49 (.JAL rRa (imm21 856))
        have hs50c_pc : s50_call.pc = BitVec.ofNat 64 0x175c := by
          simp only [s50_call, execInstrBr, pc_setPC, hs49_pc]
          rw [bv64_add_sext21 (0x1340 + 4 * 49) 856 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs50c_reg : ∀ r, r ≠ rRa → r ≠ rS2 → r ≠ rA7 → r ≠ rA6 → r ≠ rA5 → r ≠ rA4 → r ≠ rA3 →
            r ≠ rSp → r ≠ rS11 → r ≠ rS9 → r ≠ rS5 → s50_call.getReg r = s38.getReg r :=
          fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
            simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm,
              reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm,
              reg_ne_get h8.symm, reg_ne_get h9.symm, reg_ne_get h10.symm, reg_ne_get h11.symm]
        have hs50c_mem : ∀ a, s50_call.getMem a = s38.getMem a := fun a => by
          simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hs50c_sp : s50_call.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
          simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rSp by decide), reg_ne_get (show rS2 ≠ rSp by decide),
            reg_ne_get (show rA7 ≠ rSp by decide), reg_ne_get (show rA6 ≠ rSp by decide),
            reg_ne_get (show rA5 ≠ rSp by decide), reg_ne_get (show rA4 ≠ rSp by decide),
            reg_ne_get (show rA3 ≠ rSp by decide), reg_eq_get (show rSp ≠ .x0 by decide),
            reg_ne_get (show rS11 ≠ rSp by decide), reg_ne_get (show rS9 ≠ rSp by decide),
            reg_ne_get (show rS5 ≠ rSp by decide), hs38_sp, sext12_nat 24 (by decide),
            bv64_add_ofNat (MEMORY_BYTES - 24) 24 (by dsimp [MEMORY_BYTES]; omega)]; rfl
        have hmr := subMerkleReduce_runs (retPC := 0x1340 + 4 * 50) (tree := tree) (H := layerHp l)
          (target := leaf) (hShift := 16) (authPtr := 2112 + 480 * l + 336)
          (baseHdr := (BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 11) (nodes := lres.1)
          codeAt_sign_merkleReduce (by decide) (by omega) (by omega) htr_lt (by omega)
          (by decide) (by decide) (by decide) (by omega)
          (Or.inr fun j hj => ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                                 by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                                ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                                 by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                                by dsimp [MEMORY_BYTES]; omega⟩)
          (qXmssNode_hdr_or_bridge l tree (by omega) htr_lt) hs50c_pc
          (by rw [hs50c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs38_gp])
          (by simp only [s50_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
                hs49_pc, bv64_add_4_mul 0x1340 49 (by decide)])
          (by simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
                MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rS2 ≠ rA3 by decide),
                reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
                reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
                reg_eq_get (show rA3 ≠ .x0 by decide), reg_ne_get (show rSp ≠ rS3 by decide),
                reg_ne_get (show rS11 ≠ rS3 by decide), reg_ne_get (show rS9 ≠ rS3 by decide),
                reg_ne_get (show rS5 ≠ rS3 by decide), hs38_s3, show (8#6 : BitVec 6).toNat = 8 by decide, sext12_nat 11 (by decide)])
          (by simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
                MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rS2 ≠ rA4 by decide),
                reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
                reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
                reg_ne_get (show rA3 ≠ rS4 by decide), reg_ne_get (show rSp ≠ rS4 by decide),
                reg_ne_get (show rS11 ≠ rS4 by decide), reg_ne_get (show rS9 ≠ rS4 by decide),
                reg_ne_get (show rS5 ≠ rS4 by decide), hs38_s4, sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [s50_call, s49, s48, s47, s46, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rS2 ≠ rA5 by decide),
                reg_ne_get (show rA7 ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
                reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 9 (by decide), hhp9])
          (by simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
                MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
                reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
                reg_ne_get (show rA5 ≠ rS5 by decide), reg_ne_get (show rA4 ≠ rS5 by decide),
                reg_ne_get (show rA3 ≠ rS5 by decide), reg_ne_get (show rSp ≠ rS5 by decide),
                reg_ne_get (show rS11 ≠ rS5 by decide), reg_ne_get (show rS9 ≠ rS5 by decide),
                reg_eq_get (show rS5 ≠ .x0 by decide), hs38_st0, sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [s50_call, s49, s48, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA7 by decide), reg_ne_get (show rS2 ≠ rA7 by decide),
                reg_eq_get (show rA7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 16 (by decide)])
          (by simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, execInstrBr,
                MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
                reg_ne_get (show rA7 ≠ rS11 by decide), reg_ne_get (show rA6 ≠ rS11 by decide),
                reg_ne_get (show rA5 ≠ rS11 by decide), reg_ne_get (show rA4 ≠ rS11 by decide),
                reg_ne_get (show rA3 ≠ rS11 by decide), reg_ne_get (show rSp ≠ rS11 by decide),
                reg_eq_get (show rS11 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
                hs38_st2, sext12_nat 336 (by decide), bv64_add_ofNat (2112 + 480 * l) 336 (by omega)])
          (fun i => by rw [hs50c_mem, hs50c_mem]; exact hs38_leaves i)
        refine RunsP.bind (hmr.conseq (fun _ _ h => h) (by rw [hhp9]) (by rw [hhp9])) ?_
        intro mres s50 hs50
        rcases hs50 with ⟨hs50_pc, hs50_s0, hs50_s1, hs50_s2, hs50_auth, hs50_reg, hs50_agree⟩
        have hs50_gp : s50.getReg rGp = BitVec.ofNat 64 GP_BASE := by
          rw [hs50_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs50c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs38_gp]
        have hs50_sp : s50.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
          rw [hs50_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs50c_sp]
        have hs50_s3 : s50.getReg rS3 = BitVec.ofNat 64 l := by
          rw [hs50_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs50c_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs38_s3]
        have hs50_s4 : s50.getReg rS4 = BitVec.ofNat 64 tree := by
          rw [hs50_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs50c_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs38_s4]
        have hs50_s2_eq : s50.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * (l + 1)) := by
          rw [hs50_s2, if_neg (by omega), hhp9]; exact congrArg (BitVec.ofNat 64) (by omega)
        -- [50..56] (7 steps): s11=s2, CUR=root, s9=s4, s3+=1, BNE 4
        rw [show 7 + k * SIGN_HT_LAYER_STEPS = (((((((k * SIGN_HT_LAYER_STEPS) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            show 7 + k * SIGN_HT_LAYER_CYCS = (((((((k * SIGN_HT_LAYER_CYCS) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
        refine RunsP.step_alu codeAt_sign_p5 (k := 50) rfl hs50_pc (by decide) trivial (by decide) rfl ?_
        set s51 := execInstrBr s50 (.ADDI rS11 rS2 (imm12 0))
        have hs51_pc : s51.pc = BitVec.ofNat 64 (0x1340 + 4 * 51) := by simp only [s51, execInstrBr, hs50_pc, pc_setPC, bv64_add_4_mul 0x1340 50 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 51) (addr := 0x20A0) rfl hs51_pc (by decide)
          (by simp only [s51, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rGp by decide),
                hs50_gp, sext12_nat 160 (by decide), bv64_add_ofNat GP_BASE 160 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s52 := (s51.setMem 0x20A0#64 (s51.getReg rS0)).setPC (s51.pc + 4)
        have hs52_pc : s52.pc = BitVec.ofNat 64 (0x1340 + 4 * 52) := by simp only [s52, hs51_pc, pc_setPC, bv64_add_4_mul 0x1340 51 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 52) (addr := 0x20A8) rfl hs52_pc (by decide)
          (by simp only [s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rGp by decide),
                hs50_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s53 := (s52.setMem 0x20A8#64 (s52.getReg rS1)).setPC (s52.pc + 4)
        have hs53_pc : s53.pc = BitVec.ofNat 64 (0x1340 + 4 * 53) := by simp only [s53, hs52_pc, pc_setPC, bv64_add_4_mul 0x1340 52 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 53) rfl hs53_pc (by decide) trivial (by decide) rfl ?_
        set s54 := execInstrBr s53 (.ADDI rS9 rS4 (imm12 0))
        have hs54_pc : s54.pc = BitVec.ofNat 64 (0x1340 + 4 * 54) := by simp only [s54, execInstrBr, hs53_pc, pc_setPC, bv64_add_4_mul 0x1340 53 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 54) rfl hs54_pc (by decide) trivial (by decide) rfl ?_
        set s55 := execInstrBr s54 (.ADDI rS3 rS3 (imm12 1))
        have hs55_pc : s55.pc = BitVec.ofNat 64 (0x1340 + 4 * 55) := by simp only [s55, execInstrBr, hs54_pc, pc_setPC, bv64_add_4_mul 0x1340 54 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 55) rfl hs55_pc (by decide) trivial (by decide) rfl ?_
        set s56 := execInstrBr s55 (.ADDI rT1 rZero (imm12 4))
        have hs56_pc : s56.pc = BitVec.ofNat 64 (0x1340 + 4 * 56) := by simp only [s56, execInstrBr, hs55_pc, pc_setPC, bv64_add_4_mul 0x1340 55 (by decide)]
        have hs56_s3 : s56.getReg rS3 = BitVec.ofNat 64 (l + 1) := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rS3 by decide), reg_eq_get (show rS3 ≠ .x0 by decide),
            reg_ne_get (show rS9 ≠ rS3 by decide), reg_ne_get (show rS11 ≠ rS3 by decide),
            hs50_s3, sext12_nat 1 (by decide), bv64_add_ofNat l 1 (by omega)]
        have hs56_t1 : s56.getReg rT1 = BitVec.ofNat 64 4 := by
          simp only [s56, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 4 (by decide)]
        have hs56_s9 : s56.getReg rS9 = BitVec.ofNat 64 (pos >>> (9 * (l + 1))) := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rS9 by decide), reg_ne_get (show rS3 ≠ rS9 by decide),
            reg_eq_get (show rS9 ≠ .x0 by decide), reg_ne_get (show rS11 ≠ rS4 by decide),
            hs50_s4, sext12_nat 0 (by decide), BitVec.add_zero]
          rw [← htr_eq, hnext_pos hl4]
        have hs56_s11 : s56.getReg rS11 = BitVec.ofNat 64 (2112 + 480 * (l + 1)) := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rS11 by decide), reg_ne_get (show rS3 ≠ rS11 by decide),
            reg_ne_get (show rS9 ≠ rS11 by decide), reg_eq_get (show rS11 ≠ .x0 by decide),
            hs50_s2_eq, sext12_nat 0 (by decide), BitVec.add_zero]
        have hs56_gp : s56.getReg rGp = BitVec.ofNat 64 GP_BASE := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rGp by decide), reg_ne_get (show rS3 ≠ rGp by decide),
            reg_ne_get (show rS9 ≠ rGp by decide), reg_ne_get (show rS11 ≠ rGp by decide), hs50_gp]
        have hs56_sp : s56.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rSp by decide), reg_ne_get (show rS3 ≠ rSp by decide),
            reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rS11 ≠ rSp by decide), hs50_sp]
        have hs56_mem_ne : ∀ a, a ≠ 0x20A0#64 → a ≠ 0x20A8#64 → s56.getMem a = s50.getMem a := fun a h1 h2 => by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
        have hs56_out19 : MemAgree (fun a => OutsideSignScratch a ∧ Outside (2112 + 480 * l) (2112 + 480 * (l + 1)) a ∧ Outside 0x20A0 0x20B0 a) s19 s56 := fun a ha => by
          have hne_c : a ≠ 0x20A0#64 ∧ a ≠ 0x20A8#64 := ⟨fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
            have h2 := ha.2.2; dsimp [Outside] at h2; omega, fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
            have h2 := ha.2.2; dsimp [Outside] at h2; omega⟩
          have h_out38 : Outside (2112 + 480 * l) (2112 + 480 * l + 336) a.toNat :=
            outside_sub ha.2.1 (Nat.le_refl _) (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _)
          have h_out50 : Outside (2112 + 480 * l + 336) (2112 + 480 * l + 336 + 16 * layerHp l) a.toNat := by
            rw [hhp9]
            exact outside_sub ha.2.1 (Nat.le_add_right _ _) (ht_layer_hi_eq l)
          have h_out27 : Outside (MEMORY_BYTES - 24) MEMORY_BYTES a.toNat :=
            outside_sub ha.1.2.2.2 (by decide) (Nat.le_refl _)
          rw [hs56_mem_ne a hne_c.1 hne_c.2,
              hs50_agree a ⟨⟨ha.1.1, ha.1.2.2.1⟩, Or.inr h_out50⟩,
              hs50c_mem, hs38_agree a ⟨ha.1, h_out38⟩,
              hs27_out a h_out27]
        have hs56_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside 2112 4032 a ∧ Outside 0x2080 0x20B0 a) s s56 := fun a ha => by
          have h_hi : 2112 + 480 * (l + 1) ≤ 4032 :=
            Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 480 hl4) 2112) (by decide)
          rw [hs56_out19 a ⟨ha.1, outside_sub ha.2.1 (Nat.le_add_right _ _) h_hi, outside_sub ha.2.2 (by decide) (Nat.le_refl _)⟩,
              hs19_out a ⟨ha.1.1, outside_sub ha.2.2 (Nat.le_refl _) (by decide), outside_sub ha.1.2.2.2 (by decide) (Nat.le_refl _)⟩]
        have hs56_cur0 : s56.getMem 0x20A0#64 = nodeLo mres.1 := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x20A8#64), MachineState.getMem_setMem_eq,
            MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS0 by decide), hs50_s0]
        have hs56_cur1 : s56.getMem 0x20A8#64 = nodeHi mres.1 := by
          simp only [s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rS1 by decide), hs50_s1]
        have h_hi4032 : 2112 + 480 * (l + 1) ≤ 4032 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 480 hl4) 2112) (by decide)
        have hs56_tlo : s56.getMem 0x2080#64 = tailLoOf gCtr wctrs' (l + 1) := by
          rw [hs56_out19 0x2080#64 ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide,
                by dsimp [Outside, MERKLE_BUF_BASE]; decide, by dsimp [Outside, MEMORY_BYTES]; decide⟩,
              Or.inr (Nat.le_trans h_hi4032 (by decide)), by dsimp [Outside]; decide⟩, hs19_tlo]
        have hs56_thi : s56.getMem 0x2088#64 = tailHiOf wctrs' (l + 1) := by
          rw [hs56_out19 0x2088#64 ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide,
                by dsimp [Outside, MERKLE_BUF_BASE]; decide, by dsimp [Outside, MEMORY_BYTES]; decide⟩,
              Or.inr (Nat.le_trans h_hi4032 (by decide)), by dsimp [Outside]; decide⟩, hs19_thi]
        set auths' : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
          if heq : i = ⟨l, hl5⟩ then heq ▸ mres.2 else auths i
        have hprev_next : ∀ i : Fin HT_LAYERS, i.val < l + 1 →
            (∀ j : Fin WOTS_LEN,
              s56.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val)) = nodeLo (wsigs' lres.2 i j) ∧
              s56.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val + 8)) = nodeHi (wsigs' lres.2 i j)) ∧
            (∀ h : Fin (layerHp i.val),
              s56.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val)) = nodeLo (auths' i h) ∧
              s56.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val + 8)) = nodeHi (auths' i h)) := by
          intro i hi
          by_cases heq : i.val = l
          · have hf : i = ⟨l, hl5⟩ := Fin.ext heq; subst hf
            simp only [wsigs', Function.update_self, auths', dite_true]
            constructor
            · intro j; have hj := j.isLt; dsimp [WOTS_LEN] at hj
              have hkeep : ∀ m : Nat, 2112 + 480 * l ≤ m → m < 2112 + 480 * l + 336 →
                  s56.getMem (BitVec.ofNat 64 m) = s38.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
                rw [hs56_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
                    hs50_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                     exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                                            Or.inr (by dsimp [Outside]; omega)⟩), hs50c_mem]
              rw [hkeep _ (by omega) (by omega), hkeep _ (by omega) (by omega)]
              exact hs38_wsig j
            · intro h; have hh : h.val < 9 := by rw [← hhp9]; exact h.isLt
              rw [hs56_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
                  hs56_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))]
              exact hs50_auth (by omega) h
          · have hne : i ≠ ⟨l, hl5⟩ := fun h => heq (congrArg Fin.val h)
            simp only [wsigs', Function.update_of_ne hne, auths', dif_neg hne]
            have hilt : i.val < l := by omega
            have hpres : ∀ m : Nat, m < 2112 + 480 * l → s56.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m hm => by
              rw [hs56_out19 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                   exact ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩),
                  hs19_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                 exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩)]
            constructor
            · intro j; have hj := j.isLt; dsimp [WOTS_LEN] at hj
              rw [hpres _ (by omega), hpres _ (by omega)]; exact (hprev i hilt).1 j
            · intro h
              have hhp_i : layerHp i.val = 9 := by unfold layerHp; rw [if_neg (by omega)]
              have hh : h.val < 9 := by rw [← hhp_i]; exact h.isLt
              rw [hpres _ (by omega), hpres _ (by omega)]; exact (hprev i hilt).2 h
        refine RunsP.step_alu codeAt_sign_p5 (k := 56) rfl hs56_pc (by decide)
          (supported_of_codeAt codeAt_sign_p5 (k := 56) rfl) (by decide) rfl ?_
        set s57 := execInstrBr s56 (.BNE rS3 rT1 (imm13 (-224)))
        cases k with
        | zero =>
          have hl4_eq : l + 1 = 4 := by omega
          have hbne : (BitVec.ofNat 64 (l + 1) != BitVec.ofNat 64 4) = false := by rw [hl4_eq]; decide
          have hs57_pc : s57.pc = BitVec.ofNat 64 (0x1424 + 4 * 0) := by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, Bool.false_eq_true, ↓reduceIte,
              pc_setPC, hs56_pc, bv64_add_4_mul 0x1340 56 (by decide)]
          have hs57_reg : ∀ r, s57.getReg r = s56.getReg r := fun r => by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
          have hs57_mem : ∀ a, s57.getMem a = s56.getMem a := fun a => by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
          simp only [signLayersLoop, Nat.zero_mul]
          refine RunsP.ret ⟨hs57_pc, by rw [hs57_reg, hs56_gp], by rw [hs57_reg, hs56_sp],
            by rw [hs57_reg, hs56_s9, hl4_eq], by rw [hs57_reg, hs56_s11, hl4_eq],
            by rw [hs57_mem, hs56_cur0], by rw [hs57_mem, hs56_cur1],
            by rw [hs57_mem, hs56_tlo, hl4_eq], by rw [hs57_mem, hs56_thi, hl4_eq],
            fun i hi => by
              have hpn := hprev_next i (by omega)
              exact ⟨fun j => by rw [hs57_mem, hs57_mem]; exact hpn.1 j,
                     fun h => by rw [hs57_mem, hs57_mem]; exact hpn.2 h⟩,
            fun a ha => (hs57_mem a).trans (hs56_out a ha)⟩
        | succ k' =>
          have hbne : (BitVec.ofNat 64 (l + 1) != BitVec.ofNat 64 4) = true := by
            rw [bv64_bne_iff (l + 1) 4 (by omega) (by decide)]; simp; omega
          have hs57_pc : s57.pc = BitVec.ofNat 64 (0x1340 + 4 * 0) := by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, ↓reduceIte, pc_setPC, hs56_pc]
            rw [bv64_add_sext13 (0x1340 + 4 * 56) (-224) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
          have hs57_reg : ∀ r, s57.getReg r = s56.getReg r := fun r => by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
          have hs57_mem : ∀ a, s57.getMem a = s56.getMem a := fun a => by
            simp only [s57, execInstrBr, hs56_s3, hs56_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
          have hs57_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside 2112 4032 a ∧ Outside 0x2080 0x20B0 a) s s57 :=
            fun a ha => (hs57_mem a).trans (hs56_out a ha)
          have hrec := ih (l + 1) (Nat.succ_pos k') (by omega) mres.1 (wsigs' lres.2) auths' wctrs' s57 hs57_pc
            (by rw [hs57_reg, hs56_gp]) (by rw [hs57_reg, hs56_sp])
            (by rw [hs57_reg, hs56_s3]) (by rw [hs57_reg, hs56_s9]) (by rw [hs57_reg, hs56_s11])
            (by rw [hs57_mem, hs56_cur0]) (by rw [hs57_mem, hs56_cur1])
            (by rw [hs57_mem, hs56_tlo]) (by rw [hs57_mem, hs56_thi])
            (hsin.of_memAgree hs57_out (fun a ha => ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩))
            (fun i hi => by
              have hpn := hprev_next i hi
              exact ⟨fun j => by rw [hs57_mem, hs57_mem]; exact hpn.1 j,
                     fun h => by rw [hs57_mem, hs57_mem]; exact hpn.2 h⟩)
          refine hrec.conseq_post fun res s' hs' => ?_
          cases res with
          | none => exact hs'
          | some q =>
            rcases q with ⟨r4, ws4, au4, wc4⟩
            rcases hs' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs57_out.trans h11⟩
      -- Now execute `[4..18]` (9 steps if `l < 2`, 8 steps if `l ≥ 2`) -> `hfrom19`!
      have h9_add : ∀ n : Nat, 9 + n = ((7 + n) + 1) + 1 := fun n => by omega
      have h7_add : ∀ n : Nat, 7 + n = ((((((n + 1) + 1) + 1) + 1) + 1) + 1) + 1 := fun n => by omega
      have h6_add : ∀ n : Nat, 6 + n = (((((n + 1) + 1) + 1) + 1) + 1) + 1 := fun n => by omega
      rw [h9_add afterTailS, h9_add afterTailC]
      refine RunsP.step_alu codeAt_sign_p5 (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
      set s5 := execInstrBr s4 (.ADDI rT1 rZero (imm12 2))
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1340 + 4 * 5) := by simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x1340 4 (by decide)]
      have hs5_s3 : s5.getReg rS3 = BitVec.ofNat 64 l := by
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS3 by decide), hs4_reg, hs3_s3]
      have hs5_t1 : s5.getReg rT1 = BitVec.ofNat 64 2 := by
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 2 (by decide)]
      have hs5_reg : ∀ r, r ≠ rT1 → s5.getReg r = s3.getReg r := fun r hr => by
        simp only [s5, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm, hs4_reg]
      have hs5_mem : ∀ a, s5.getMem a = s3.getMem a := fun a => by
        simp only [s5, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs4_mem]
      refine RunsP.step_alu codeAt_sign_p5 (k := 5) rfl hs5_pc (by decide)
        (supported_of_codeAt codeAt_sign_p5 (k := 5) rfl) (by decide) rfl ?_
      set s6 := execInstrBr s5 (.BGEU rS3 rT1 (imm13 32))
      by_cases hl2 : l < 2
      · -- `l ∈ {0, 1}`: BGEU not taken -> `[6..12]` (7 steps) -> `JAL [19]`
        have hult : (BitVec.ofNat 64 l).ult 2#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega)]; omega
        have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1340 + 4 * 6) := by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, not_true_eq_false, ↓reduceIte,
            pc_setPC, hs5_pc, bv64_add_4_mul 0x1340 5 (by decide)]
        have hs6_reg : ∀ r, s6.getReg r = s5.getReg r := fun r => by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, not_true_eq_false, ↓reduceIte, MachineState.getReg_setPC]
        have hs6_mem : ∀ a, s6.getMem a = s3.getMem a := fun a => by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, not_true_eq_false, ↓reduceIte, MachineState.getMem_setPC, hs5_mem]
        rw [h7_add afterTailS, h7_add afterTailC]
        refine RunsP.step_alu codeAt_sign_p5 (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
        set s7 := execInstrBr s6 (.SLLI rT2 rS3 4#6)
        have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1340 + 4 * 7) := by simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x1340 6 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
        set s8 := execInstrBr s7 (.ADDI rT2 rT2 (imm12 32))
        have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1340 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x1340 7 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 8) rfl hs8_pc (by decide) trivial (by decide) rfl ?_
        set s9 := execInstrBr s8 (.SLL rT3 rA1 rT2)
        have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1340 + 4 * 9) := by simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul 0x1340 8 (by decide)]
        refine RunsP.step_ld codeAt_sign_p5 (k := 9) (addr := 0x2080) rfl hs9_pc (by decide)
          (by simp only [s9, s8, s7, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rGp by decide),
                reg_ne_get (show rT2 ≠ rGp by decide), hs6_reg, hs5_reg rGp (by decide), hs3_gp,
                sext12_nat 128 (by decide), bv64_add_ofNat GP_BASE 128 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s10 := (s9.setReg rT4 (s9.getMem 0x2080#64)).setPC (s9.pc + 4)
        have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1340 + 4 * 10) := by simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x1340 9 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
        set s11 := execInstrBr s10 (.OR rT4 rT4 rT3)
        have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1340 + 4 * 11) := by simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x1340 10 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 11) (addr := 0x2080) rfl hs11_pc (by decide)
          (by simp only [s11, s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rGp by decide),
                reg_ne_get (show rT3 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide), hs6_reg, hs5_reg rGp (by decide),
                hs3_gp, sext12_nat 128 (by decide), bv64_add_ofNat GP_BASE 128 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s12 := (s11.setMem 0x2080#64 (s11.getReg rT4)).setPC (s11.pc + 4)
        have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1340 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x1340 11 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 12) rfl hs12_pc (by decide)
          (supported_of_codeAt codeAt_sign_p5 (k := 12) rfl) (by decide) rfl ?_
        set s19 := execInstrBr s12 (.JAL rZero (imm21 28))
        have hs19_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → s19.getReg r = s3.getReg r := fun r h1 h2 h3 h4 => by
          simp only [s19, s12, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm, hs6_reg, hs5_reg r h1]
        have hs8_t2 : s8.getReg rT2 = BitVec.ofNat 64 (l * 16 + 32) := by
          simp only [s8, s7, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
            hs6_reg, hs5_s3, show (4#6 : BitVec 6).toNat = 4 by decide, bv64_shl_ofNat l 4 (by omega),
            sext12_nat 32 (by decide), bv64_add_ofNat (l * 2 ^ 4) 32 (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have ht2_mod : (BitVec.ofNat 64 (l * 16 + 32)).toNat % 64 = l * 16 + 32 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        refine hfrom19 s19
          (by simp only [s19, execInstrBr, pc_setPC, hs12_pc]
              rw [bv64_add_sext21 (0x1340 + 4 * 12) 28 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl)
          (by rw [hs19_reg rGp (by decide) (by decide) (by decide) (by decide), hs3_gp])
          (by rw [hs19_reg rSp (by decide) (by decide) (by decide) (by decide), hs3_sp])
          (by rw [hs19_reg rS0 (by decide) (by decide) (by decide) (by decide), hs3_s0])
          (by rw [hs19_reg rS1 (by decide) (by decide) (by decide) (by decide), hs3_s1])
          (by rw [hs19_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3_s3])
          (by rw [hs19_reg rS4 (by decide) (by decide) (by decide) (by decide), hs3_s4])
          (by rw [hs19_reg rS5 (by decide) (by decide) (by decide) (by decide), hs3_s5])
          (by rw [hs19_reg rS9 (by decide) (by decide) (by decide) (by decide), hs3_s9])
          (by rw [hs19_reg rS11 (by decide) (by decide) (by decide) (by decide), hs3_s11])
          (by simp only [s19, s12, s11, s10, s9, execInstrBr, setReg_x0, MachineState.getMem_setPC,
                MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
                reg_eq_get (show rT4 ≠ .x0 by decide), reg_ne_get (show rT4 ≠ rT3 by decide),
                reg_eq_get (show rT3 ≠ .x0 by decide), hs8_t2, ht2_mod]
              simp only [s8, s7, execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg,
                reg_ne_get (show rT2 ≠ rA1 by decide), hs6_reg, hs5_reg rA1 (by decide), hs3_a1, hs6_mem]
              rw [hs3_out 0x2080#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, htl0]
              exact tailLoOf_update gCtr wctrs l hl2 wctr)
          (by simp only [s19, s12, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getMem_setPC,
                MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2088#64 ≠ 0x2080#64), hs6_mem]
              rw [hs3_out 0x2088#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, htl1]
              exact tailHiOf_pres wctrs l hl2 wctr)
          (fun a ha => by
            have hne : a ≠ 0x2080#64 := fun h => by
              have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
              have := ha.2.1; dsimp [Outside] at this; omega
            simp only [s19, s12, s11, s10, s9, s8, s7, execInstrBr, setReg_x0, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne, hs6_mem]
            exact hs3_out a ⟨ha.1, ha.2.2⟩)
      · -- `l ∈ {2, 3}`: BGEU taken -> `[13..18]` (6 steps ≤ 7) -> `[19]`
        have hult : (BitVec.ofNat 64 l).ult 2#64 = false := by
          simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega)]; omega
        have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1340 + 4 * 13) := by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, pc_setPC, hs5_pc]
          rw [bv64_add_sext13 (0x1340 + 4 * 5) 32 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs6_reg : ∀ r, s6.getReg r = s5.getReg r := fun r => by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        have hs6_mem : ∀ a, s6.getMem a = s3.getMem a := fun a => by
          simp only [s6, execInstrBr, hs5_s3, hs5_t1, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs5_mem]
        refine RunsP.conseq (s1 := 6 + afterTailS) (c1 := 6 + afterTailC) ?_ (fun _ _ h => h)
          (Nat.add_le_add_right (by decide) _) (Nat.add_le_add_right (by decide) _)
        rw [h6_add afterTailS, h6_add afterTailC]
        refine RunsP.step_alu codeAt_sign_p5 (k := 13) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
        set s14 := execInstrBr s6 (.ADDI rT2 rS3 (imm12 (-2)))
        have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1340 + 4 * 14) := by simp only [s14, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x1340 13 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
        set s15 := execInstrBr s14 (.SLLI rT2 rT2 4#6)
        have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1340 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x1340 14 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
        set s16 := execInstrBr s15 (.SLL rT3 rA1 rT2)
        have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1340 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x1340 15 (by decide)]
        refine RunsP.step_ld codeAt_sign_p5 (k := 16) (addr := 0x2088) rfl hs16_pc (by decide)
          (by simp only [s16, s15, s14, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rGp by decide),
                reg_ne_get (show rT2 ≠ rGp by decide), hs6_reg, hs5_reg rGp (by decide), hs3_gp,
                sext12_nat 136 (by decide), bv64_add_ofNat GP_BASE 136 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s17 := (s16.setReg rT4 (s16.getMem 0x2088#64)).setPC (s16.pc + 4)
        have hs17_pc : s17.pc = BitVec.ofNat 64 (0x1340 + 4 * 17) := by simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul 0x1340 16 (by decide)]
        refine RunsP.step_alu codeAt_sign_p5 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
        set s18 := execInstrBr s17 (.OR rT4 rT4 rT3)
        have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1340 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x1340 17 (by decide)]
        refine RunsP.step_sd codeAt_sign_p5 (k := 18) (addr := 0x2088) rfl hs18_pc (by decide)
          (by simp only [s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rGp by decide),
                reg_ne_get (show rT3 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide), hs6_reg, hs5_reg rGp (by decide),
                hs3_gp, sext12_nat 136 (by decide), bv64_add_ofNat GP_BASE 136 (by decide)])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s19 := (s18.setMem 0x2088#64 (s18.getReg rT4)).setPC (s18.pc + 4)
        have hs19_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → s19.getReg r = s3.getReg r := fun r h1 h2 h3 h4 => by
          simp only [s19, s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm, hs6_reg, hs5_reg r h1]
        have hs15_t2 : s15.getReg rT2 = BitVec.ofNat 64 ((l - 2) * 16) := by
          simp only [s15, s14, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
            hs6_reg, hs5_s3, show (4#6 : BitVec 6).toNat = 4 by decide]
          rw [bv64_add_sext12 l (-2) (by omega) (by omega) (by omega) (by omega) (by omega),
              show Int.toNat ((l : Int) + -2) = l - 2 by omega, bv64_shl_ofNat (l - 2) 4 (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have ht2_mod : (BitVec.ofNat 64 ((l - 2) * 16)).toNat % 64 = (l - 2) * 16 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        refine hfrom19 s19
          (by simp only [s19, hs18_pc, pc_setPC, bv64_add_4_mul 0x1340 18 (by decide)])
          (by rw [hs19_reg rGp (by decide) (by decide) (by decide) (by decide), hs3_gp])
          (by rw [hs19_reg rSp (by decide) (by decide) (by decide) (by decide), hs3_sp])
          (by rw [hs19_reg rS0 (by decide) (by decide) (by decide) (by decide), hs3_s0])
          (by rw [hs19_reg rS1 (by decide) (by decide) (by decide) (by decide), hs3_s1])
          (by rw [hs19_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3_s3])
          (by rw [hs19_reg rS4 (by decide) (by decide) (by decide) (by decide), hs3_s4])
          (by rw [hs19_reg rS5 (by decide) (by decide) (by decide) (by decide), hs3_s5])
          (by rw [hs19_reg rS9 (by decide) (by decide) (by decide) (by decide), hs3_s9])
          (by rw [hs19_reg rS11 (by decide) (by decide) (by decide) (by decide), hs3_s11])
          (by simp only [s19, s18, s17, s16, s15, s14, execInstrBr, MachineState.getMem_setPC,
                MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2080#64 ≠ 0x2088#64), hs6_mem]
              rw [hs3_out 0x2080#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, htl0]
              exact tailLoOf_pres gCtr wctrs l (by omega) hl4 wctr)
          (by simp only [s19, s18, s17, s16, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide),
                reg_ne_get (show rT4 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide), hs15_t2, ht2_mod]
              simp only [s15, s14, execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg,
                reg_ne_get (show rT2 ≠ rA1 by decide), hs6_reg, hs5_reg rA1 (by decide), hs3_a1, hs6_mem]
              rw [hs3_out 0x2088#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, htl1]
              exact tailHiOf_update wctrs l (by omega) hl4 wctr)
          (fun a ha => by
            have hne : a ≠ 0x2088#64 := fun h => by
              have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
              have := ha.2.1; dsimp [Outside] at this; omega
            simp only [s19, s18, s17, s16, s15, s14, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne, hs6_mem]
            exact hs3_out a ⟨ha.1, ha.2.2⟩)

/-! ### 6. `sign_phase6_runs` (`signPhase6[0..34]`, top layer 4 + halt 0 or fail) -/

def SIGN_P6_STEPS : Nat :=
  4 + GW_MAX_STEPS + 1 + 12 + WLG_MAX_STEPS + 3 + 256 * 6 + 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 2
def SIGN_P6_CYCS  : Nat :=
  4 + GW_MAX_CYCS + 1 + 12 + WLG_MAX_CYCS + 3 + 256 * 6 + 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 2

set_option maxHeartbeats 1200000 in
theorem sign_phase6_runs (sk : SecretKey) (msg : Message)
    (topLeaves : Fin (2 ^ 7) → Node) (r : Node)
    (forsSk : Fin FORS_TREES → Node) (forsAuth : Fin FORS_TREES → Fin FORS_HEIGHT → Node)
    (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (gCtr : BitVec 32)
    (root4 : Node)
    (wsigs4 : Fin HT_LAYERS → Fin WOTS_LEN → Node)
    (auths4 : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node)
    (wctrs4 : Fin HT_LAYERS → BitVec 16) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x1424 + 4 * 0))
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hsp : s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES)
    (hs9 : s.getReg rS9 = BitVec.ofNat 64 (pos >>> 36))
    (hs11 : s.getReg rS11 = BitVec.ofNat 64 4032)
    (hcur0 : s.getMem 0x20A0#64 = nodeLo root4) (hcur1 : s.getMem 0x20A8#64 = nodeHi root4)
    (htlo : s.getMem 0x2080#64 = tailLoOf gCtr wctrs4 4) (hthi : s.getMem 0x2088#64 = tailHiOf wctrs4 4)
    (hsin : SignInputsMem sk msg s)
    (htl : ∀ i : Fin (2 ^ 7),
      s.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val)) = nodeLo (topLeaves i) ∧
      s.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val + 8)) = nodeHi (topLeaves i))
    (hr : s.getMem 80#64 = nodeLo r ∧ s.getMem 88#64 = nodeHi r)
    (hfs : ∀ t : Fin FORS_TREES,
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val)) = nodeLo (forsSk t) ∧
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 8)) = nodeHi (forsSk t))
    (hfa : ∀ (t : Fin FORS_TREES) (h : Fin FORS_HEIGHT),
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * h.val)) = nodeLo (forsAuth t h) ∧
      s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * h.val + 8)) = nodeHi (forsAuth t h))
    (hht4 : ∀ i : Fin HT_LAYERS, i.val < 4 →
      (∀ j : Fin WOTS_LEN,
        s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val)) = nodeLo (wsigs4 i j) ∧
        s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 16 * j.val + 8)) = nodeHi (wsigs4 i j)) ∧
      (∀ h : Fin (layerHp i.val),
        s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val)) = nodeLo (auths4 i h) ∧
        s.getMem (BitVec.ofNat 64 (2112 + 480 * i.val + 336 + 16 * h.val + 8)) = nodeHi (auths4 i h))) :
    let leaf4 := layerLeaf pos 4
    RunsP signImage s
      (grindWots 4 0 leaf4 root4 >>= fun gres =>
        match gres with
        | none => pure none
        | some (wctr4, d4) =>
          wotsLeafGen 4 0 leaf4 sk (fun j => wotsDigit d4 j.val) >>= fun w4 =>
            merkleReduce (qXmssNode 4 0) 7 0 topLeaves leaf4 >>= fun m4 =>
              let wsigsFinal := Function.update wsigs4 ⟨4, by decide⟩ w4.2
              let wctrsFinal := Function.update wctrs4 ⟨4, by decide⟩ wctr4
              let authsFinal : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
                if heq : i = ⟨4, by decide⟩ then heq ▸ m4.2 else auths4 i
              pure (some {
                r := r, forsSk := forsSk, forsAuth := forsAuth,
                wotsSig := wsigsFinal, htAuth := authsFinal, gCtr := gCtr, wctr := wctrsFinal
              }))
      (fun res s' =>
        fetch signImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧
        match res with
        | none => s'.getReg .x10 = 1#64
        | some sig => s'.getReg .x10 = 0#64 ∧ readBuffer s' 80 SIG_BYTES = encodeSig sig)
      SIGN_P6_STEPS SIGN_P6_CYCS := by
  set leaf4 := layerLeaf pos 4
  have hcur_lt : pos >>> 36 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpos (by unfold HT_HEIGHT; decide))
  have hleaf4_lt : leaf4 < 128 := by unfold leaf4 layerLeaf; simp; exact Nat.mod_lt _ (by decide)
  set afterGwS := 1 + 12 + WLG_MAX_STEPS + 3 + 256 * 6 + 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 2
  set afterGwC := 1 + 12 + WLG_MAX_CYCS + 3 + 256 * 6 + 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 2
  rw [show SIGN_P6_STEPS = ((((GW_MAX_STEPS + afterGwS) + 1) + 1) + 1) + 1 by dsimp [SIGN_P6_STEPS, afterGwS]; omega,
      show SIGN_P6_CYCS = ((((GW_MAX_CYCS + afterGwC) + 1) + 1) + 1) + 1 by dsimp [SIGN_P6_CYCS, afterGwC]; omega]
  -- [0..3]: s3=4, s4=0, s5=s9&127, JAL subGrindWots (`0x1830`)
  refine RunsP.step_alu codeAt_sign_p6 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rS3 rZero (imm12 4))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1424 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1424 0 (by decide)]
  refine RunsP.step_alu codeAt_sign_p6 (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rS4 rZero (imm12 0))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1424 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1424 1 (by decide)]
  refine RunsP.step_alu codeAt_sign_p6 (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
  set s3 := execInstrBr s2 (.ANDI rS5 rS9 (imm12 127))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1424 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x1424 2 (by decide)]
  refine RunsP.step_alu codeAt_sign_p6 (k := 3) rfl hs3_pc (by decide)
    (supported_of_codeAt codeAt_sign_p6 (k := 3) rfl) (by decide) rfl ?_
  set s4_call := execInstrBr s3 (.JAL rRa (imm21 1024))
  have hs4c_pc : s4_call.pc = BitVec.ofNat 64 0x1830 := by
    simp only [s4_call, execInstrBr, pc_setPC, hs3_pc]
    rw [bv64_add_sext21 (0x1424 + 4 * 3) 1024 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs4c_reg : ∀ r, r ≠ rRa → r ≠ rS5 → r ≠ rS4 → r ≠ rS3 → s4_call.getReg r = s.getReg r := fun r h1 h2 h3 h4 => by
    simp only [s4_call, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm, reg_ne_get h4.symm]
  have hs4c_mem : ∀ a, s4_call.getMem a = s.getMem a := fun a => by
    simp only [s4_call, s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4c_s5 : s4_call.getReg rS5 = BitVec.ofNat 64 leaf4 := by
    simp only [s4_call, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS5 by decide),
      reg_eq_get (show rS5 ≠ .x0 by decide), reg_ne_get (show rS4 ≠ rS9 by decide),
      reg_ne_get (show rS3 ≠ rS9 by decide), hs9, sext12_nat 127 (by decide)]
    have h1 := bv64_andi_pow2_sub1 (pos >>> 36) 7 hcur_lt (by decide) (by decide)
    simpa [leaf4, layerLeaf] using h1
  have hgw := subGrindWots_runs (retPC := 0x1424 + 4 * 4) (layer := 4) (tree := 0) (leaf := leaf4)
    (sp0 := MEMORY_BYTES) (root := root4)
    codeAt_sign_grindWots codeAt_sign_hash1 codeAt_sign_wotsSum
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
    (by decide) (by dsimp [MEMORY_BYTES]; omega) (le_refl _) hs4c_pc
    (by rw [hs4c_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
    (by simp only [s4_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs3_pc, bv64_add_4_mul 0x1424 3 (by decide)])
    (by rw [hs4c_reg rSp (by decide) (by decide) (by decide) (by decide), hsp])
    (by simp only [s4_call, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS3 by decide),
          reg_ne_get (show rS5 ≠ rS3 by decide), reg_ne_get (show rS4 ≠ rS3 by decide),
          reg_eq_get (show rS3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 4 (by decide)])
    (by simp only [s4_call, s3, s2, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS4 by decide),
          reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    hs4c_s5 (by rw [hs4c_mem, hcur0]) (by rw [hs4c_mem, hcur1])
  refine RunsP.bind hgw ?_
  intro gres s4 hs4
  rcases hs4 with ⟨hs4_pc, hs4_res, hs4_reg, hs4_agree⟩
  cases gres with
  | none =>
    refine RunsP.conseq (s1 := 3) (c1 := 3) ?_ (fun _ _ h => h) (by dsimp [afterGwS]; omega) (by dsimp [afterGwC]; omega)
    rw [show (3 : Nat) = 2 + 1 by decide]
    refine RunsP.step_alu codeAt_sign_p6 (k := 4) rfl hs4_pc (by decide)
      (supported_of_codeAt codeAt_sign_p6 (k := 4) rfl) (by decide) rfl ?_
    refine (sign_fail_runs ?_).conseq_post fun res _ h => by rcases h with ⟨rfl, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
    simp only [execInstrBr, hs4_res, getReg_x0, beq_self_eq_true, ↓reduceIte, pc_setPC, hs4_pc]
    rw [bv64_add_sext13 (0x1424 + 4 * 4) 128 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  | some p =>
    rcases p with ⟨wctr4, d4⟩
    rcases hs4_res with ⟨hs4_a0, hs4_a1, hs4_s0, hs4_s1⟩
    have hs4_gp : s4.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs4_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg rGp (by decide) (by decide) (by decide) (by decide), hgp]
    have hs4_sp : s4.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
      rw [hs4_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg rSp (by decide) (by decide) (by decide) (by decide), hsp]
    have hs4_s3 : s4.getReg rS3 = 4#64 := by
      rw [hs4_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [s4_call, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS3 by decide),
        reg_ne_get (show rS5 ≠ rS3 by decide), reg_ne_get (show rS4 ≠ rS3 by decide),
        reg_eq_get (show rS3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 4 (by decide)]
    have hs4_s4 : s4.getReg rS4 = 0#64 := by
      rw [hs4_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [s4_call, s3, s2, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS4 by decide),
        reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)]
    have hs4_s5 : s4.getReg rS5 = BitVec.ofNat 64 leaf4 := by
      rw [hs4_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4c_s5]
    have hs4_s11 : s4.getReg rS11 = BitVec.ofNat 64 4032 := by
      rw [hs4_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4c_reg rS11 (by decide) (by decide) (by decide) (by decide), hs11]
    have hs4_out : MemAgree (fun a => OutsideScratch a ∧ Outside (MEMORY_BYTES - 24) MEMORY_BYTES a) s s4 := fun a ha => by
      rw [hs4_agree a ha, hs4c_mem]
    -- [4..16] (13 steps): BEQ not taken, write tail -> 4480/4488, setup + JAL subWotsLeafGen (`0x158c`)
    set afterWlgS := 3 + 256 * 6 + 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 2
    set afterWlgC := 3 + 256 * 6 + 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 2
    rw [show afterGwS =
          (((((((((((((WLG_MAX_STEPS + afterWlgS) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
            dsimp [afterGwS, afterWlgS]; omega,
        show afterGwC =
          (((((((((((((WLG_MAX_CYCS + afterWlgC) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
            dsimp [afterGwC, afterWlgC]; omega]
    refine RunsP.step_alu codeAt_sign_p6 (k := 4) rfl hs4_pc (by decide)
      (supported_of_codeAt codeAt_sign_p6 (k := 4) rfl) (by decide) rfl ?_
    set s5 := execInstrBr s4 (.BEQ rA0 rZero (imm13 128))
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1424 + 4 * 5) := by
      simp only [s5, execInstrBr, hs4_a0, getReg_x0, show (1#64 == 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, pc_setPC, hs4_pc, bv64_add_4_mul 0x1424 4 (by decide)]
    have hs5_reg : ∀ r, s5.getReg r = s4.getReg r := fun r => by
      simp only [s5, execInstrBr, hs4_a0, getReg_x0, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
    have hs5_mem : ∀ a, s5.getMem a = s4.getMem a := fun a => by
      simp only [s5, execInstrBr, hs4_a0, getReg_x0, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
    refine RunsP.step_alu codeAt_sign_p6 (k := 5) rfl hs5_pc (by decide) trivial (by decide) rfl ?_
    set s6 := execInstrBr s5 (.SLLI rT1 rA1 32#6)
    have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1424 + 4 * 6) := by simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul 0x1424 5 (by decide)]
    refine RunsP.step_ld codeAt_sign_p6 (k := 6) (addr := 0x2088) rfl hs6_pc (by decide)
      (by simp only [s6, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rGp by decide), hs5_reg, hs4_gp,
            sext12_nat 136 (by decide), bv64_add_ofNat GP_BASE 136 (by decide)]) (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s7 := (s6.setReg rT2 (s6.getMem 0x2088#64)).setPC (s6.pc + 4)
    have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1424 + 4 * 7) := by simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul 0x1424 6 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
    set s8 := execInstrBr s7 (.OR rT2 rT2 rT1)
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1424 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x1424 7 (by decide)]
    refine RunsP.step_ld codeAt_sign_p6 (k := 8) (addr := 0x2080) rfl hs8_pc (by decide)
      (by simp only [s8, s7, s6, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT2 ≠ rGp by decide),
            reg_ne_get (show rT1 ≠ rGp by decide), hs5_reg, hs4_gp, sext12_nat 128 (by decide), bv64_add_ofNat GP_BASE 128 (by decide)])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s9 := (s8.setReg rT1 (s8.getMem 0x2080#64)).setPC (s8.pc + 4)
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1424 + 4 * 9) := by simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul 0x1424 8 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 9) rfl hs9_pc (by decide) trivial (by decide) rfl ?_
    set s10 := execInstrBr s9 (.LUI rT3 1#20)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1424 + 4 * 10) := by simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul 0x1424 9 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
    set s11 := execInstrBr s10 (.ADDI rT3 rT3 (imm12 384))
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1424 + 4 * 11) := by simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x1424 10 (by decide)]
    have hs11_t3 : s11.getReg rT3 = BitVec.ofNat 64 4480 := by
      simp only [s11, s10, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT3 ≠ .x0 by decide),
        lui_val 1 (by decide), sext12_nat 384 (by decide), bv64_add_ofNat (1 * 4096) 384 (by decide)]
    refine RunsP.step_sd codeAt_sign_p6 (k := 11) (addr := 4480) rfl hs11_pc (by decide)
      (by rw [hs11_t3, sext12_nat 0 (by decide), bv64_add_ofNat 4480 0 (by decide), Nat.add_zero])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s12 := (s11.setMem 4480#64 (s11.getReg rT1)).setPC (s11.pc + 4)
    have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1424 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x1424 11 (by decide)]
    refine RunsP.step_sd codeAt_sign_p6 (k := 12) (addr := 4488) rfl hs12_pc (by decide)
      (by simp only [s12, MachineState.getReg_setPC, getReg_setMem, hs11_t3, sext12_nat 8 (by decide), bv64_add_ofNat 4480 8 (by decide)])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s13 := (s12.setMem 4488#64 (s12.getReg rT2)).setPC (s12.pc + 4)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1424 + 4 * 13) := by simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul 0x1424 12 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
    set s14 := execInstrBr s13 (.ADDI rS6 rS11 (imm12 0))
    have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1424 + 4 * 14) := by simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x1424 13 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
    set s15 := execInstrBr s14 (.ADDI rS7 rS0 (imm12 0))
    have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1424 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x1424 14 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
    set s16 := execInstrBr s15 (.ADDI rS8 rS1 (imm12 0))
    have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1424 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x1424 15 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 16) rfl hs16_pc (by decide)
      (supported_of_codeAt codeAt_sign_p6 (k := 16) rfl) (by decide) rfl ?_
    set s17_call := execInstrBr s16 (.JAL rRa (imm21 296))
    have hs17c_pc : s17_call.pc = BitVec.ofNat 64 0x158c := by
      simp only [s17_call, execInstrBr, pc_setPC, hs16_pc]
      rw [bv64_add_sext21 (0x1424 + 4 * 16) 296 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs17c_reg : ∀ r, r ≠ rRa → r ≠ rS8 → r ≠ rS7 → r ≠ rS6 → r ≠ rT3 → r ≠ rT2 → r ≠ rT1 →
        s17_call.getReg r = s4.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm,
        reg_ne_get h3.symm, reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm,
        reg_ne_get h7.symm, hs5_reg]
    have hs17c_mem_ne : ∀ a, a ≠ 4480#64 → a ≠ 4488#64 → s17_call.getMem a = s4.getMem a := fun a h1 h2 => by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_ne h2,
        MachineState.getMem_setMem_ne h1, hs5_mem]
    have hs17c_4480 : s17_call.getMem 4480#64 = tailLoOf gCtr wctrs4 4 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 4480#64 ≠ 4488#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide), hs5_mem]
      rw [hs4_out 0x2080#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, htlo]
    have hs17c_4488 : s17_call.getMem 4488#64 = (tailHiOf wctrs4 4 ||| (BitVec.ofNat 64 wctr4.toNat <<< 32)) := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT3 ≠ rT2 by decide),
        reg_ne_get (show rT1 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        hs5_reg, hs5_mem, hs4_a1, show (32#6 : BitVec 6).toNat = 32 by decide]
      rw [hs4_out 0x2088#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, hthi]
    have hsin17c : SignInputsMem sk msg s17_call :=
      hsin.of_memAgree (fun a ha => by
        rw [hs17c_mem_ne a (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; omega)
              (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat] at this; omega)]
        exact hs4_out a ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩) (fun _ h => h)
    have hwlg := subWotsLeafGen_runs (retPC := 0x1424 + 4 * 17) (layer := 4) (tree := 0) (leaf := leaf4)
      (sp0 := MEMORY_BYTES) (capPtr := 4032) (d := d4)
      codeAt_sign_wotsLeafGen codeAt_sign_hash1 codeAt_sign_wotsChain
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) (le_refl _) (by decide) (Or.inr (by decide))
      hs17c_pc (by rw [hs17c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_gp])
      (by simp only [s17_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hs16_pc, bv64_add_4_mul 0x1424 16 (by decide)])
      (by rw [hs17c_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_sp])
      (by rw [hs17c_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_s3])
      (by rw [hs17c_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_s4])
      (by rw [hs17c_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_s5])
      (by simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
            MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rRa ≠ rS6 by decide),
            reg_ne_get (show rS8 ≠ rS6 by decide), reg_ne_get (show rS7 ≠ rS6 by decide),
            reg_eq_get (show rS6 ≠ .x0 by decide), reg_ne_get (show rT3 ≠ rS11 by decide),
            reg_ne_get (show rT1 ≠ rS11 by decide), reg_ne_get (show rT2 ≠ rS11 by decide),
            hs5_reg, hs4_s11, sext12_nat 0 (by decide), BitVec.add_zero])
      (fun _ => by simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
            MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rRa ≠ rS7 by decide),
            reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
            reg_ne_get (show rS6 ≠ rS0 by decide), reg_ne_get (show rT3 ≠ rS0 by decide),
            reg_ne_get (show rT1 ≠ rS0 by decide), reg_ne_get (show rT2 ≠ rS0 by decide),
            hs5_reg, hs4_s0, sext12_nat 0 (by decide), BitVec.add_zero])
      (fun _ => by simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, execInstrBr,
            MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rRa ≠ rS8 by decide),
            reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS1 by decide),
            reg_ne_get (show rS6 ≠ rS1 by decide), reg_ne_get (show rT3 ≠ rS1 by decide),
            reg_ne_get (show rT1 ≠ rS1 by decide), reg_ne_get (show rT2 ≠ rS1 by decide),
            hs5_reg, hs4_s1, sext12_nat 0 (by decide), BitVec.add_zero])
      hsin17c.sk0 hsin17c.sk1 hsin17c.sk2 hsin17c.sk3
    simp only [show (4032 : Nat) ≠ 0 by decide, ↓reduceIte] at hwlg
    refine RunsP.bind hwlg ?_
    intro w4 s17 hs17
    rcases hs17 with ⟨hs17_pc, _, _, hs17_cap, hs17_reg, hs17_agree⟩
    have hs17_gp : s17.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs17_reg rGp (by simp), hs17c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_gp]
    have hs17_s5 : s17.getReg rS5 = BitVec.ofNat 64 leaf4 := by
      rw [hs17_reg rS5 (by simp), hs17c_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_s5]
    have hs17_s11 : s17.getReg rS11 = BitVec.ofNat 64 4032 := by
      rw [hs17_reg rS11 (by simp), hs17c_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_s11]
    -- [17..19] (3 steps) -> `sign_copy_top_loop` (256 * 6 steps) -> [26..32] (7 steps) -> `subMerkleReduce` -> [33..34] (2 steps)
    set afterCpS := 7 + ((14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 2)
    set afterCpC := 7 + ((14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 2)
    rw [show afterWlgS = (((256 * 6 + afterCpS) + 1) + 1) + 1 by decide,
        show afterWlgC = (((256 * 6 + afterCpC) + 1) + 1) + 1 by dsimp [afterWlgC, afterCpC]; omega]
    refine RunsP.step_alu codeAt_sign_p6 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
    set s18 := execInstrBr s17 (.LUI rT1 4#20)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1424 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x1424 17 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
    set s19 := execInstrBr s18 (.LUI rT2 16#20)
    have hs19_pc : s19.pc = BitVec.ofNat 64 (0x1424 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x1424 18 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
    set s20 := execInstrBr s19 (.ADDI rT3 rZero (imm12 256))
    have hs20_pc : s20.pc = BitVec.ofNat 64 (0x1424 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x1424 19 (by decide)]
    have hs20_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → s20.getReg r = s17.getReg r := fun r h1 h2 h3 => by
      simp only [s20, s19, s18, execInstrBr, MachineState.getReg_setPC, reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
    have hs20_mem : ∀ a, s20.getMem a = s17.getMem a := fun a => by
      simp only [s20, s19, s18, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine runsP_bind_pure_unit (sign_copy_top_loop 256 0 (by decide) (by decide) s20 hs20_pc
      (by simp only [s20, s19, s18, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rT1 by decide),
            reg_ne_get (show rT2 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide), lui_val 4 (by decide)])
      (by simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rT2 by decide),
            reg_eq_get (show rT2 ≠ .x0 by decide), lui_val 16 (by decide)])
      (by simp only [s20, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 256 (by decide)])) ?_
    intro s26 hs26
    rcases hs26 with ⟨hs26_pc, hs26_reg, hs26_copied, hs26_agree⟩
    have hs26_gp : s26.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs26_reg rGp (by decide) (by decide) (by decide) (by decide), hs20_reg rGp (by decide) (by decide) (by decide), hs17_gp]
    have hs26_s5 : s26.getReg rS5 = BitVec.ofNat 64 leaf4 := by
      rw [hs26_reg rS5 (by decide) (by decide) (by decide) (by decide), hs20_reg rS5 (by decide) (by decide) (by decide), hs17_s5]
    have hs26_s11 : s26.getReg rS11 = BitVec.ofNat 64 4032 := by
      rw [hs26_reg rS11 (by decide) (by decide) (by decide) (by decide), hs20_reg rS11 (by decide) (by decide) (by decide), hs17_s11]
    -- [26..32] (7 steps) -> JAL subMerkleReduce (`0x175c`)
    rw [show afterCpS = ((((((((14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 2) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by decide,
        show afterCpC = ((((((((14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 2) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by dsimp [afterCpC]; omega]
    refine RunsP.step_alu codeAt_sign_p6 (k := 26) rfl hs26_pc (by decide) trivial (by decide) rfl ?_
    set s27 := execInstrBr s26 (.ADDI rA3 rZero (imm12 1035))
    have hs27_pc : s27.pc = BitVec.ofNat 64 (0x1424 + 4 * 27) := by simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul 0x1424 26 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 27) rfl hs27_pc (by decide) trivial (by decide) rfl ?_
    set s28 := execInstrBr s27 (.ADDI rA4 rZero (imm12 0))
    have hs28_pc : s28.pc = BitVec.ofNat 64 (0x1424 + 4 * 28) := by simp only [s28, execInstrBr, hs27_pc, pc_setPC, bv64_add_4_mul 0x1424 27 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 28) rfl hs28_pc (by decide) trivial (by decide) rfl ?_
    set s29 := execInstrBr s28 (.ADDI rA5 rZero (imm12 7))
    have hs29_pc : s29.pc = BitVec.ofNat 64 (0x1424 + 4 * 29) := by simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul 0x1424 28 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 29) rfl hs29_pc (by decide) trivial (by decide) rfl ?_
    set s30 := execInstrBr s29 (.ADDI rA6 rS5 (imm12 0))
    have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1424 + 4 * 30) := by simp only [s30, execInstrBr, hs29_pc, pc_setPC, bv64_add_4_mul 0x1424 29 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 30) rfl hs30_pc (by decide) trivial (by decide) rfl ?_
    set s31 := execInstrBr s30 (.ADDI rA7 rZero (imm12 16))
    have hs31_pc : s31.pc = BitVec.ofNat 64 (0x1424 + 4 * 31) := by simp only [s31, execInstrBr, hs30_pc, pc_setPC, bv64_add_4_mul 0x1424 30 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 31) rfl hs31_pc (by decide) trivial (by decide) rfl ?_
    set s32 := execInstrBr s31 (.ADDI rS2 rS11 (imm12 336))
    have hs32_pc : s32.pc = BitVec.ofNat 64 (0x1424 + 4 * 32) := by simp only [s32, execInstrBr, hs31_pc, pc_setPC, bv64_add_4_mul 0x1424 31 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 32) rfl hs32_pc (by decide)
      (supported_of_codeAt codeAt_sign_p6 (k := 32) rfl) (by decide) rfl ?_
    set s33_call := execInstrBr s32 (.JAL rRa (imm21 696))
    have hs33c_pc : s33_call.pc = BitVec.ofNat 64 0x175c := by
      simp only [s33_call, execInstrBr, pc_setPC, hs32_pc]
      rw [bv64_add_sext21 (0x1424 + 4 * 32) 696 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs33c_reg : ∀ r, r ≠ rRa → r ≠ rS2 → r ≠ rA7 → r ≠ rA6 → r ≠ rA5 → r ≠ rA4 → r ≠ rA3 →
        s33_call.getReg r = s26.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
      simp only [s33_call, s32, s31, s30, s29, s28, s27, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm, reg_ne_get h4.symm,
        reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm]
    have hs33c_mem : ∀ a, s33_call.getMem a = s26.getMem a := fun a => by
      simp only [s33_call, s32, s31, s30, s29, s28, s27, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hmr := subMerkleReduce_runs (retPC := 0x1424 + 4 * 33) (tree := 0) (H := 7) (target := leaf4)
      (hShift := 16) (authPtr := 4368) (baseHdr := BitVec.ofNat 64 1035) (nodes := topLeaves)
      codeAt_sign_merkleReduce (by decide) (by decide) (by decide) (by decide) hleaf4_lt
      (by decide) (by decide) (by decide) (by decide)
      (Or.inr fun j hj => ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                            ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                            by dsimp [MEMORY_BYTES]; omega⟩)
      (qXmssNode_hdr_bridge 4 0 (by decide) (by decide)) hs33c_pc
      (by rw [hs33c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs26_gp])
      (by simp only [s33_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hs32_pc, bv64_add_4_mul 0x1424 32 (by decide)])
      (by simp only [s33_call, s32, s31, s30, s29, s28, s27, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rS2 ≠ rA3 by decide),
            reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
            reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
            reg_eq_get (show rA3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1035 (by decide)])
      (by simp only [s33_call, s32, s31, s30, s29, s28, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rS2 ≠ rA4 by decide),
            reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
            reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
      (by simp only [s33_call, s32, s31, s30, s29, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rS2 ≠ rA5 by decide),
            reg_ne_get (show rA7 ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
            reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 7 (by decide)])
      (by simp only [s33_call, s32, s31, s30, s29, s28, s27, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
            reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
            reg_ne_get (show rA5 ≠ rS5 by decide), reg_ne_get (show rA4 ≠ rS5 by decide),
            reg_ne_get (show rA3 ≠ rS5 by decide), hs26_s5, sext12_nat 0 (by decide), BitVec.add_zero])
      (by simp only [s33_call, s32, s31, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA7 by decide), reg_ne_get (show rS2 ≠ rA7 by decide),
            reg_eq_get (show rA7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 16 (by decide)])
      (by simp only [s33_call, s32, s31, s30, s29, s28, s27, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
            reg_ne_get (show rA7 ≠ rS11 by decide), reg_ne_get (show rA6 ≠ rS11 by decide),
            reg_ne_get (show rA5 ≠ rS11 by decide), reg_ne_get (show rA4 ≠ rS11 by decide),
            reg_ne_get (show rA3 ≠ rS11 by decide), hs26_s11, sext12_nat 336 (by decide), bv64_add_ofNat 4032 336 (by decide)])
      (fun i => by
        have hi := i.isLt
        have htl_pres : ∀ m : Nat, 0x4000 ≤ m → m < 0x4800 → s20.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
          rw [hs20_mem, hs17_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                         exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega,
                                                by dsimp [Outside, MEMORY_BYTES]; omega, Or.inr (by dsimp [Outside]; omega)⟩),
              hs17c_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
              hs4_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩)]
        rw [hs33c_mem, hs33c_mem,
            show MERKLE_BUF_BASE + 16 * i.val = MERKLE_BUF_BASE + 8 * (2 * i.val) by omega,
            show MERKLE_BUF_BASE + 8 * (2 * i.val) + 8 = MERKLE_BUF_BASE + 8 * (2 * i.val + 1) by omega,
            hs26_copied (2 * i.val) (Nat.zero_le _) (by omega), hs26_copied (2 * i.val + 1) (Nat.zero_le _) (by omega),
            htl_pres _ (by omega) (by omega), htl_pres _ (by omega) (by omega),
            show 0x4000 + 8 * (2 * i.val) = 0x4000 + 16 * i.val by omega,
            show 0x4000 + 8 * (2 * i.val + 1) = 0x4000 + 16 * i.val + 8 by omega]
        exact htl i)
    refine RunsP.bind hmr ?_
    intro m4 s33 hs33
    rcases hs33 with ⟨hs33_pc, _, _, _, hs33_auth, _, hs33_agree⟩
    -- [33..34] (2 steps): ADDI t0, x0, 1; ADDI a0, x0, 0 -> ready for ECALL at [35]!
    rw [show (2 : Nat) = (0 + 1) + 1 by decide]
    refine RunsP.step_alu codeAt_sign_p6 (k := 33) rfl hs33_pc (by decide) trivial (by decide) rfl ?_
    set s34 := execInstrBr s33 (.ADDI rT0 rZero (imm12 1))
    have hs34_pc : s34.pc = BitVec.ofNat 64 (0x1424 + 4 * 34) := by simp only [s34, execInstrBr, hs33_pc, pc_setPC, bv64_add_4_mul 0x1424 33 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 34) rfl hs34_pc (by decide) trivial (by decide) rfl ?_
    set s35 := execInstrBr s34 (.ADDI rA0 rZero (imm12 0))
    have hs35_pc : s35.pc = BitVec.ofNat 64 (0x1424 + 4 * 35) := by simp only [s35, execInstrBr, hs34_pc, pc_setPC, bv64_add_4_mul 0x1424 34 (by decide)]
    have hs35_mem : ∀ a, s35.getMem a = s33.getMem a := fun a => by
      simp only [s35, s34, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    set wsigsFinal := Function.update wsigs4 ⟨4, by decide⟩ w4.2
    set wctrsFinal := Function.update wctrs4 ⟨4, by decide⟩ wctr4
    set authsFinal : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
      if heq : i = ⟨4, by decide⟩ then heq ▸ m4.2 else auths4 i
    set sig : Sig := { r := r, forsSk := forsSk, forsAuth := forsAuth, wotsSig := wsigsFinal, htAuth := authsFinal, gCtr := gCtr, wctr := wctrsFinal }
    have hpres_lt4032 : ∀ m : Nat, m < 4032 → s35.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m hm => by
      rw [hs35_mem,
          hs33_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                           exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                                  Or.inr (by dsimp [Outside]; omega)⟩),
          hs33c_mem, hs26_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside, MERKLE_BUF_BASE]; omega),
          hs20_mem, hs17_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                     exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega,
                                            by dsimp [Outside, MEMORY_BYTES]; omega, Or.inr (by dsimp [Outside]; omega)⟩),
          hs17c_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
          hs4_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩)]
    have hpres_17 : ∀ m : Nat, (4032 ≤ m ∧ m < 4368) ∨ m = 4480 ∨ m = 4488 →
        s35.getMem (BitVec.ofNat 64 m) = s17.getMem (BitVec.ofNat 64 m) := fun m hm => by
      rw [hs35_mem,
          hs33_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                           exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
                                  Or.inr (by dsimp [Outside]; omega)⟩),
          hs33c_mem, hs26_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [Outside, MERKLE_BUF_BASE]; omega), hs20_mem]
    have h4480 : s35.getMem 4480#64 = tailLoOf gCtr wctrs4 4 := by
      rw [hpres_17 4480 (by simp), hs17_agree 4480#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
            by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega, Or.inr (by dsimp [Outside]; decide)⟩, hs17c_4480]
    have h4488 : s35.getMem 4488#64 = (tailHiOf wctrs4 4 ||| (BitVec.ofNat 64 wctr4.toNat <<< 32)) := by
      rw [hpres_17 4488 (by simp), hs17_agree 4488#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide,
            by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega, Or.inr (by dsimp [Outside]; decide)⟩, hs17c_4488]
    have htl_ex := tailLo_extracts gCtr wctrs4
    have hth_ex := tailHi_extracts wctrs4 wctr4
    refine RunsP.ret ⟨fetch_of_codeAt_opt codeAt_sign_p6 (k := 35) rfl hs35_pc (by decide),
      by simp only [s35, s34, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA0 ≠ rT0 by decide),
           reg_eq_get (show rT0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)],
      by simp only [s35, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA0 ≠ .x0 by decide),
           getReg_x0, bv64_zero_imm12 0 (by decide)],
      ?_⟩
    apply readBuffer_sigBytes s35 sig
    · apply sigWords_of_parts s35 sig
      · rw [hpres_lt4032 80 (by decide), hpres_lt4032 88 (by decide)]; exact hr
      · intro t; have ht := t.isLt; dsimp [FORS_TREES] at ht
        rw [hpres_lt4032 _ (by omega), hpres_lt4032 _ (by omega)]; exact hfs t
      · intro t h; have ht := t.isLt; have hh := h.isLt; dsimp [FORS_TREES, FORS_HEIGHT] at ht hh
        rw [hpres_lt4032 _ (by omega), hpres_lt4032 _ (by omega)]; exact hfa t h
      · intro l j; have hl := l.isLt; have hj := j.isLt; dsimp [HT_LAYERS, WOTS_LEN] at hl hj
        by_cases hl4 : l.val = 4
        · have hf : l = ⟨4, by decide⟩ := Fin.ext hl4; subst hf
          simp only [sig, wsigsFinal, Function.update_self]
          rw [hpres_17 _ (Or.inl (by omega)), hpres_17 _ (Or.inl (by omega))]
          exact hs17_cap (by decide) j
        · have hne : l ≠ ⟨4, by decide⟩ := fun h => hl4 (congrArg Fin.val h)
          simp only [sig, wsigsFinal, Function.update_of_ne hne]
          rw [hpres_lt4032 _ (by omega), hpres_lt4032 _ (by omega)]
          exact (hht4 l (by omega)).1 j
      · intro l h; have hl := l.isLt; have hh := h.isLt; dsimp [HT_LAYERS] at hl
        by_cases hl4 : l.val = 4
        · have hf : l = ⟨4, by decide⟩ := Fin.ext hl4; subst hf
          simp only [sig, authsFinal, dite_true]
          rw [hs35_mem, hs35_mem]
          exact hs33_auth (by decide) h
        · have hne : l ≠ ⟨4, by decide⟩ := fun h => hl4 (congrArg Fin.val h)
          simp only [sig, authsFinal, dif_neg hne]
          have hhp_l : layerHp l.val = 9 := by unfold layerHp; rw [if_neg (by omega)]
          have hh9 : h.val < 9 := by rw [← hhp_l]; exact hh
          rw [hpres_lt4032 _ (by omega), hpres_lt4032 _ (by omega)]
          exact (hht4 l (by omega)).2 h
    · rw [h4480]; exact htl_ex.1
    · rw [h4480]; simp only [sig, wctrsFinal, Function.update_of_ne (by decide : (⟨0, by decide⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩)]; exact htl_ex.2.1
    · rw [h4480]; simp only [sig, wctrsFinal, Function.update_of_ne (by decide : (⟨1, by decide⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩)]; exact htl_ex.2.2
    · rw [h4488]; simp only [sig, wctrsFinal, Function.update_of_ne (by decide : (⟨2, by decide⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩)]; exact hth_ex.1
    · rw [h4488]; simp only [sig, wctrsFinal, Function.update_of_ne (by decide : (⟨3, by decide⟩ : Fin HT_LAYERS) ≠ ⟨4, by decide⟩)]; exact hth_ex.2.1
    · rw [h4488]; simp only [sig, wctrsFinal, Function.update_self]; exact hth_ex.2.2

/-! ### 7. Top-Level `sign_runs` and `sign_refines` -/

def SIGN_MAX_STEPS : Nat :=
  SIGN_P1_STEPS + SIGN_P2_STEPS + FORS_TREES * SIGN_FORS_TREE_STEPS + 18 + 4 * SIGN_HT_LAYER_STEPS + SIGN_P6_STEPS
def SIGN_MAX_CYCS  : Nat :=
  SIGN_P1_CYCS + SIGN_P2_CYCS + FORS_TREES * SIGN_FORS_TREE_CYCS + (17 + 3 * ORACLE_QUERY_RISCV_CYCLES) +
  4 * SIGN_HT_LAYER_CYCS + SIGN_P6_CYCS

set_option maxHeartbeats 800000 in
theorem sign_runs (sk : SecretKey) (msg : Message) :
    RunsP signImage (initialState submission .sign (sk, msg))
      (signSpec sk msg)
      (fun res s' =>
        fetch signImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧
        match res with
        | none => s'.getReg .x10 = 1#64
        | some sig => s'.getReg .x10 = 0#64 ∧ readBuffer s' 80 SIG_BYTES = encodeSig sig)
      SIGN_MAX_STEPS SIGN_MAX_CYCS := by
  have hspec :
      signSpec sk msg =
      ((signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0) >>= fun topLeaves =>
          merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0 >>= fun topTree =>
            hashNode (qPrfMsg sk msg) >>= fun r =>
              queryH (qPrehash topTree.1 msg) >>= fun mHash =>
                pure (topLeaves, r, mHash)) >>= fun p1 =>
        grindPow p1.2.1 p1.2.2 >>= fun gres =>
          match gres with
          | none => pure none
          | some (gCtr, dig) =>
            let pos := digestPos dig
            let tree0 := layerTree pos 0
            let leaf0 := layerLeaf pos 0
            forsTreesLoop tree0 leaf0 (fun t => digestForsIdx dig t.val) sk FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) >>= fun tres =>
              hashNode (qForsCompress tree0 leaf0 tres.1) >>= fun forsRoot =>
                signLayersLoop sk pos 4 0 forsRoot (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) >>= fun lres =>
                  match lres with
                  | none => pure none
                  | some (root4, wsigs4, auths4, wctrs4) =>
                    let leaf4 := layerLeaf pos 4
                    grindWots 4 0 leaf4 root4 >>= fun g4 =>
                      match g4 with
                      | none => pure none
                      | some (wctr4, d4) =>
                        wotsLeafGen 4 0 leaf4 sk (fun j => wotsDigit d4 j.val) >>= fun w4 =>
                          merkleReduce (qXmssNode 4 0) 7 0 p1.1 leaf4 >>= fun m4 =>
                            let wsigsFinal := Function.update wsigs4 ⟨4, by decide⟩ w4.2
                            let wctrsFinal := Function.update wctrs4 ⟨4, by decide⟩ wctr4
                            let authsFinal : (i : Fin HT_LAYERS) → Fin (layerHp i.val) → Node := fun i =>
                              if heq : i = ⟨4, by decide⟩ then heq ▸ m4.2 else auths4 i
                            pure (some {
                              r := p1.2.1, forsSk := tres.2.1, forsAuth := tres.2.2,
                              wotsSig := wsigsFinal, htAuth := authsFinal, gCtr := gCtr, wctr := wctrsFinal
                            })) := by
    unfold signSpec forsSign
    simp only [bind_assoc, pure_bind]
    apply congrArg (Bind.bind (signTopLeavesLoop sk (2 ^ 7) 0 (fun _ => 0)))
    funext topLeaves
    apply congrArg (Bind.bind (merkleReduce (qXmssNode 4 0) 7 0 topLeaves 0))
    funext topTree
    apply congrArg (Bind.bind (hashNode (qPrfMsg sk msg)))
    funext r
    apply congrArg (Bind.bind (queryH (qPrehash topTree.1 msg)))
    funext mHash
    apply congrArg (Bind.bind (grindPow r mHash))
    funext gres; cases gres with
    | none => rfl
    | some p =>
      rcases p with ⟨gCtr, dig⟩
      simp only [bind_assoc, pure_bind]
      apply congrArg (Bind.bind (forsTreesLoop (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0)
        (fun t => digestForsIdx dig t.val) sk FORS_TREES 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0)))
      funext tres
      apply congrArg (Bind.bind (hashNode (qForsCompress (layerTree (digestPos dig) 0) (layerLeaf (digestPos dig) 0) tres.1)))
      funext forsRoot
      apply congrArg (Bind.bind (signLayersLoop sk (digestPos dig) 4 0 forsRoot (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)))
      funext lres; cases lres with
      | none => rfl
      | some q =>
        rcases q with ⟨root4, wsigs4, auths4, wctrs4⟩
        apply congrArg (Bind.bind (grindWots 4 0 (layerLeaf (digestPos dig) 4) root4))
        funext g4; cases g4 with | none => rfl | some q4 => rfl
  rw [hspec]
  rw [show SIGN_MAX_STEPS = SIGN_P1_STEPS + (SIGN_P2_STEPS + (FORS_TREES * SIGN_FORS_TREE_STEPS + (18 + (4 * SIGN_HT_LAYER_STEPS + SIGN_P6_STEPS)))) by
        dsimp [SIGN_MAX_STEPS]; omega,
      show SIGN_MAX_CYCS = SIGN_P1_CYCS + (SIGN_P2_CYCS + (FORS_TREES * SIGN_FORS_TREE_CYCS + ((17 + 3 * ORACLE_QUERY_RISCV_CYCLES) + (4 * SIGN_HT_LAYER_CYCS + SIGN_P6_CYCS)))) by
        dsimp [SIGN_MAX_CYCS]; omega]
  refine RunsP.bind (sign_phase1_runs sk msg) ?_
  intro p1 sp1 hsp1
  rcases p1 with ⟨topLeaves, r, mHash⟩
  rcases hsp1 with ⟨hsp1_pc, hsp1_gp, hsp1_sp, hsin1, htl1, hr1_0, hr1_1, hq1_1, hm1_0, hm1_1, hm1_2, hm1_3⟩
  refine RunsP.bind (sign_phase2_runs r mHash sp1 hsp1_pc hsp1_gp hsp1_sp hr1_0 hr1_1 hq1_1 hm1_0 hm1_1 hm1_2 hm1_3) ?_
  intro gres sp2 hsp2
  cases gres with
  | none =>
    exact (RunsP.ret hsp2).conseq (fun _ _ h => h) (by omega) (by omega)
  | some p2 =>
    rcases p2 with ⟨gCtr, dig⟩
    rcases hsp2 with ⟨hsp2_pc, hsp2_gp, hsp2_sp, hsp2_s3, hsp2_s4, hsp2_s5, hsp2_s6, hsp2_s7, hsp2_s8, hsp2_s9, hsp2_s11, hsp2_tlo, hsp2_thi, hsp2_out⟩
    set pos := digestPos dig
    have hpos_lt : pos < 2 ^ HT_HEIGHT := by unfold pos digestPos; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hpos_64 : pos < 2 ^ 64 := lt_trans hpos_lt (by unfold HT_HEIGHT; decide)
    set tree0 := layerTree pos 0
    set leaf0 := layerLeaf pos 0
    have htr0_lt : tree0 < 2 ^ 64 := by
      unfold tree0 layerTree; simp; rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos_64
    have hlf0_lt : leaf0 < 512 := by unfold leaf0 layerLeaf; simp; exact Nat.mod_lt _ (by decide)
    have hsin2 : SignInputsMem sk msg sp2 := hsin1.of_memAgree hsp2_out fun a ha =>
      ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega⟩
    have hft := sign_fors_tree_loop sk msg dig tree0 leaf0 htr0_lt hlf0_lt FORS_TREES 0 (by decide) (by decide)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) sp2 hsp2_pc hsp2_gp hsp2_sp hsp2_s3 hsp2_s4 hsp2_s5 hsp2_s6
      (by simpa [Nat.mul_zero, BitVec.ushiftRight_zero] using hsp2_s7)
      (by simpa [Nat.mul_zero, BitVec.ushiftRight_zero] using hsp2_s8)
      hsp2_s11 hsin2 (fun i hi => absurd hi (Nat.not_lt_zero i.val))
    refine RunsP.bind hft ?_
    intro tres sp3 hsp3
    rcases hsp3 with ⟨hsp3_pc, hsp3_gp, hsp3_sp, hsp3_s3, hsp3_s4, hsp3_s9, hsp3_s11, hsp3_fors, hsp3_out⟩
    have hp4t := sign_phase4_tail tree0 leaf0 htr0_lt hlf0_lt tres.1 sp3 hsp3_pc hsp3_gp hsp3_s3 hsp3_s4
      (fun i => ⟨(hsp3_fors i).1, (hsp3_fors i).2.1⟩)
    refine RunsP.bind hp4t ?_
    intro forsRoot sp4 hsp4
    rcases hsp4 with ⟨hsp4_pc, hsp4_gp, hsp4_s3, hsp4_c0, hsp4_c1, hsp4_reg, hsp4_out⟩
    have hsp4_out1 : MemAgree (fun a => OutsideSignScratch a ∧ Outside 96 2112 a ∧ Outside 0x2080 0x20B0 a) sp1 sp4 := fun a ha => by
      rw [hsp4_out a ⟨ha.1.1, ha.1.2.1, by have := ha.2.2; dsimp [Outside] at this ⊢; omega⟩,
          hsp3_out a ⟨ha.1, ha.2.1⟩,
          hsp2_out a ⟨ha.1.1, by have := ha.2.2; dsimp [Outside] at this ⊢; omega⟩]
    have hsp4_tlo : sp4.getMem 0x2080#64 = tailLoOf gCtr (fun _ => 0) 0 := by
      rw [hsp4_out 0x2080#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide, by dsimp [Outside]; decide⟩,
          hsp3_out 0x2080#64 ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide,
            by dsimp [Outside, MERKLE_BUF_BASE]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, by dsimp [Outside]; decide⟩,
          hsp2_tlo, tailLoOf_zero]
    have hsp4_thi : sp4.getMem 0x2088#64 = tailHiOf (fun _ => 0) 0 := by
      rw [hsp4_out 0x2088#64 ⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide, by dsimp [Outside]; decide⟩,
          hsp3_out 0x2088#64 ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; decide, by dsimp [Outside]; decide,
            by dsimp [Outside, MERKLE_BUF_BASE]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩, by dsimp [Outside]; decide⟩,
          hsp2_thi, tailHiOf_zero]
    have hht := sign_ht_layers_loop sk msg pos hpos_lt gCtr 4 0 (by decide) (by decide)
      forsRoot (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) sp4 hsp4_pc hsp4_gp
      (by rw [hsp4_reg rSp (by simp), hsp3_sp]) hsp4_s3
      (by rw [hsp4_reg rS9 (by simp), hsp3_s9, hsp2_s9]; simp)
      (by rw [hsp4_reg rS11 (by simp), hsp3_s11])
      hsp4_c0 hsp4_c1 hsp4_tlo hsp4_thi
      (hsin1.of_memAgree hsp4_out1 (fun a ha => ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩))
      (fun i hi => absurd hi (Nat.not_lt_zero i.val))
    refine RunsP.bind hht ?_
    intro lres sp5 hsp5
    cases lres with
    | none =>
      exact (RunsP.ret hsp5).conseq (fun _ _ h => h) (by omega) (by omega)
    | some q =>
      rcases q with ⟨root4, wsigs4, auths4, wctrs4⟩
      rcases hsp5 with ⟨hsp5_pc, hsp5_gp, hsp5_sp, hsp5_s9, hsp5_s11, hsp5_c0, hsp5_c1, hsp5_tlo, hsp5_thi, hsp5_ht4, hsp5_out⟩
      have hpres_low : ∀ m : Nat, m < 2112 → sp5.getMem (BitVec.ofNat 64 m) = sp3.getMem (BitVec.ofNat 64 m) := fun m hm => by
        rw [hsp5_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                           exact ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩),
            hsp4_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                           exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩)]
      have hpres_sp1 : ∀ m : Nat, (m < 96 ∨ (0x4000 ≤ m ∧ m < 0x4800)) →
          sp5.getMem (BitVec.ofNat 64 m) = sp1.getMem (BitVec.ofNat 64 m) := fun m hm => by
        rw [hsp5_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                           exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega,
                                   by dsimp [Outside, MERKLE_BUF_BASE]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩,
                                  by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩),
            hsp4_out1 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside]; omega,
                                    by dsimp [Outside, MERKLE_BUF_BASE]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩,
                                   by dsimp [Outside]; omega, by dsimp [Outside]; omega⟩)]
      exact sign_phase6_runs sk msg topLeaves r tres.2.1 tres.2.2 pos hpos_lt gCtr root4 wsigs4 auths4 wctrs4
        sp5 hsp5_pc hsp5_gp hsp5_sp hsp5_s9 hsp5_s11 hsp5_c0 hsp5_c1 hsp5_tlo hsp5_thi
        (hsin1.of_memAgree (fun a ha => by simpa [BitVec.ofNat_toNat] using hpres_sp1 a.toNat (Or.inl (by omega))) (fun _ h => h))
        (fun i => by have hi := i.isLt; rw [hpres_sp1 _ (Or.inr (by omega)), hpres_sp1 _ (Or.inr (by omega))]; exact htl1 i)
        ⟨by rw [hpres_sp1 80 (Or.inl (by decide)), hr1_0], by rw [hpres_sp1 88 (Or.inl (by decide)), hr1_1]⟩
        (fun t => by have ht := t.isLt; dsimp [FORS_TREES] at ht; rw [hpres_low _ (by omega), hpres_low _ (by omega)]; exact ⟨(hsp3_fors t).2.2.1, (hsp3_fors t).2.2.2.1⟩)
        (fun t h => by have ht := t.isLt; have hh := h.isLt; dsimp [FORS_TREES, FORS_HEIGHT] at ht hh
                       rw [hpres_low _ (by omega), hpres_low _ (by omega)]; exact (hsp3_fors t).2.2.2.2 h)
        hsp5_ht4

theorem sign_refines (sk : SecretKey) (msg : Message) :
    ((fun r => r.output) <$> submission.run .sign (sk, msg) = Option.map encodeSig <$> signSpec sk msg) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .sign (sk, msg))).compressions =
      evalBlocks hash (signSpec sk msg)) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT) := by
  have hlt_steps : SIGN_MAX_STEPS + 1 ≤ CYCLE_LIMIT := by
    dsimp [SIGN_MAX_STEPS, SIGN_P1_STEPS, SIGN_P2_STEPS, SIGN_P6_STEPS,
      SIGN_TOP_LEAF_STEPS, SIGN_POW_ITER_STEPS, SIGN_FORS_TREE_STEPS, SIGN_FORS_PAIR_STEPS,
      SIGN_HT_LAYER_STEPS, SIGN_XMSS_LEAF_STEPS, WLG_MAX_STEPS, WLG_PAIR_STEPS,
      GW_MAX_STEPS, GW_ITER_STEPS, POW_MAX_CTR, WOTS_MAX_CTR, FORS_TREES, FORS_HEIGHT, CYCLE_LIMIT]
    omega
  have hlt_cycs : SIGN_MAX_CYCS + 1 < CYCLE_LIMIT := by
    dsimp [SIGN_MAX_CYCS, SIGN_P1_CYCS, SIGN_P2_CYCS, SIGN_P6_CYCS,
      SIGN_TOP_LEAF_CYCS, SIGN_POW_ITER_CYCS, SIGN_FORS_TREE_CYCS, SIGN_FORS_PAIR_CYCS,
      SIGN_HT_LAYER_CYCS, SIGN_XMSS_LEAF_CYCS, WLG_MAX_CYCS, WLG_PAIR_CYCS,
      GW_MAX_CYCS, GW_ITER_CYCS, POW_MAX_CTR, WOTS_MAX_CTR, FORS_TREES, FORS_HEIGHT,
      ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT]
    omega
  have h := RunsP.halt (sub := submission) (p := .sign) (input := (sk, msg))
    (outFn := Option.map encodeSig) (sign_runs sk msg) hlt_steps fun res s' ⟨hf, hx5, hres⟩ => by
      refine ⟨hf, hx5, ?_, ?_⟩
      · intro hx10
        cases res with
        | none => rw [hres] at hx10; exact absurd hx10 (by decide)
        | some sig => simp [readOutput, submission, candidateLayout, candidateSizes, hres.2]; rfl
      · intro hx10
        cases res with
        | none => rfl
        | some sig => exact absurd hres.1 hx10
  exact ⟨h.1, h.2.1, fun hash => lt_of_le_of_lt (h.2.2 hash) hlt_cycs⟩

end ShrincsGolfCandidate.RiscvSignProof
