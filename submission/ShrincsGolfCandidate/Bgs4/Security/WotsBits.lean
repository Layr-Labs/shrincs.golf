import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# WOTS carry: bit bookkeeping for the verifier's accumulator and the restored node

The verifier reads the carried field of layer `l` (`WotsCarry.wotsRest l a ⊆ wSel l`) and ors it into an
accumulator, which holds the fields of the layers below (`Flt l`). At the top layer the restored node
`wcOr (p.merkle 40) acc` is bound to the canonical `auth[3][8]`; these lemmas move that equality back to every
layer's field.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WotsBits

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.WotsCarry

@[simp] theorem z64 (j : Nat) : (0 : BitVec 64).getLsbD j = false := by simp

/-- First node-word bit of layer `l`'s field (`62` past the last layer). -/
def wStart : Nat → Nat
  | 0 => 16
  | 1 => 27
  | 2 => 38
  | 3 => 50
  | _ => 62

/-- The fields of the layers below `l`: node-word bits `[16, wStart l)`. -/
def Flt (l : Nat) : BitVec 64 := (BitVec.allOnes (wStart l - 16)).setWidth 64 <<< 16

theorem wStart_ge (l : Nat) : 16 ≤ wStart l := by unfold wStart; split <;> omega
theorem wStart_le (l : Nat) : wStart l ≤ 62 := by unfold wStart; split <;> omega

theorem Flt_getLsbD (l j : Nat) : (Flt l).getLsbD j = decide (16 ≤ j ∧ j < wStart l) := by
  have h1 := wStart_ge l; have h2 := wStart_le l
  unfold Flt
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hj : 16 ≤ j ∧ j < wStart l
  · have a1 : j < 64 := by omega
    have a2 : ¬ j < 16 := by omega
    have a3 : j - 16 < 64 := by omega
    have a4 : j - 16 < wStart l - 16 := by omega
    rw [decide_eq_true hj, decide_eq_true a1, decide_eq_false a2, decide_eq_true a3, decide_eq_true a4]; rfl
  · rw [decide_eq_false hj]
    by_cases h16 : j < 16
    · rw [decide_eq_true h16]; simp
    · have a4 : ¬ j - 16 < wStart l - 16 := by omega
      rw [decide_eq_false a4]; simp

theorem wSel_getLsbD' {l : Nat} (hl : l < 4) (j : Nat) :
    (wSel l).getLsbD j = decide (wStart l ≤ j ∧ j < wStart (l + 1)) := by
  rw [wSel_getLsbD]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem rest_getLsbD_false {l : Nat} (hl : l < 4) (a : BitVec 256) {j : Nat}
    (hj : ¬ (wStart l ≤ j ∧ j < wStart (l + 1))) : (wotsRest l a).getLsbD j = false := by
  have h := congrArg (fun x : BitVec 64 => x.getLsbD j) (wotsRest_and_wSel l a)
  simp only [BitVec.getLsbD_and, wSel_getLsbD' hl, decide_eq_false hj, Bool.and_false] at h
  exact h.symm

theorem wStart_mono {l : Nat} (hl : l < 4) : wStart l < wStart (l + 1) := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- Bits of an accumulator inside the fields below `l`. -/
theorem acc_bits {l : Nat} {acc : BitVec 64} (hacc : acc &&& ~~~ Flt l = 0) {j : Nat}
    (hj : acc.getLsbD j = true) : 16 ≤ j ∧ j < wStart l := by
  have hj64 : j < 64 := by
    by_contra h64; rw [BitVec.getLsbD_of_ge acc j (by omega)] at hj; exact absurd hj (by decide)
  have := congrArg (fun y : BitVec 64 => y.getLsbD j) hacc
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, Flt_getLsbD, z64, hj, hj64, decide_true,
    Bool.true_and] at this
  by_contra hc
  rw [decide_eq_false hc] at this
  exact absurd this (by decide)

/-- Splitting the next accumulator into the accumulator below and this layer's field. -/
theorem acc_split {l : Nat} (hl : l < 4) {acc x : BitVec 64} {a : BitVec 256}
    (hacc : acc &&& ~~~ Flt l = 0) (heq : (acc ||| wotsRest l a) = x &&& Flt (l + 1)) :
    acc = x &&& Flt l ∧ wotsRest l a = x &&& wSel l := by
  have hm := wStart_mono hl
  have hs := wStart_ge l
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hq := congrArg (fun y : BitVec 64 => y.getLsbD j) heq
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Flt_getLsbD] at hq
    rw [BitVec.getLsbD_and, Flt_getLsbD]
    by_cases hr : 16 ≤ j ∧ j < wStart l
    · have hr' : 16 ≤ j ∧ j < wStart (l + 1) := ⟨hr.1, by omega⟩
      have hz : (wotsRest l a).getLsbD j = false := rest_getLsbD_false hl a (by omega)
      rw [hz, Bool.or_false, decide_eq_true hr', Bool.and_true] at hq
      rw [decide_eq_true hr, Bool.and_true, hq]
    · rw [decide_eq_false hr, Bool.and_false]
      cases hc : acc.getLsbD j
      · rfl
      · exact absurd (acc_bits hacc hc) hr
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hq := congrArg (fun y : BitVec 64 => y.getLsbD j) heq
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Flt_getLsbD] at hq
    rw [BitVec.getLsbD_and, wSel_getLsbD' hl]
    by_cases hr : wStart l ≤ j ∧ j < wStart (l + 1)
    · have hr' : 16 ≤ j ∧ j < wStart (l + 1) := ⟨by omega, hr.2⟩
      have ha : acc.getLsbD j = false := by
        cases hc : acc.getLsbD j
        · rfl
        · have := acc_bits hacc hc; omega
      rw [ha, Bool.false_or, decide_eq_true hr', Bool.and_true] at hq
      rw [decide_eq_true hr, Bool.and_true, hq]
    · rw [decide_eq_false hr, Bool.and_false]
      exact rest_getLsbD_false hl a hr

/-- The next accumulator stays within the fields below the next layer. -/
theorem acc_next {l : Nat} (hl : l < 4) {acc : BitVec 64} {a : BitVec 256} (hacc : acc &&& ~~~ Flt l = 0) :
    (acc ||| wotsRest l a) &&& ~~~ Flt (l + 1) = 0 := by
  have hm := wStart_mono hl
  have hs := wStart_ge l
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, Flt_getLsbD, z64, decide_eq_true hj,
    Bool.true_and]
  by_cases hr : 16 ≤ j ∧ j < wStart (l + 1)
  · rw [decide_eq_true hr]; simp
  · rw [decide_eq_false hr, Bool.not_false, Bool.and_true]
    have ha : acc.getLsbD j = false := by
      cases hc : acc.getLsbD j
      · rfl
      · have := acc_bits hacc hc; omega
    rw [ha, rest_getLsbD_false hl a (by omega)]; rfl

theorem Flt_zero : Flt 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j _; rw [Flt_getLsbD]; simp [wStart]

theorem zero_le_Flt (l : Nat) : (0 : BitVec 64) &&& ~~~ Flt l = 0 := by simp

theorem Flt_four : Flt 4 = CSEL := by
  apply BitVec.eq_of_getLsbD_eq; intro j _; rw [Flt_getLsbD, CSEL_getLsbD]; rfl

/-! ### The restored node -/

theorem nodeLo0_wcOr (n : Node) (acc : BitVec 64) : nodeLo0 (wcOr n acc) = nodeLo0 n ||| acc := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold nodeLo0 wcOr
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hj, decide_true,
    Bool.true_and, Nat.zero_add, show j < 129 by omega]

@[simp] theorem wcOrSig_r (p : ParsedSig) (acc : BitVec 64) : (wcOrSig p acc).r = p.r := rfl
@[simp] theorem wcOrSig_ctrsHt (p : ParsedSig) (acc : BitVec 64) : (wcOrSig p acc).ctrsHt = p.ctrsHt := rfl
@[simp] theorem wcOrSig_step1 (p : ParsedSig) (acc : BitVec 64) : (wcOrSig p acc).step1 = p.step1 := rfl
@[simp] theorem wcOrSig_chains (p : ParsedSig) (acc : BitVec 64) : (wcOrSig p acc).chains = p.chains := rfl

theorem wcOrSig_merkle_gc (p : ParsedSig) (acc : BitVec 64) :
    (wcOrSig p acc).merkle ⟨GC_SLOT, by decide⟩ = wcOr (p.merkle ⟨GC_SLOT, by decide⟩) acc := by
  simp [wcOrSig]

theorem wcOrSig_merkle_ne (p : ParsedSig) (acc : BitVec 64) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (wcOrSig p acc).merkle k = p.merkle k := by
  simp [wcOrSig, hk]

theorem htStep1Of_wcOrSig (p : ParsedSig) (acc : BitVec 64) (l : Nat) : htStep1Of (wcOrSig p acc) l = htStep1Of p l :=
  rfl

theorem htOthersOf_wcOrSig (p : ParsedSig) (acc : BitVec 64) (l : Nat) :
    htOthersOf (wcOrSig p acc) l = htOthersOf p l := rfl

theorem bgsNodesOf_wcOrSig (p : ParsedSig) (acc : BitVec 64) : bgsNodesOf (wcOrSig p acc) = bgsNodesOf p := by
  funext k
  unfold bgsNodesOf
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · have : (⟨k.val - 54, by unfold MERKLE_SLOTS; omega⟩ : Fin MERKLE_SLOTS).val ≠ GC_SLOT := by
      simp only [GC_SLOT]; omega
    exact wcOrSig_merkle_ne p acc this
  · rfl

/-- Layers `0..2` never read the carry slot `40`. -/
theorem htAuthOf_wcOrSig_lt3 (p : ParsedSig) (acc : BitVec 64) {l : Nat} (hl : l < 3) :
    htAuthOf (wcOrSig p acc) l = htAuthOf p l := by
  unfold htAuthOf
  apply List.map_congr_left
  intro i hi
  have hi' : i < htHeight l := List.mem_range.mp hi
  split_ifs with hb
  · have hne : (⟨htAuthBase l + i, hb⟩ : Fin MERKLE_SLOTS).val ≠ GC_SLOT := by
      show htAuthBase l + i ≠ 40
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
        simp only [htAuthBase, htHeight] at hi' ⊢ <;> omega
    exact wcOrSig_merkle_ne p acc hne
  · rfl

/-- The top restore: if the restored node equals `n'` and the slot held no carried bits, the accumulator is the
    carried part of `n'`'s low word. -/
theorem acc_of_restore {n n' : Node} {acc : BitVec 64} (hn : nodeLo0 n &&& CSEL = 0)
    (hacc : acc &&& ~~~ CSEL = 0) (heq : wcOr n acc = n') : acc = nodeLo0 n' &&& CSEL := by
  rw [← heq, nodeLo0_wcOr]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h1 := congrArg (fun y : BitVec 64 => y.getLsbD j) hn
  have h2 := congrArg (fun y : BitVec 64 => y.getLsbD j) hacc
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, z64, hj, decide_true, Bool.true_and] at h1 h2
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  revert h1 h2
  cases (nodeLo0 n).getLsbD j <;> cases acc.getLsbD j <;> cases CSEL.getLsbD j <;> simp

/-! ### The verifier's slot `40` before the restore -/

theorem gcSplice_getLsbD {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 62) (j : Nat) (hj : j < 62) :
    (gcSplice w c).getLsbD j = c.testBit j := by
  rw [BitVec.getLsbD, gcSplice_toNat hw hc, Nat.testBit_two_pow_mul_add _ hc, if_pos hj]

theorem nodeLo0_gcSplice_CSEL {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    nodeLo0 (gcSplice w c) &&& CSEL = 0 := by
  have hc' : c < 2 ^ 62 := lt_of_lt_of_le hc (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, CSEL_getLsbD, z64]
  by_cases hr : 16 ≤ j ∧ j < 62
  · rw [decide_eq_true hr, Bool.and_true]
    unfold nodeLo0
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, Nat.zero_add,
      gcSplice_getLsbD hw hc' j hr.2]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hr.1))
  · rw [decide_eq_false hr, Bool.and_false]

/-- Outside the carried bits `[16, 62)` the restore changes nothing. -/
theorem wcOr_getLsbD_out {n : Node} {acc : BitVec 64} (hacc : acc &&& ~~~ CSEL = 0) {j : Nat}
    (hj : ¬ (16 ≤ j ∧ j < 62)) : (wcOr n acc).getLsbD j = n.getLsbD j := by
  unfold wcOr
  rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hz : acc.getLsbD j = false := by
    by_cases hj64 : j < 64
    · have := congrArg (fun y : BitVec 64 => y.getLsbD j) hacc
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, CSEL_getLsbD, z64, hj64, decide_true,
        Bool.true_and, decide_eq_false hj, Bool.not_false, Bool.and_true] at this
      exact this
    · exact BitVec.getLsbD_of_ge acc j (by omega)
  rw [hz]; simp

theorem gcStrip_wcOr {n : Node} {acc : BitVec 64} (hacc : acc &&& ~~~ CSEL = 0) :
    gcStrip (wcOr n acc) = gcStrip n := by
  apply BitVec.eq_of_toNat_eq
  rw [gcStrip_toNat, gcStrip_toNat]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have := wcOr_getLsbD_out (n := n) hacc (j := i + 62) (by omega)
  simpa [BitVec.getLsbD] using this

theorem gcLow_wcOr {n : Node} {acc : BitVec 64} (hacc : acc &&& ~~~ CSEL = 0) : gcLow (wcOr n acc) = gcLow n := by
  unfold gcLow GC_BITS
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
    have := wcOr_getLsbD_out (n := n) hacc (j := i) (by omega)
    simpa [BitVec.getLsbD] using this
  · rw [decide_eq_false hi]; rfl

theorem gcStripSig_wcOrSig (p : ParsedSig) {acc : BitVec 64} (hacc : acc &&& ~~~ CSEL = 0) :
    gcStripSig (wcOrSig p acc) = gcStripSig p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  simp only [gcStripSig, wcOrSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk, if_pos hk, if_pos hk]; exact gcStrip_wcOr hacc
  · rw [if_neg hk, if_neg hk, if_neg hk]

theorem and_CSEL_le (x : BitVec 64) : (x &&& CSEL) &&& ~~~ CSEL = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, z64]
  cases x.getLsbD j <;> cases CSEL.getLsbD j <;> simp

end ShrincsGolfCandidate.Bgs4.Security.WotsBits
