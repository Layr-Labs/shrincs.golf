import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.UnsentPlantEval

/-! # The signer on the planted hash when three counters are not sent (`UnsentSignBase.lean`): places, siblings, single calls -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)

theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  obtain ⟨h0, h1, h2, h3⟩ := HTPos.lt p
  have e1 : htLeaf 1 p.nat = p.lf1.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 9 % 2 ^ 10 = _; omega
  have e3 : htLeaf 3 p.nat = p.lf3.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 28 % 2 ^ 9 = _; omega
  unfold posULog; rw [e1, e3]; rfl
theorem posU_nat (p : HTPos) : posU (posFin p).val = p.U := by unfold posU; rw [show (posFin p).val = p.nat from rfl, posULog_nat]; rfl

theorem xor_one (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h]; exact Nat.xor_one_of_even (Nat.even_iff.2 h)
  · rw [if_neg (by omega)]; exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)

/-- The sibling leaf, by its number and by its index in the tree. -/
theorem sibLeaf {l lf : Nat} (hl : l < 4) (h : lf < htN l) : lf ^^^ 1 < htN l ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 := by
  have e : htDeep l % 4 = 0 ∧ htN l % 2 = 0 ∧ htDeep l ≤ htN l := by interval_cases l <;> decide
  unfold leafAtIdx shallow leafIdx
  rw [xor_one lf]
  split_ifs <;> first | omega | (exfalso; assumption) | (rw [xor_one]; split_ifs <;> omega)

/-! ### Subtrees -/

theorem sub_zero (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  exact (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (PkE.below_zero p)))
theorem sub_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).sub = .ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree := by
  exact (dif_neg (Nat.succ_ne_zero l)).trans (congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (PkE.below_succ p hl)))
theorem top_tree (p : HTPos) : STree.ht 3 (wotsLeafAt 3 p).tree = topTree := by
  have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
  exact congrArg (STree.ht 3) (Fin.ext (Nat.lt_one_iff.1 h))

/-- **The signer's search in tree `l` is `realU` of the leaf above**, once the leaf tips have their honest values. -/
theorem search_real (v : CircuitVals) (sr : SrchTab) (p : HTPos) {l : Nat} (hl : l < 3) :
    fullU (upCtx (htCtx l (htTree l p.nat) (tipsVals v ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
      (accU (skipOK (l + 1)) (l + 1) (auth0CarryOf sr (wotsLeafAt ⟨l + 1, by omega⟩ p))) (htShape l) (htHeight l) =
    realU (skipOK (l + 1)) v sr (wotsLeafAt ⟨l + 1, by omega⟩ p) := by
  unfold realU ctxU
  rw [sub_succ p hl]
  rfl

/-! ### Single calls -/

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_prf (c : PrfCall) : planted sk t base (prfQuery (skSeedOf sk) c) = t (.prf c) := PlantU.planted_key sk t base (k := .prf c) rfl
theorem planted_msg (m : Message) : planted sk t base (wirePrfMsg (skPrfOf sk) m) = t (.msg m) := PlantU.planted_key sk t base (k := .msg m) rfl

theorem planted_hMsg (r : RVal) (m : Message) : planted sk t base (wireHMsg96 r m) = base (wireHMsg96 r m) := by
  refine (plan sk).plant_none (fun k hk => ?_) base
  have ht := PkACD.queryTag_keyLoc hk
  rw [show S2795.Wire.queryTag (wireHMsg96 r m) = TAG_H_MSG from S2795.Wire.queryTag_wireHMsg (r.setWidth 97) m] at ht
  rcases ht with ht | ⟨-, ht⟩
  · cases k <;> (dsimp only [PkACD.keyTag] at ht; exact absurd ht (by decide))
  · exact absurd ht (by decide)
end

end ShrincsGolfCandidate.S2769.Red.SignU
