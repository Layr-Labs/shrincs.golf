import ShrincsGolfCandidate.Match.RedBillDet1
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.Match.UnsentPlantEval

/-! # The signer on the planted hash when three counters are not sent (`UnsentSignBase.lean`): places, siblings, single calls -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)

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

theorem auth0Site_eq (w : WotsLeaf) : auth0Site w = .htLeaf w.l w.tree ⟨w.leaf.val ^^^ 1, (sibLeaf w.l.isLt w.leaf.isLt).1⟩ := dif_pos _

theorem leafVals_at (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) {lf : Nat} (h : lf < htN l.val) :
    (leafVals v l tree).getD lf 0 = labelNode v (.inr (.htLeaf l tree ⟨lf, h⟩)) := by
  rw [PkACD.leafVals_eq, S2795.Red.getD_map_range _ _ h]; unfold PkACD.leafVal; rw [dif_pos h]
theorem leafVals_sib (v : CircuitVals) (w : WotsLeaf) :
    (leafVals v w.l w.tree).getD (leafAtIdx w.l.val (shallow w.l.val w.leaf.val) (leafIdx w.l.val w.leaf.val ^^^ 1)) 0 = labelNode v (.inr (auth0Site w)) := by
  obtain ⟨h1, h2⟩ := sibLeaf w.l.isLt w.leaf.isLt
  rw [h2, auth0Site_eq, leafVals_at v w.l w.tree h1]

/-! ### Subtrees -/

theorem sub_zero (p : HTPos) : (wotsLeafAt 0 p).sub = .fts (posFin p) := by
  exact (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (PkE.below_zero p)))
theorem sub_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).sub = .ht ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree := by
  exact (dif_neg (Nat.succ_ne_zero l)).trans (congrArg (STree.ht ⟨l, by omega⟩) (Fin.ext (PkE.below_succ p hl)))
theorem top_tree (p : HTPos) : STree.ht 3 (wotsLeafAt 3 p).tree = topTree := by
  have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
  exact congrArg (STree.ht 3) (Fin.ext (Nat.lt_one_iff.1 h))

/-- The top sibling does not depend on the leaves. -/
theorem topSib_nds (n n' : List Node) (p : VT × VT) (lf : Nat) : topSib ⟨n, p⟩ lf = topSib ⟨n', p⟩ lf := by
  have hr : ∃ b bs, leafRoute 3 lf = b :: bs := by
    have hl : (leafRoute 3 lf).length ≠ 0 := by
      unfold leafRoute route; rw [List.length_map, List.length_reverse, List.length_range]
      unfold pathLen shallow; split_ifs <;> decide
    exact List.exists_cons_of_ne_nil fun h => hl (by rw [h]; rfl)
  obtain ⟨b, bs, e⟩ := hr
  unfold topSib authPath
  dsimp only
  rw [e]; unfold openPair; dsimp only
  rw [← List.cons_append, ← List.cons_append]
  simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, Option.some_or]

/-- **The signer's search in tree `l` is `realU` of the leaf above**, once the leaves have their honest values. -/
theorem search_real (v : CircuitVals) (p : HTPos) {l : Nat} (hl : l < 3) :
    fullU (upCtx (htCtx l (htTree l p.nat) (leafVals v ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree)) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
      (accU (skipOK (l + 1)) (l + 1) (auth0CarryOf v (wotsLeafAt ⟨l + 1, by omega⟩ p))) (htShape l) (htHeight l) =
    realU (skipOK (l + 1)) v (wotsLeafAt ⟨l + 1, by omega⟩ p) := by
  unfold realU ctxU
  rw [sub_succ p hl]
  rfl

/-! ### Single calls -/

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_prf (c : PrfCall) : planted sk t base (prfQuery (skSeedOf sk) c) = t (.prf c) := PlantU.planted_key sk t base (k := .prf c) rfl
theorem planted_msg (m : Message) : planted sk t base (wirePrfMsg (skPrfOf sk) m) = t (.msg m) := PlantU.planted_key sk t base (k := .msg m) rfl

/-- A counter that the signer asks for at layer 0, at the honest pair. -/
theorem planted_wots {w : WotsLeaf} (h0 : w.l.val = 0) {c : Nat} {p : Node × Node} (hp : msgPair t.sr w = some p) (h : Reads w.l.val (t.raw w) c) :
    planted sk t base (wotsQuery w c p.1 p.2) = shiftAns w.l (auth0CarryOf t.vals w) (t.raw w c) := by
  have hc : c % 2 ^ 24 = c := Nat.mod_eq_of_lt (lt_of_lt_of_le h.1 ((by decide : ∀ l < 4, htMaxCtr l ≤ 2 ^ 24) _ w.l.isLt))
  refine PlantU.planted_key sk t base (k := .wots w (S2795.Red.ctrN c)) ?_
  dsimp only [keyLoc]
  rw [show (S2795.Red.ctrN c).val = c from hc, if_pos ⟨h0, h⟩, hp]; rfl

theorem planted_hMsg (r : RVal) (m : Message) : planted sk t base (wireHMsg r m) = base (wireHMsg r m) := by
  refine (plan sk).plant_none (fun k hk => ?_) base
  have ht := PkACD.queryTag_keyLoc hk
  rw [S2795.Wire.queryTag_wireHMsg] at ht
  rcases ht with ht | ⟨-, ht⟩
  · cases k <;> (dsimp only [PkACD.keyTag] at ht; exact absurd ht (by decide))
  · exact absurd ht (by decide)
end

end ShrincsGolfCandidate.S2769.Red.SignU
