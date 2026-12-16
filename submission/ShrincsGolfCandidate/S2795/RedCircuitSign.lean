-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-!
# The circuit is the scheme: signed pairs and carried nodes (`RedCircuitSign.lean`)

`msgPair`, `auth0Site` and `l3CarryOf` are what `signLayerM` and `signLoopM` use: the pair that a leaf signs, the lowest path node, and the
part of the top sibling that the message digest carries.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

variable {v : CircuitVals}

/-- Tree of layer `l` on the route of `p`. -/
def treeAt (l : Fin 4) (p : HTPos) : TreeN l.val := ⟨htTree l.val p.nat, htTree_lt l.isLt p.nat_lt⟩

theorem htVal_eq (l : Fin 4) (tree : TreeN l.val) {k i : Nat} (hk : k ≤ htHeight l.val) (hi : i < htWidth l.val k) :
    htVal v l tree k i = labelNode v (.inr (htNode l tree k i hk hi)) := dif_pos ⟨hk, hi⟩

/-- A leaf of layer 1, 2 or 3 signs the top pair of the tree below it. -/
theorem msgPair_succ (p : HTPos) (l : Nat) (hl : l < 3) : msgPair v (wotsLeafAt ⟨l + 1, by omega⟩ p) =
    (htVal v ⟨l, by omega⟩ (treeAt ⟨l, by omega⟩ p) (htHeight l - 1) 0, htVal v ⟨l, by omega⟩ (treeAt ⟨l, by omega⟩ p) (htHeight l - 1) 1) := by
  have hw := htWidth_top l
  have hb := below_wotsLeafAt_succ p hl
  have key : ∀ (b : Fin 2) (t : Nat) (ht : t < 2 ^ htTreeBits l) (hk : htHeight l - 1 ≤ htHeight l) (hi : b.val < htWidth l (htHeight l - 1)), t = htTree l p.nat →
      labelNode v (.inr (htNode ⟨l, by omega⟩ ⟨t, ht⟩ (htHeight l - 1) b.val hk hi)) = htVal v ⟨l, by omega⟩ (treeAt ⟨l, by omega⟩ p) (htHeight l - 1) b.val := by
    intro b t ht hk hi e; subst e; exact (htVal_eq _ _ hk hi).symm
  unfold msgPair msgChild
  have hn : ¬ (wotsLeafAt ⟨l + 1, by omega⟩ p).l.val = 0 := Nat.succ_ne_zero l
  rw [dif_neg hn, dif_neg hn]
  exact Prod.ext (key 0 _ _ _ _ hb) (key 1 _ _ _ _ hb)

/-- A leaf of layer 0 signs the top pair of its few-time instance. -/
theorem msgPair_zero (p : HTPos) : msgPair v (wotsLeafAt 0 p) =
    (ownerVal v (posFin p) (p.uLog - 1) 0, ownerVal v (posFin p) (p.uLog - 1) 1) := by
  have key : ∀ (b : Fin 2) (pos : PosN) (hk : posULog pos.val - 1 ≤ posULog pos.val - 1) (hi : b.val < 2 ^ (posULog pos.val - (posULog pos.val - 1))), pos = posFin p →
      labelNode v (.inr (ownerNode pos (posULog pos.val - 1) b.val hk hi)) = ownerVal v (posFin p) (p.uLog - 1) b.val := by
    intro b pos hk hi e; subst e
    have hL : posULog (posFin p).val = p.uLog := posULog_nat p
    rw [← hL]; unfold ownerVal; rw [dif_pos ⟨hk, hi⟩]
  have hb : ∀ hp : (wotsLeafAt 0 p).below < 2 ^ 37, (⟨(wotsLeafAt 0 p).below, hp⟩ : PosN) = posFin p := fun _ => Fin.ext (below_wotsLeafAt_zero p)
  unfold msgPair msgChild
  rw [dif_pos (show (wotsLeafAt 0 p).l.val = 0 from rfl), dif_pos (show (wotsLeafAt 0 p).l.val = 0 from rfl)]
  exact Prod.ext (key 0 _ _ _ (hb _)) (key 1 _ _ _ (hb _))

/-- Entry `j` of the path of leaf `lf` in a finished tree. -/
theorem authPath_getD (l : Fin 4) (tree : TreeN l.val) {lf j : Nat} (hf : lf < htN l.val) (hj : j < htHeight l.val - shallow l.val lf) :
    (authPath ((List.range (htHeight l.val)).map (htRow v l tree)) l.val lf).getD j 0 =
      htVal v l tree (shallow l.val lf + j) (leafIdx l.val lf / 2 ^ j ^^^ 1) := by
  have hi := leafIdx_lt hf
  have hs := shallow_le l.val lf
  unfold authPath
  rw [getD_map_range _ _ hj]
  refine getD_rows l tree (by omega) ?_
  have hlt : ∀ j, shallow l.val lf + j < htHeight l.val → leafIdx l.val lf / 2 ^ j < htWidth l.val (shallow l.val lf + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hi
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [htWidth_eq (by omega)] at h1
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      refine lt_of_lt_of_le (by omega : _ < htCalls l.val (shallow l.val lf + j)) ?_
      rcases Nat.eq_zero_or_pos (shallow l.val lf + j) with h0 | h0
      · rw [← Nat.add_assoc, h0, htWidth_one]; exact Nat.le_add_right _ _
      · rw [← Nat.add_assoc, htWidth_succ (by omega)]
  have h := hlt j (by omega)
  rw [htWidth_eq (by omega)] at h ⊢
  exact xor_one_lt h

/-- The lowest path node is `auth0Site`. -/
theorem authPath_auth0 (w : WotsLeaf) :
    (authPath ((List.range (htHeight w.l.val)).map (htRow v w.l w.tree)) w.l.val w.leaf.val).getD 0 0 = labelNode v (.inr (auth0Site w)) := by
  have hs := shallow_lt w.l.val w.leaf.val
  rw [authPath_getD w.l w.tree w.leaf.isLt (by omega)]
  simp only [Nat.add_zero, pow_zero, Nat.div_one]
  exact htVal_eq _ _ _ _

/-- In layers 0 to 2 that node is the neighbour leaf, which `signLayerM` computes first. -/
theorem auth0_leaf (w : WotsLeaf) (hl : w.l.val < 3) : labelNode v (.inr (auth0Site w)) = leafVal v w.l w.tree (w.leaf.val ^^^ 1) := by
  obtain ⟨l, tree, lf⟩ := w
  have hf := lf.isLt
  have h4 : htDeep l.val % 4 = 0 ∧ htN l.val % 2 = 0 := by
    have : ∀ l < 3, htDeep l % 4 = 0 ∧ htN l % 2 = 0 := by decide
    exact this _ hl
  have hx := xor_one_eq lf.val
  have e1 : lf.val ^^^ 1 < htN l.val := by rw [hx]; split_ifs <;> omega
  have e2 : shallow l.val (lf.val ^^^ 1) = shallow l.val lf.val := by unfold shallow; rw [hx]; split_ifs <;> omega
  have e3 : leafIdx l.val (lf.val ^^^ 1) = leafIdx l.val lf.val ^^^ 1 := by
    rw [xor_one_eq (leafIdx l.val lf.val)]; unfold leafIdx; rw [hx]; split_ifs <;> omega
  rw [← htVal_leaf l tree e1, e2, e3]
  exact (htVal_eq _ _ _ _).symm

/-- The top sibling of leaf `lf3`, and its carried part. -/
theorem topSib_rows {lf3 : Nat} (hf : lf3 < htN 3) : topSib ((List.range 9).map (htRow v 3 ⟨0, by decide⟩)) lf3 =
    labelNode v (.inr (topChild (if topHalf lf3 = 0 then 1 else 0))) := by
  have hs := shallow_le 3 lf3
  have hi := leafIdx_lt hf
  have hlast : ∀ L : List Node, L.getLastD 0 = L.getD (L.length - 1) 0 := by
    intro L; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have hlen : (authPath ((List.range 9).map (htRow v 3 ⟨0, by decide⟩)) 3 lf3).length = 9 - shallow 3 lf3 := by
    unfold authPath; rw [List.length_map, List.length_range]; rfl
  have hg := authPath_getD (v := v) 3 ⟨0, by decide⟩ (j := 8 - shallow 3 lf3) hf (by change _ < 9 - shallow 3 lf3; omega)
  have hh : topHalf lf3 < 2 := by
    have hw : leafIdx 3 lf3 < 2 ^ (9 - shallow 3 lf3) := by
      refine lt_of_lt_of_le hi ?_
      unfold shallow; split_ifs <;> decide
    unfold topHalf
    apply Nat.div_lt_of_lt_mul; rw [← pow_succ]; rwa [show 8 - shallow 3 lf3 + 1 = 9 - shallow 3 lf3 by omega]
  have hg' : (authPath ((List.range 9).map (htRow v 3 ⟨0, by decide⟩)) 3 lf3).getD (8 - shallow 3 lf3) 0 = htVal v 3 ⟨0, by decide⟩ 8 (topHalf lf3 ^^^ 1) := by
    rw [show (8 : Nat) = shallow 3 lf3 + (8 - shallow 3 lf3) by omega, Nat.add_sub_cancel_left]; exact hg
  unfold topSib
  rw [hlast, hlen, show 9 - shallow 3 lf3 - 1 = 8 - shallow 3 lf3 by omega, hg']
  generalize topHalf lf3 = t at hh
  interval_cases t
  · exact htVal_eq 3 _ (by decide) (by decide)
  · exact htVal_eq 3 _ (by decide) (by decide)

theorem l3CarryOf_eq {lf3 : Nat} (hf : lf3 < htN 3) :
    (authTopStrip (topSib ((List.range 9).map (htRow v 3 ⟨0, by decide⟩)) lf3)).2 = l3CarryOf v lf3 := by rw [topSib_rows hf]; rfl

end ShrincsGolfCandidate.S2795.Red
