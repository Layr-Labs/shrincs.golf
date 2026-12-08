import ShrincsGolfCandidate.S2795.RedCircuitSign
import ShrincsGolfCandidate.S2795.WotsProof

/-!
# Correctness: hypertree verifier (`CorrectHt.lean`)

From the circuit's chain values and path nodes, `verifyLayerM` computes the circuit's top pair; in layer 3 the root hash.
-/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

/-- A node and its neighbour, in order. -/
theorem order_nodes (f : Nat → Node) (idx : Nat) : order idx (f idx) (f (idx ^^^ 1)) = (f (2 * (idx / 2)), f (2 * (idx / 2) + 1)) := by
  unfold order
  rw [xor_one_eq]
  split_ifs with h0
  · rw [show 2 * (idx / 2) = idx by omega]
  · rw [show 2 * (idx / 2) + 1 = idx by omega, show 2 * (idx / 2) = idx - 1 by omega]

/-- Entry `j` of the path of leaf `lf`. -/
def pathVal (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (lf j : Nat) : Node :=
  htVal v l tree (shallow l.val lf + j) (leafIdx l.val lf / 2 ^ j ^^^ 1)

/-- The parent of a node is a hash call, and a node of the next height. -/
theorem parent_lt {l k idx : Nat} (hk : k < htHeight l) (hi : idx < htWidth l k) : idx / 2 < htCalls l k ∧ idx / 2 < htWidth l (k + 1) := by
  have hw := htWidth_eq hk
  have h1 : idx / 2 < htCalls l k := by omega
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [htWidth_one]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · rwa [htWidth_succ (by omega)]

theorem up_lt {l : Nat} : ∀ n {k idx : Nat}, k + n ≤ htHeight l → idx < htWidth l k → idx / 2 ^ n < htWidth l (k + n)
  | 0, _, _, _, hi => by simpa using hi
  | n + 1, k, idx, hk, hi => by
    have := up_lt n (k := k + 1) (by omega) (parent_lt (by omega) hi).2
    rwa [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + n = k + (n + 1) by omega] at this

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_parent (l : Fin 4) (tree : TreeN l.val) {k i : Nat} (hk : k < htHeight l.val) (hi : i < htCalls l.val k) :
    htVal v l tree (k + 1) i = merkleNodeOf (htNodeExtra l.val k)
      (evalWithAnswerFn h (htNodeHashM l.val tree.val i k (htVal v l tree k (2 * i)) (htVal v l tree k (2 * i + 1)))) := by
  have hw : i < htWidth l.val (k + 1) := by
    have := (parent_lt (idx := 2 * i) hk (by rw [htWidth_eq hk]; omega)).2
    rwa [Nat.mul_div_cancel_left _ Nat.two_pos] at this
  rw [eval_htNodeHashM ha l tree ⟨k, hk⟩ ⟨i, hi⟩]
  unfold htVal; rw [dif_pos ⟨hk, hw⟩]; simp only [htNode, dif_pos hi]; rfl

/-- The verifier climbs the circuit's nodes. -/
theorem eval_climb (l : Fin 4) (tree : TreeN l.val) : ∀ n k idx raw path, k + n ≤ htHeight l.val → idx < htWidth l.val k →
    (∀ j < n, path.getD j 0 = htVal v l tree (k + j) (idx / 2 ^ j ^^^ 1)) →
    evalWithAnswerFn h (htVerifyClimbM l.val tree.val n k idx (htVal v l tree k idx) raw path) =
      (htVal v l tree (k + n) (idx / 2 ^ n), if n = 0 then raw else
        evalWithAnswerFn h (htNodeHashM l.val tree.val (idx / 2 ^ n) (k + n - 1) (htVal v l tree (k + n - 1) (2 * (idx / 2 ^ n)))
          (htVal v l tree (k + n - 1) (2 * (idx / 2 ^ n) + 1))))
  | 0, k, idx, raw, path, _, _, _ => by simp [htVerifyClimbM]
  | n + 1, k, idx, raw, path, hk, hi, hp => by
    have hpar := parent_lt (by omega) hi
    have h0 := hp 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.add_zero] at h0
    have ih := fun raw => eval_climb l tree n (k + 1) (idx / 2) raw (path.drop 1) (by omega) hpar.2 (fun j hj => by
      have := hp (j + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + j = k + (j + 1) by omega, ← this]
      simp [List.getD_eq_getElem?_getD, Nat.add_comm])
    rw [htVerifyClimbM, h0, order_nodes (htVal v l tree k) idx]
    dsimp only
    rw [evalWithAnswerFn_bind, ← eval_parent ha l tree (by omega) hpar.1, ih, Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + n = k + (n + 1) by omega]
    refine Prod.ext rfl ?_
    dsimp only
    rw [if_neg (Nat.succ_ne_zero n)]
    split_ifs with hn
    · subst hn; simp
    · rfl

/-- What the verifier needs at layer `l`: a decoded word with its carry, and the circuit's chain values and path nodes. -/
structure LayerOk (h : Hash) (v : CircuitVals) (p : HTPos) (sg : ParsedSig) (l : Fin 4) (msg : Node × Node) (ds : List Nat) (carry : Nat) : Prop where
  dec : decodeHWots l.val (h (wireHWots l.val (htTree l.val p.nat) (p.leafAt l.val) (sg.ctr l) msg.1 msg.2)) = some (ds, carry)
  join : auth0Join l.val (sg.carried (l.val + 1)) carry = some (pathVal v l (treeAt l p) (p.leafAt l.val) 0)
  dig : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1
  chain : ∀ c < htL l.val, sg.chainLike (1 + htChainOff l.val + c) = (openedVal v l (treeAt l p) ds (p.leafAt l.val)).getD c 0
  single : ∀ j < singleLen p l.val, sg.node (singleOff p l.val + j) = pathVal v l (treeAt l p) (p.leafAt l.val) (1 + j)
  double : ∀ j < (if l.val = 3 then 6 else htDbl l.val), sg.node (dblOff l.val + j) =
    pathVal v l (treeAt l p) (p.leafAt l.val) (1 + singleLen p l.val + j)

omit ha in
theorem path_len (p : HTPos) : ∀ l < 4, singleLen p l + htDbl l + 1 + shallow l (p.leafAt l) = htHeight l := by
  have := p.lt
  intro l hl
  unfold singleLen
  interval_cases l <;> simp only [HTPos.leafAt, shallow, htHeight, htDeep, htDbl] <;> split_ifs <;> omega

omit ha in
/-- The verifier's path list on the prefix `j < m + k + 1` (`k ≤ n`). -/
theorem path_getD (a : Node) (f g F : Nat → Node) {m n k : Nat} (hkn : k ≤ n) (h0 : a = F 0)
    (hf : ∀ j < m, f j = F (1 + j)) (hg : ∀ j < k, g j = F (1 + m + j)) :
    ∀ j < m + k + 1, (a :: (List.range m).map f ++ (List.range n).map g).getD j 0 = F j := by
  intro j hj
  rcases j with _ | j
  · exact h0
  · rw [List.cons_append, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases hjm : j < m
    · rw [List.getElem?_append_left (by simp [hjm]), List.getElem?_map, List.getElem?_range hjm]
      simp only [Option.map_some, Option.getD_some, hf j hjm, Nat.add_comm]
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
        List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, hg (j - m) (by omega)]
      congr 1; omega

/-- WOTS+C leaf from the opened chain values. -/
theorem eval_leaf (l : Fin 4) (tree : TreeN l.val) {lf : Nat} (hf : lf < htN l.val) (ds : List Nat) (x : Nat → Node)
    (hd : ∀ c < htL l.val, ds.getD c 0 ≤ htW l.val - 1) (hx : ∀ c < htL l.val, x c = (openedVal v l tree ds lf).getD c 0) :
    merkleNodeOf (htLeafExtra l.val) (repVal h (wireWotsLeafRep l.val tree.val lf) (htLeafExtra l.val)
      (h (wireWotsLeaf l.val tree.val lf (evalWithAnswerFn h (seqM (fun c =>
        htChainM l.val tree.val lf c (htW l.val - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (htL l.val) 0))))) = leafVal v l tree lf := by
  have hc : evalWithAnswerFn h (seqM (fun c => htChainM l.val tree.val lf c (htW l.val - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (htL l.val) 0) =
      (List.finRange (htL l.val)).map fun c => labelNode v (chainLabel l tree ⟨lf, hf⟩ c (htW l.val - 1) le_rfl) := by
    rw [eval_seqM_range, ← map_finRange]
    refine List.map_congr_left fun c _ => ?_
    have hdc := hd c.val c.isLt
    have e2 := eval_htChainM ha l tree ⟨lf, hf⟩ c (ds.getD c.val 0) (htW l.val - 1 - ds.getD c.val 0) (by omega)
    simp only [Nat.sub_add_cancel hdc] at e2
    rw [← e2, hx c.val c.isLt]
    congr 2
    unfold openedVal openedAt
    rw [dif_pos hf]
    simp [List.getD_eq_getElem?_getD]
  have e := ha.siteVal (.htLeaf l tree ⟨lf, hf⟩)
  have q : canonicalQuery v (.htLeaf l tree ⟨lf, hf⟩) = wireWotsLeaf l.val tree.val lf
      ((List.finRange (htL l.val)).map fun c => labelNode v (chainLabel l tree ⟨lf, hf⟩ c (htW l.val - 1) le_rfl)) := by
    unfold canonicalQuery parents; rw [List.map_map]; rfl
  change repVal h (wireWotsLeafRep l.val tree.val lf) (htLeafExtra l.val) _ = _ at e
  rw [hc, ← q, e]; unfold leafVal; rw [dif_pos hf]; rfl

/-- **One verified layer.** -/
theorem eval_verifyLayerM (p : HTPos) (sg : ParsedSig) (l : Fin 4) (msg : Node × Node) (ds : List Nat) (carry : Nat)
    (ok : LayerOk h v p sg l msg ds carry) : evalWithAnswerFn h (verifyLayerM p sg l.val msg) =
      some (if l.val = 3 then (htVal v 3 ⟨0, by decide⟩ 8 (topHalf p.lf3.val), 0)
        else (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)) := by
  have hf : p.leafAt l.val < htN l.val := HTPos.leafAt_lt p l.isLt
  have hlen := path_len p l.val l.isLt
  have hi := leafIdx_lt hf
  have hkn : (if l.val = 3 then 6 else htDbl l.val) ≤ htDbl l.val := by
    by_cases h3 : l.val = 3
    · rw [if_pos h3, h3]; decide
    · rw [if_neg h3]
  have hpath := path_getD _ (fun j => sg.node (singleOff p l.val + j)) (fun j => sg.node (dblOff l.val + j))
    (pathVal v l (treeAt l p) (p.leafAt l.val)) hkn rfl ok.single ok.double
  have hleaf : merkleNodeOf (htLeafExtra l.val) (repVal h (wireWotsLeafRep l.val (htTree l.val p.nat) (p.leafAt l.val)) (htLeafExtra l.val)
      (h (wireWotsLeaf l.val (htTree l.val p.nat) (p.leafAt l.val) (evalWithAnswerFn h (seqM (fun c =>
        htChainM l.val (htTree l.val p.nat) (p.leafAt l.val) c (htW l.val - 1 - ds.getD c 0) (ds.getD c 0) (sg.chainLike (1 + htChainOff l.val + c)))
        (htL l.val) 0))))) = _ := eval_leaf ha l (treeAt l p) hf ds (fun c => sg.chainLike (1 + htChainOff l.val + c)) ok.dig ok.chain
  rw [← htVal_leaf l (treeAt l p) hf] at hleaf
  have hcl := fun n raw (hn : shallow l.val (p.leafAt l.val) + n ≤ htHeight l.val)
      (hj : ∀ j < n, j < singleLen p l.val + (if l.val = 3 then 6 else htDbl l.val) + 1) =>
    eval_climb ha l (treeAt l p) n _ _ raw _ hn hi fun j hjn => hpath j (hj j hjn)
  have hn : htHeight l.val - shallow l.val (p.leafAt l.val) - 1 = singleLen p l.val + htDbl l.val := by omega
  change ∀ n raw _ _, evalWithAnswerFn h (htVerifyClimbM l.val (htTree l.val p.nat) _ _ _ _ _ _) = _ at hcl
  unfold verifyLayerM
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, dif_pos l.isLt, ok.dec]
  dsimp only
  rw [ok.join]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_repHashM, hleaf, hn, evalWithAnswerFn_bind]
  by_cases h3 : l.val = 3
  · have hd7 : htDbl l.val = 7 := by rw [h3]; rfl
    rw [hcl _ _ (by omega) (fun j hj => by rw [if_pos h3]; omega), if_pos h3, if_pos h3, evalWithAnswerFn_pure]
    obtain rfl : l = 3 := Fin.ext h3
    have h9 : singleLen p 3 + htDbl 3 + 1 + shallow 3 (p.leafAt 3) = 9 := path_len p 3 (by decide)
    have ht : treeAt 3 p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 (treeAt 3 p).isLt)
    dsimp only
    rw [ht]
    change some (htVal v 3 ⟨0, by decide⟩ (shallow 3 (p.leafAt 3) + (singleLen p 3 + htDbl 3))
      (leafIdx 3 (p.leafAt 3) / 2 ^ (singleLen p 3 + htDbl 3)), 0) = _
    rw [show shallow 3 (p.leafAt 3) + (singleLen p 3 + htDbl 3) = 8 by omega,
        show singleLen p 3 + htDbl 3 = 8 - shallow 3 p.lf3.val by change _ = 8 - shallow 3 (p.leafAt 3); omega]
    rfl
  · rw [hcl _ _ (by omega) (fun j hj => by rw [if_neg h3]; omega), if_neg h3, if_neg h3, evalWithAnswerFn_pure]
    dsimp only
    have hk : shallow l.val (p.leafAt l.val) + (singleLen p l.val + htDbl l.val) = htHeight l.val - 1 := by omega
    have hlt : singleLen p l.val + htDbl l.val < singleLen p l.val + (if l.val = 3 then 6 else htDbl l.val) + 1 := by rw [if_neg h3]; omega
    have hp' := hpath _ hlt
    have hz := up_lt (singleLen p l.val + htDbl l.val) (by omega) hi
    rw [hk, htWidth_top] at hz
    rw [hp', pathVal, hk, order_nodes (htVal v l (treeAt l p) (htHeight l.val - 1)), Nat.div_eq_of_lt hz]

end

end ShrincsGolfCandidate.S2795.Correct
