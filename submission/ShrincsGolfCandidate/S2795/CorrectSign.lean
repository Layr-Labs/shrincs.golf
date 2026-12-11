import ShrincsGolfCandidate.S2795.CorrectFts

/-!
# Correctness: one signed layer (`CorrectSign.lean`)

When `signLayerM` succeeds, its counter decodes to a word with the carry of its own `auth0`, and its chain values and path are the circuit's.
-/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

theorem getD_lt {α : Type} (L : List α) {i : Nat} (hi : i < L.length) {d : α} : L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- A step that can fail. -/
theorem eval_elim {h : Hash} {β γ : Type} {m : OracleComp HashSpec (Option β)} {f : β → OracleComp HashSpec (Option γ)} {o : γ}
    (e : evalWithAnswerFn h (m >>= fun r => r.elim (pure none) f) = some o) : ∃ x, evalWithAnswerFn h m = some x ∧ evalWithAnswerFn h (f x) = some o := by
  rw [evalWithAnswerFn_bind] at e
  rcases hm : evalWithAnswerFn h m with _ | x
  · rw [hm] at e; cases e
  · rw [hm] at e; exact ⟨x, rfl, e⟩

theorem searchSkipM_spec (h : Hash) {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k c x,
    evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = some (c, x) → c < ctr + fuel ∧ dec (h (inp c)) = some x
  | 0, _, _, _, _, e => by rw [searchSkipM, evalWithAnswerFn_pure] at e; cases e
  | fuel + 1, ctr, k, c, x, e => by
    rw [searchSkipM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    have next : ∀ k, evalWithAnswerFn h (searchSkipM inp dec ok fuel (ctr + 1) k) = some (c, x) → c < ctr + (fuel + 1) ∧ dec (h (inp c)) = some x := by
      intro k e
      have := searchSkipM_spec h inp dec ok fuel (ctr + 1) k c x e
      exact ⟨by omega, this.2⟩
    rcases hd : dec (h (inp ctr)) with _ | y
    · rw [hd] at e; exact next k e
    · rw [hd] at e
      dsimp only at e
      split_ifs at e
      · rw [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨by omega, hd⟩
      · rcases k with _ | k
        · rw [evalWithAnswerFn_pure] at e; cases e
        · exact next k e

/-- The signer's decoder is the verifier's decoder with a fixed carry. -/
theorem decodeTarget {l t : Nat} {a : BitVec 256} {ds : List Nat} (e : decodeHWotsTarget l t a = some ds) : decodeHWots l a = some (ds, t) := by
  unfold decodeHWotsTarget at e
  rcases hd : decodeHWots l a with _ | ⟨x, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    rw [hc, e]

theorem digits_le {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (e : decodeHWots l a = some (ds, t)) (c : Nat) : ds.getD c 0 ≤ htW l - 1 := by
  unfold decodeHWots at e
  dsimp only at e
  split_ifs at e
  rw [Option.some.injEq, Prod.mk.injEq] at e
  have hN : 0 < N_HTX l := by interval_cases l <;> decide
  have ok := unrankWots_ok hl (Nat.mod_lt (hWotsX a) hN)
  rw [e.1] at ok
  by_cases hc : c < ds.length
  · have := ok.2.1 (ds.getD c 0) (by rw [getD_lt ds hc]; exact List.getElem_mem hc)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

/-- The whole tree below its root, as the signer builds it. -/
def rows (v : CircuitVals) (l : Fin 4) (p : HTPos) : List (List Node) := (List.range (htHeight l.val)).map (htRow v l (treeAt l p))

theorem path_eq (v : CircuitVals) (l : Fin 4) (p : HTPos) : authPath (rows v l p) l.val (p.leafAt l.val) =
    (List.range (htHeight l.val - shallow l.val (p.leafAt l.val))).map (pathVal v l (treeAt l p) (p.leafAt l.val)) := by
  have hf : p.leafAt l.val < htN l.val := HTPos.leafAt_lt p l.isLt
  refine List.ext_getElem (by simp [authPath]) fun j h1 h2 => ?_
  have hj : j < htHeight l.val - shallow l.val (p.leafAt l.val) := by simpa using h2
  have e := authPath_getD (v := v) l (treeAt l p) hf hj
  rw [← getD_lt _ h1 (d := 0), ← getD_lt _ h2 (d := 0), getD_map_range _ _ hj]
  exact e

/-- In layers 0 to 2 the lowest path node is the neighbour leaf. -/
theorem pathVal_zero (v : CircuitVals) (l : Fin 4) (p : HTPos) (hl : l.val < 3) :
    leafVal v l (treeAt l p) (p.leafAt l.val ^^^ 1) = pathVal v l (treeAt l p) (p.leafAt l.val) 0 := by
  refine ((auth0_leaf (v := v) (wotsLeafAt l p) hl).symm.trans (authPath_auth0 _).symm).trans ?_
  exact authPath_getD (v := v) l (treeAt l p) (HTPos.leafAt_lt p l.isLt) (Nat.sub_pos_of_lt (shallow_lt _ _))

theorem tree3 (p : HTPos) : treeAt 3 p = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 (treeAt 3 p).isLt)

/-- Layer 3 of the signer, step by step. -/
theorem signLayerM_top (sk : BitVec 128) (lv3 : List (List Node)) (p : HTPos) (msg : Node × Node) : signLayerM sk lv3 p 3 msg =
    searchSkipM (fun ctr => wireHWots 3 (htTree 3 p.nat) (p.leafAt 3) ctr msg.1 msg.2)
      (decodeHWotsTarget 3 (auth0Strip 3 ((authPath lv3 3 (p.leafAt 3)).getD 0 0)).2) (skipOK 3) (htMaxCtr 3) 0 SKIP_K >>= fun r => r.elim (pure none) fun x =>
    coefsM sk 3 0 (p.leafAt 3 / 4) >>= fun co =>
    seqM (fun c => htChainM 3 0 (p.leafAt 3) c 0 (htW 3 - 1 - x.2.getD c 0) (startOf co (p.leafAt 3) c)) (htL 3) 0 >>= fun chains =>
    pure (some ⟨x.1, (auth0Strip 3 ((authPath lv3 3 (p.leafAt 3)).getD 0 0)).1, chains, authPath lv3 3 (p.leafAt 3), (0, 0)⟩) := by
  unfold signLayerM
  dsimp only
  rw [if_pos rfl]
  congr 1
  funext r
  rcases r with _ | ⟨c, d⟩ <;> rfl

/-- Layers 0 to 2 of the signer, step by step. -/
theorem signLayerM_low (sk : BitVec 128) (lv3 : List (List Node)) (p : HTPos) {l : Nat} (hl : l ≠ 3) (msg : Node × Node) : signLayerM sk lv3 p l msg =
    coefsM sk l (htTree l p.nat) (p.leafAt l / 4) >>= fun co => htLeafM l (htTree l p.nat) (p.leafAt l ^^^ 1) co [] >>= fun s =>
    searchSkipM (fun ctr => wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)
      (decodeHWotsTarget l (auth0Strip l s.1).2) (skipOK l) (htMaxCtr l) 0 SKIP_K >>= fun r => r.elim (pure none) fun x =>
    htTreeM sk l (htTree l p.nat) (some ⟨p.leafAt l ^^^ 1, co, s.1⟩) x.2 >>= fun t =>
    pure (some ⟨x.1, (auth0Strip l s.1).1, t.2.getD (p.leafAt l) [], authPath t.1 l (p.leafAt l), topPair t.1 l⟩) := by
  unfold signLayerM
  dsimp only
  rw [if_neg hl]
  congr 1; funext co
  congr 1; funext s
  congr 1; funext r
  rcases r with _ | ⟨c, d⟩ <;> rfl

/-- Output of a successful layer. -/
structure Made (h : Hash) (v : CircuitVals) (p : HTPos) (l : Fin 4) (msg : Node × Node) (o : LayerOut) (ds : List Nat) : Prop where
  ctr : o.ctr < htMaxCtr l.val
  dec : decodeHWots l.val (h (wireHWots l.val (htTree l.val p.nat) (p.leafAt l.val) o.ctr msg.1 msg.2)) =
    some (ds, (auth0Strip l.val (pathVal v l (treeAt l p) (p.leafAt l.val) 0)).2)
  rem : o.a0Rem = (auth0Strip l.val (pathVal v l (treeAt l p) (p.leafAt l.val) 0)).1
  chains : o.chains = openedVal v l (treeAt l p) ds (p.leafAt l.val)
  path : o.path = (List.range (htHeight l.val - shallow l.val (p.leafAt l.val))).map (pathVal v l (treeAt l p) (p.leafAt l.val))
  top : l.val < 3 → o.top = (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_opened (l : Fin 4) (tree : TreeN l.val) {lf : Nat} (hf : lf < htN l.val) (coefs ds : List Nat)
    (hs : ∀ c : Fin (htL l.val), startOf coefs lf c.val = v.st ⟨l, tree, ⟨lf, hf⟩, c⟩) :
    evalWithAnswerFn h (seqM (fun c => htChainM l.val tree.val lf c 0 (htW l.val - 1 - ds.getD c 0) (startOf coefs lf c)) (htL l.val) 0) =
      openedVal v l tree ds lf := by
  rw [eval_seqM_range, ← map_finRange]
  unfold openedVal openedAt
  rw [dif_pos hf]
  refine List.map_congr_left fun c _ => ?_
  have e1 := eval_htChainM ha l tree ⟨lf, hf⟩ c (htW l.val - 1 - ds.getD c.val 0) 0 (by omega)
  simp only [Nat.zero_add] at e1
  rw [hs c]; exact e1

/-- **One signed layer.** -/
theorem signLayerM_made (sk : BitVec 128) (hst : ∀ l tree, TreeStarts h sk v l tree) (p : HTPos) (l : Fin 4) (msg : Node × Node) (o : LayerOut)
    (e : evalWithAnswerFn h (signLayerM sk (rows v 3 p) p l.val msg) = some o) : ∃ ds, Made h v p l msg o ds := by
  have hf : p.leafAt l.val < htN l.val := HTPos.leafAt_lt p l.isLt
  by_cases h3 : l.val = 3
  · obtain rfl : l = 3 := Fin.ext h3
    have hp0 : (authPath (rows v 3 p) 3 (p.leafAt 3)).getD 0 0 = pathVal v 3 (treeAt 3 p) (p.leafAt 3) 0 :=
      authPath_getD (v := v) 3 (treeAt 3 p) hf (Nat.sub_pos_of_lt (shallow_lt 3 (p.leafAt 3)))
    obtain ⟨⟨ctr, ds⟩, hs, e⟩ := eval_elim ((congrArg (evalWithAnswerFn h) (signLayerM_top sk (rows v 3 p) p msg)).symm.trans e)
    obtain ⟨hc, hd⟩ := searchSkipM_spec h _ _ _ _ _ _ _ _ hs
    rw [Nat.zero_add] at hc
    rw [hp0] at hd e
    have hco : evalWithAnswerFn h (seqM (fun c => htChainM 3 0 (p.leafAt 3) c 0 (htW 3 - 1 - ds.getD c 0)
        (startOf (coefsAt h sk 3 0 (p.leafAt 3 / 4)) (p.leafAt 3) c)) (htL 3) 0) = openedVal v 3 ⟨0, by decide⟩ ds (p.leafAt 3) :=
      eval_opened ha 3 ⟨0, by decide⟩ hf (coefsAt h sk 3 0 (p.leafAt 3 / 4)) ds (fun c => (hst 3 ⟨0, by decide⟩ ⟨_, hf⟩ c).symm)
    dsimp only at e
    rw [evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hco, evalWithAnswerFn_pure, Option.some.injEq] at e
    subst e
    exact ⟨ds, hc, decodeTarget hd, rfl, by rw [tree3]; rfl, path_eq v 3 p, fun h => absurd h (lt_irrefl _)⟩
  · have hl : l.val < 3 := by omega
    have hx := xor_one_eq (p.leafAt l.val)
    have hf1 : p.leafAt l.val ^^^ 1 < htN l.val := by
      have : ∀ l < 3, htN l % 2 = 0 := by decide
      have := this l.val hl
      rw [hx]; split_ifs <;> omega
    have hg : (p.leafAt l.val ^^^ 1) / 4 = p.leafAt l.val / 4 := by rw [hx]; split_ifs <;> omega
    have hsib : evalWithAnswerFn h (htLeafM l.val (htTree l.val p.nat) (p.leafAt l.val ^^^ 1) (coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4)) []) = _ :=
      eval_htLeafM ha l (treeAt l p) ⟨_, hf1⟩ (coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4)) []
      (fun c => by rw [hst l (treeAt l p) ⟨_, hf1⟩ c]; unfold prfStarts; dsimp only; rw [hg]; rfl) (fun _ _ => Nat.zero_le _)
    have hlv : labelNode v (.inr (.htLeaf l (treeAt l p) ⟨_, hf1⟩)) = leafVal v l (treeAt l p) (p.leafAt l.val ^^^ 1) := by
      unfold leafVal; rw [dif_pos hf1]
    rw [hlv, pathVal_zero v l p hl] at hsib
    rw [signLayerM_low sk _ p h3, evalWithAnswerFn_bind, eval_coefsM, evalWithAnswerFn_bind, hsib] at e
    obtain ⟨⟨ctr, ds⟩, hs, e⟩ := eval_elim e
    obtain ⟨hc, hd⟩ := searchSkipM_spec h _ _ _ _ _ _ _ _ hs
    rw [Nat.zero_add] at hc
    have hd := decodeTarget hd
    have ht : evalWithAnswerFn h (htTreeM sk l.val (htTree l.val p.nat) (some ⟨p.leafAt l.val ^^^ 1, coefsAt h sk l.val (htTree l.val p.nat) (p.leafAt l.val / 4),
        pathVal v l (treeAt l p) (p.leafAt l.val) 0⟩) ds) = _ := eval_htTreeM ha sk l (treeAt l p) _ ds (hst _ _) (fun c _ => digits_le l.isLt hd c) (by
          rintro q hq; rw [Option.some.injEq] at hq; subst hq
          exact ⟨by dsimp only; rw [hg]; rfl, (pathVal_zero v l p hl).symm⟩)
    dsimp only at e
    rw [evalWithAnswerFn_bind, ht, evalWithAnswerFn_pure, Option.some.injEq] at e
    subst e
    refine ⟨ds, hc, hd, rfl, ?_, path_eq v l p, fun _ => topPair_rows l (treeAt l p)⟩
    dsimp only
    rw [getD_map_range _ _ hf]
    unfold leafOut
    dsimp only
    rw [if_neg]
    simp only [Option.map_some, Option.some.injEq]
    exact xor_one_ne _

end

end ShrincsGolfCandidate.S2795.Correct
