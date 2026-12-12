import ShrincsGolfCandidate.Match.SkelCorrHt
import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.Match.SignerUnsent

/-! # One layer, signed and verified (`SkelCorrLay.lean`): `signTreeM_made`, `signTopM_made`, `layer_fwd` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery searchSkipM)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range xor_one_eq)
open ShrincsGolfCandidate.S2795.Correct (searchSkipM_spec)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafIdx_top leafAt_lt topM restM verifyLayerM_eq decode_spec wotsOK_getD)

variable (h : Hash)

theorem decodeTarget {l t : Nat} {a : BitVec 256} {ds : List Nat} (e : decodeHWotsTarget l t a = some ds) : decodeHWots l a = some (ds, t) := by
  unfold decodeHWotsTarget at e
  rcases hd : decodeHWots l a with _ | ⟨x, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    rw [hc, e]

/-- Places of a leaf and its path properties (H0-LN). -/
theorem leafAtIdx_self : ∀ l < 4, ∀ lf < htN l,
    leafAtIdx l (shallow l lf) (leafIdx l lf) = lf ∧
    isLeafTip l (shallow l lf) (leafIdx l lf) = true ∧
    (∀ j < pathLen l lf, isLeafTip l (shallow l lf + j + 1) (leafIdx l lf / 2 ^ (j + 1)) = false) ∧
    2 ≤ pathLen l lf := by
  decide +kernel

/-- Output of a successful layer. -/
structure Made (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (o : LayerOut) (ds : List Nat) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) o.ctr msg.1 msg.2)) = some (ds, (auth0Strip l (o.path.getD 0 0)).2)
  chains : o.chains = opened h seed l (htTree l p.nat) ds (p.leafAt l)
  pair : PairGood h (htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = (openPair q (leafRoute l (p.leafAt l))).1
  nonce : o.nonce = (openPair q (leafRoute l (p.leafAt l))).2
  top : l ≠ 3 → o.top = nodesOf q

/-- The search returns only words that pass `ok`. -/
theorem searchSkipM_ok {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k c x,
    evalWithAnswerFn h (searchSkipM inp dec ok fuel ctr k) = some (c, x) → ok x = true
  | 0, _, _, _, _, e => by rw [searchSkipM, evalWithAnswerFn_pure] at e; cases e
  | fuel + 1, ctr, k, c, x, e => by
    rw [searchSkipM.eq_def] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : dec (h (inp ctr)) with _ | y
    · rw [hd] at e; exact searchSkipM_ok inp dec ok fuel _ _ c x e
    · rw [hd] at e
      dsimp only at e
      split_ifs at e with ho
      · rw [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ho
      · rcases k with _ | k
        · rw [evalWithAnswerFn_pure] at e; cases e
        · exact searchSkipM_ok inp dec ok fuel _ _ c x e

theorem skipOK_rule {l : Nat} {ds : List Nat} (e : skipOK l ds = true) : FoldOK l ds := (of_decide_eq_true e).2

/-- The leaf of layer `l` signs `msg` with carry from `auth0`, counter `ctr`, and word `ds`. -/
structure WordAt (p : HTPos) (l : Nat) (auth0 : Node) (msg : Node × Node) (ctr : Nat) (ds : List Nat) : Prop where
  lim : ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, (auth0Strip l auth0).2)

theorem accU_some {l cr : Nat} {a : BitVec 256} (e : accU (skipOK l) l cr a = true) : ∃ ds, decodeHWotsTarget l cr a = some ds ∧ skipOK l ds = true := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at e
  rcases hd : decodeHWotsTarget l cr a with _ | ds
  · rw [hd] at e; cases e
  · rw [hd] at e; exact ⟨ds, rfl, e⟩

attribute [local irreducible] decodeHWotsTarget wireHWots wireHN merkleNodeOf in
/-- **One signed layer below the top (top-down)**: builds tree `l`, saves active leaf chains, and offers top pairs to leaf `l + 1` with `auth0Up`. -/
theorem signTreeM_made (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (auth0Up : Node) {t : TreeSignOut}
    (e : evalWithAnswerFn h (signTreeM seed p l auth0Up) = .inr t) :
    PairGood h (htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) (htShape l) (htHeight l) t.pair ∧
      t.saved = some (allVals h seed l (htTree l p.nat) (p.leafAt l)) ∧
      WordAt h p (l + 1) auth0Up (nodesOf t.pair) 0 t.dsUp := by
  have hl4 : l < 4 := by omega
  have hf := leafAt_lt p l hl4
  have hK : 0 < htHeight l := by interval_cases l <;> decide
  rw [signTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl4 _ (some (p.leafAt l)) (fun _ hlf => by injection hlf with hlf; subst hlf; exact hf)] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · cases e
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have g1 := Signer.pair_congr h (c := upCtx (htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
    (c' := htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) rfl hK (fun j hj => by
    funext i n a b; exact if_neg hj.ne) g1
  rw [show (upCtx (htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))).ask
    (htHeight l) 0 0 q.1.val q.2.val = wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val from if_pos rfl] at g2
  obtain ⟨d, d1, d2⟩ := accU_some g2
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, d1] at e
  obtain ⟨rfl⟩ := Sum.inr.inj e
  refine ⟨g1, rfl, ?_, skipOK_rule d2, decodeTarget d1⟩
  show 0 < htMaxCtr (l + 1)
  interval_cases l <;> decide

/-- **Opening layer `l` (`l < 3`)**: matches `Made` whether `t.saved` is `some` (fresh) or `none` (cached). -/
theorem openLayerM_made (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (t : TreeSignOut)
    (hg : PairGood h (htCtx l (htTree l p.nat) (tipsL h seed l (htTree l p.nat))) (htShape l) (htHeight l) t.pair)
    (hsv : ∀ sv, t.saved = some sv → sv = allVals h seed l (htTree l p.nat) (p.leafAt l))
    {msg : Node × Node} {ds : List Nat} (hw : WordAt h p l ((authPath l (p.leafAt l) t.pair).1.getD 0 0) msg 0 ds) :
    Made h seed p l msg (evalWithAnswerFn h (openLayerM seed p l t ds)) ds t.pair := by
  have hl4 : l < 4 := by omega
  unfold openLayerM
  cases hs : t.saved with
  | some sv =>
    dsimp only
    rw [evalWithAnswerFn_pure, hsv sv hs]
    exact ⟨hw.lim, hw.rule, hw.dec, extractMids_eq h seed l (htTree l p.nat) (p.leafAt l), hg, rfl, rfl, fun _ => rfl⟩
  | none =>
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact ⟨hw.lim, hw.rule, hw.dec, eval_leafOpen h seed l (htTree l p.nat) (p.leafAt l) (wotsOK_getD (decode_spec hl4 hw.dec).1), hg, rfl, rfl, fun _ => rfl⟩

/-- **The signed top layer.** -/
theorem signTopM_made (seed : BitVec 128) (p : HTPos) (q3 : VT × VT) (h3 : PairGood h (htCtx 3 0 (tipsL h seed 3 0)) (htShape 3) (htHeight 3) q3)
    {msg : Node × Node} {ds : List Nat} (hw : WordAt h p 3 ((authPath 3 (p.leafAt 3) q3).1.getD 0 0) msg 0 ds) :
    Made h seed p 3 msg (evalWithAnswerFn h (signTopM seed ⟨q3⟩ p ds)) ds q3 := by
  have ht := Bind2.tree_three p
  have hlf := eval_leafOpen h seed 3 0 (p.leafAt 3) (wotsOK_getD (decode_spec (by decide) hw.dec).1)
  rw [coef] at hlf
  rw [signTopM]
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hlf]
  refine ⟨hw.lim, hw.rule, hw.dec, ?_, ?_, rfl, rfl, fun h => absurd rfl h⟩
  · rw [ht]
  · rw [ht]; exact h3

/-! ### The verifier -/

theorem climb_congr (ask : Nat → Nat → Node → Node → Query) {s1 s2 : Nat → Node → Node} : ∀ n k idx cur, (∀ j < n, s1 (k + j) = s2 (k + j)) →
    climbM ask s1 n k idx cur = climbM ask s2 n k idx cur
  | 0, _, _, _, _ => rfl
  | n + 1, k, idx, cur, e => by
    have e0 : s1 k = s2 k := e 0 (Nat.succ_pos _)
    rw [climbM, climbM, e0]
    congr 1; funext a
    exact climb_congr ask n (k + 1) _ _ fun j hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact e _ (by omega)

theorem climb_ask_congr {a1 a2 : Nat → Nat → Node → Node → Query} (sib : Nat → Node → Node) :
    ∀ n k idx cur, (∀ j < n, a1 (k + j) (idx / 2 ^ (j + 1)) = a2 (k + j) (idx / 2 ^ (j + 1))) →
      climbM a1 sib n k idx cur = climbM a2 sib n k idx cur
  | 0, _, _, _, _ => rfl
  | n + 1, k, idx, cur, e => by
    have e0 : a1 k (idx / 2) = a2 k (idx / 2) := by simpa using e 0 (Nat.succ_pos _)
    rw [climbM, climbM, e0]
    congr 1; funext a
    refine climb_ask_congr sib n (k + 1) (idx / 2) _ fun j hj => ?_
    have ej := e (j + 1) (by omega)
    rw [show k + (j + 1) = k + 1 + j by omega] at ej
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact ej

/-- What the signature must hold at layer `l`. -/
structure Sent (p : HTPos) (sg : ParsedSig) (authTop l : Nat) (o : LayerOut) : Prop where
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = o.ctr
  non : nonFull p sg l = o.nonce
  rem : sg.carried l = (auth0Strip l (o.path.getD 0 0)).1
  chain : ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = o.chains.getD c 0
  sib : ∀ j ≤ lvls l (p.leafAt l), ∀ cur, agree (layBits l (p.leafAt l) (j + 1)) cur (o.path.getD (j + 1) 0) = true → sibOf p sg authTop l j cur = o.path.getD (j + 1) 0

/-- The end of a layer, from its ordered top pair. -/
theorem topM_fwd {p : HTPos} {sg : ParsedSig} {authTop l : Nat} {nd : Node} {t : Node × Node}
    (e : order (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) nd (sibOf p sg authTop l (lvls l (p.leafAt l)) nd) = t) :
    evalWithAnswerFn h (topM p sg authTop l nd) = some (if l = 3 then ((0, 0), pkRootOf (h (wireHN 3 (htTree 3 p.nat) 0 8 0 t.1 t.2))) else (t, 0)) := by
  have hs : sibOf p sg authTop l (lvls l (p.leafAt l)) nd = if l = 3 then topJoin authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd := by simp [sibOf]
  rw [hs] at e
  have e2 : topM p sg authTop l nd = if l = 3 then hQuery (wireHN 3 (htTree l p.nat) 0 8 0 t.1 t.2) >>= fun raw => pure (some ((0, 0), pkRootOf raw)) else pure (some (t, 0)) := by
    rw [← e]; rfl
  rw [e2]
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl, if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  · rw [if_neg h3, if_neg h3, evalWithAnswerFn_pure]

/-- The climb, from the H0-LN leaf node and its sibling `auth0 = path.getD 0 0` to the top pair. -/
theorem path_fwd {seed : BitVec 128} {l tree lf : Nat} (hl : l < 4) (hf : lf < htN l) {q : VT × VT}
    (hp : PairGood h (htCtx l tree (tipsL h seed l tree)) (htShape l) (htHeight l) q) :
    (openPair q (leafRoute l lf)).1.length = lvls l lf + 2 ∧
    (openPair q (leafRoute l lf)).2 < (if shallow l lf = 1 then mNonceSh l else mNonce l) ∧
    (∀ x ∈ (openPair q (leafRoute l lf)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j ≤ lvls l lf, ∀ cur, agree (layBits l lf (j + 1)) cur ((openPair q (leafRoute l lf)).1.getD (j + 1) 0) = true →
        sib j cur = (openPair q (leafRoute l lf)).1.getD (j + 1) 0) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) 0
          (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (leafRoute l lf)).2) ((openPair q (leafRoute l lf)).1.getD 0 0)).1
          (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (leafRoute l lf)).2) ((openPair q (leafRoute l lf)).1.getD 0 0)).2)))) = nd ∧
        order (leafIdx l lf / 2 ^ (lvls l lf + 1)) nd (sib (lvls l lf) nd) = nodesOf q := by
  obtain ⟨ilf, itip, inot, hlen⟩ := leafAtIdx_self l hl _ hf
  obtain ⟨hi, hk⟩ := leafIdx_top l hl _ hf
  have hB := bits_ht l hl _ hf
  have hL : pathLen l lf = lvls l lf + 2 := by unfold lvls; omega
  have hH : htHeight l = shallow l lf + (lvls l lf + 1) + 1 := by
    have : 0 < htHeight l := by interval_cases l <;> decide
    omega
  have hidx : leafIdx l lf < 2 ^ (lvls l lf + 2) := by
    rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; exact hi
  have hht : PairGood h (htCtx l tree (tipsL h seed l tree)) (htShape l) (shallow l lf + (lvls l lf + 1) + 1) q := hH ▸ hp
  rw [leafRoute, hL] at hB ⊢
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h (htCtx l tree (tipsL h seed l tree)) hht hB hidx
  refine ⟨t1, t2, t3, fun sib hs => ?_⟩
  let sib' : Nat → Node → Node := fun k cur =>
    if k = shallow l lf then (openPair q (route (lvls l lf + 2) (leafIdx l lf))).1.getD 0 0
    else sib (k - shallow l lf - 1) cur
  obtain ⟨nd, n1, n2⟩ := t4 sib' (fun j hj cur ha => by
    rw [getD_map_range _ _ hj] at ha
    dsimp only [sib']
    rcases j with _ | j
    · rw [Nat.add_zero, if_pos rfl]
    · rw [if_neg (by omega), show shallow l lf + (j + 1) - shallow l lf - 1 = j by omega]
      exact hs j (by omega) cur ha)
  have h0 : (htCtx l tree (tipsL h seed l tree)).ask (shallow l lf) (leafIdx l lf) (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2 0 0 =
      Scheme.Fold.wireFoldLeafN l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2 (tipsV h seed l tree lf) := by
    unfold htCtx; dsimp only; rw [if_pos itip, ilf, tipsL, getD_map_range _ _ hf]
  have hc0 : evalWithAnswerFn h (climbM (fun k i => (htCtx l tree (tipsL h seed l tree)).ask (k + 1) i 0) sib' (lvls l lf + 1) (shallow l lf) (leafIdx l lf)
      (merkleNodeOf (h ((htCtx l tree (tipsL h seed l tree)).ask (shallow l lf) (leafIdx l lf)
        (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2 ((htCtx l tree (tipsL h seed l tree)).lv (shallow l lf) (leafIdx l lf)).1
        ((htCtx l tree (tipsL h seed l tree)).lv (shallow l lf) (leafIdx l lf)).2)))) =
      evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) 0
          (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2) ((openPair q (route (lvls l lf + 2) (leafIdx l lf))).1.getD 0 0)).1
          (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2) ((openPair q (route (lvls l lf + 2) (leafIdx l lf))).1.getD 0 0)).2)))) := by
    rw [climb_ask_congr (a2 := fun k i => wireHN l tree i k 0) sib' (lvls l lf + 1) (shallow l lf) (leafIdx l lf) _ (fun j hj => by
      funext a b
      unfold htCtx; dsimp only
      have hnt := inot j (by omega)
      rw [if_neg (by rw [hnt]; decide), Nat.add_sub_cancel])]
    have hlv : (htCtx l tree (tipsL h seed l tree)).lv (shallow l lf) (leafIdx l lf) = (0, 0) := rfl
    rw [hlv, h0, climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hs0 : sib' (shallow l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2) =
        (openPair q (route (lvls l lf + 2) (leafIdx l lf))).1.getD 0 0 := if_pos rfl
    change evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) sib' (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
      (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) 0
        (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2)
          (sib' (shallow l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2))).1
        (order (leafIdx l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2)
          (sib' (shallow l lf) (leafN h seed l tree lf (openPair q (route (lvls l lf + 2) (leafIdx l lf))).2))).2)))) = _
    rw [hs0, climb_congr _ (s2 := fun k => sib (k - shallow l lf - 1)) _ _ _ _ (fun j _ => by
      funext cur; simp only [sib', if_neg (by omega : ¬ (shallow l lf + 1 + j = shallow l lf))])]
  rw [hc0] at n1
  refine ⟨nd, n1, ?_⟩
  rw [← n2]
  simp only [sib', if_neg (by omega : ¬ (shallow l lf + (lvls l lf + 1) = shallow l lf)),
    show shallow l lf + (lvls l lf + 1) - shallow l lf - 1 = lvls l lf by omega]

theorem ends_fwd (seed : BitVec 128) (l tree lf n : Nat) (hl : l < 4) {ds : List Nat} (hds : ∀ c, ds.getD c 0 ≤ htW l - 1) {x : Nat → Node}
    (hx : ∀ c < htL l, x c = (opened h seed l tree ds lf).getD c 0) :
    evalWithAnswerFn h (Scheme.Fold.foldLeafNM l tree lf n ds x) = leafN h seed l tree lf n := by
  have hA := foldA_seven l
  have hx' {c : Nat} (hc : c < htL l) : x c = cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [hx c hc, opened, getD_map_range _ _ hc]
  have e1 : evalWithAnswerFn h (Scheme.Fold.lowM l tree lf ds x) = lowEs h seed l tree lf := by
    rw [Scheme.Fold.lowM, eval_seqM_range, ← lowEs_eq]
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    rw [hx' (by omega)]
    exact low_end h seed _ _ _ _ hc (hds c)
  have e2 : evalWithAnswerFn h (Scheme.Fold.highM l tree lf ds x (lowEs h seed l tree lf)) = tipsV h seed l tree lf := by
    rw [Scheme.Fold.highM, eval_seq7]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [hx' (by omega)]
    exact high_end h seed _ _ _ _ (Nat.le_add_right _ _) (hds _)
  rw [Scheme.Fold.foldLeafNM, evalWithAnswerFn_bind, e1, evalWithAnswerFn_bind, e2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, leafN]

attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
/-- The verifier's two checks pass. -/
theorem layer_run {p : HTPos} {sg : ParsedSig} {authTop l ctr c : Nat} {msg : Node × Node} {ds : List Nat} {a0 : Node} (hc : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = ctr)
    (hd : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, c)) (hr : FoldOK l ds) (hj : auth0Join l (sg.carried l) c = some a0) :
    evalWithAnswerFn h (verifyLayerM p sg authTop l msg) = evalWithAnswerFn h (restM p sg authTop l ds a0) := by
  subst hc
  rw [verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  generalize decodeHWots l _ = x at hd ⊢
  subst hd
  dsimp only
  rw [if_neg (not_not.2 hr)]
  generalize auth0Join l (sg.carried l) c = y at hj ⊢
  subst hj
  rfl

attribute [local irreducible] wireHN wireHWots merkleNodeOf decodeHWots in
/-- **One verified layer.** -/
theorem layer_fwd {seed : BitVec 128} {p : HTPos} {l : Nat} (hl : l < 4) {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT} (hm : Made h seed p l msg o ds q)
    {sg : ParsedSig} {authTop : Nat} (hs : Sent p sg authTop l o) : evalWithAnswerFn h (verifyLayerM p sg authTop l msg) =
      some (if l = 3 then ((0, 0), pkRootOf (h (wireHN 3 (htTree 3 p.nat) 0 8 0 (nodesOf q).1 (nodesOf q).2))) else (nodesOf q, 0)) := by
  have hds := wotsOK_getD (decode_spec hl hm.dec).1
  have hpf := path_fwd h hl (leafAt_lt p l hl) hm.pair
  have ha0_in : InMerkle (o.path.getD 0 0) := by
    rw [hm.path, List.getD_eq_getElem _ _ (by omega : 0 < (openPair q (leafRoute l (p.leafAt l))).1.length)]
    exact hpf.2.2.1 _ (List.getElem_mem _)
  have hjoin : auth0Join l (sg.carried l) (auth0Strip l (o.path.getD 0 0)).2 = some (o.path.getD 0 0) := by
    rw [hs.rem]; exact auth0_join l ha0_in
  have hends := ends_fwd h seed l (htTree l p.nat) (p.leafAt l) (nonFull p sg l) hl hds (x := fun c => sg.chainLike (1 + htChainOff l + c)) fun c hc => by rw [← hm.chains]; exact hs.chain c hc
  obtain ⟨nd, n1, n2⟩ := hpf.2.2.2 (sibOf p sg authTop l) (fun j hj cur ha => by
    have e := hs.sib j hj cur
    rw [hm.path] at e
    exact e ha)
  rw [climb_congr _ (s2 := fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) _ _ _ _ (fun j hj => by
    funext cur
    rw [sibOf, if_neg (by omega)])] at n1
  rw [layer_run h hs.ctr hm.dec hm.rule hjoin, restM, evalWithAnswerFn_bind, hends, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hs.non, hm.nonce, hm.path, n1]
  exact topM_fwd h n2

end ShrincsGolfCandidate.S2769.Corr
