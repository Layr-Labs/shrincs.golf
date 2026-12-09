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

/-- Places of a leaf and of its sibling. -/
theorem leafAtIdx_self : ∀ l < 4, ∀ lf < htN l, leafAtIdx l (shallow l lf) (leafIdx l lf) = lf ∧ leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 ∧ lf ^^^ 1 < htN l ∧
    2 ≤ pathLen l lf := by
  decide +kernel

/-- Output of a successful layer. -/
structure Made (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (o : LayerOut) (ds : List Nat) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) o.ctr msg.1 msg.2)) = some (ds, (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2)
  chains : o.chains = opened h seed l (htTree l p.nat) ds (p.leafAt l)
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1) :: (openPair q (leafRoute l (p.leafAt l))).1
  nonce : o.nonce = (openPair q (leafRoute l (p.leafAt l))).2
  top : l ≠ 3 → o.top = nodesOf q

theorem authPath_eq (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 4) (tree : Nat) (q : VT × VT) : authPath l (p.leafAt l) (nodesL h seed l tree) q =
    (leafN h seed l tree (p.leafAt l ^^^ 1) :: (openPair q (leafRoute l (p.leafAt l))).1, (openPair q (leafRoute l (p.leafAt l))).2) := by
  obtain ⟨-, e, hx, -⟩ := leafAtIdx_self l hl _ (leafAt_lt p l hl)
  unfold authPath
  dsimp only
  rw [e, nodesL, getD_map_range _ _ hx]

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

/-- The leaf of layer `l` signs `msg` with the counter `ctr` and the word `ds`. -/
structure WordAt (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (ctr : Nat) (ds : List Nat) : Prop where
  lim : ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2)

theorem eval_sib (seed : BitVec 128) (p : HTPos) (q3 : VT × VT) {l : Nat} (hl : l < 4) : ∃ co, (l ≠ 3 → co = coef h seed l (htTree l p.nat) ((p.leafAt l ^^^ 1) / 4)) ∧
    evalWithAnswerFn h (sibM seed ⟨nodesL h seed 3 0, q3⟩ p l) = ⟨p.leafAt l ^^^ 1, co, leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1)⟩ := by
  by_cases hl3 : l = 3
  · subst hl3
    refine ⟨[], fun h => absurd rfl h, ?_⟩
    rw [sibM, if_pos rfl, evalWithAnswerFn_pure]
    dsimp only
    rw [authPath_eq h seed p hl, Bind2.tree_three p, List.getD_cons_zero]
  · have hg : (p.leafAt l ^^^ 1) / 4 = p.leafAt l / 4 := by rw [xor_one_eq]; split_ifs <;> omega
    have hsib := eval_leaf h seed l (htTree l p.nat) (p.leafAt l ^^^ 1) (ds := []) (fun c => by simp)
    rw [hg] at hsib
    refine ⟨_, fun _ => rfl, ?_⟩
    rw [sibM, if_neg hl3, evalWithAnswerFn_bind, evalWithAnswerFn_bind, hg,
      show evalWithAnswerFn h (coefsM seed l (htTree l p.nat) (p.leafAt l / 4)) = coef h seed l (htTree l p.nat) (p.leafAt l / 4) from rfl, hsib, evalWithAnswerFn_pure]

theorem accU_some {l cr : Nat} {a : BitVec 256} (e : accU (skipOK l) l cr a = true) : ∃ ds, decodeHWotsTarget l cr a = some ds ∧ skipOK l ds = true := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at e
  rcases hd : decodeHWotsTarget l cr a with _ | ds
  · rw [hd] at e; cases e
  · rw [hd] at e; exact ⟨ds, rfl, e⟩

/-- Layer 0 signs the few-time top with counter 0: the word its accepted message call gives. -/
theorem fts_word (seed : BitVec 128) (p : HTPos) (q : VT × VT) {up : Pre} (h4 : up.nd = leafN h seed 0 (htTree 0 p.nat) (p.leafAt 0 ^^^ 1)) {ds : List Nat}
    (g : accU (skipOK 0) 0 (auth0Strip 0 up.nd).2 (h (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 q.1.val q.2.val)) = true)
    (hd : ds = (decodeHWotsTarget 0 (auth0Strip 0 up.nd).2 (h (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 q.1.val q.2.val))).getD []) :
    WordAt h seed p 0 (nodesOf q) 0 ds := by
  obtain ⟨d, d1, d2⟩ := accU_some g
  rw [d1, Option.getD_some] at hd
  subst hd
  refine ⟨by decide, skipOK_rule d2, ?_⟩
  rw [← h4]; exact decodeTarget d1

attribute [local irreducible] decodeHWotsTarget wireHWots wireHN merkleNodeOf in
/-- **One signed layer below the top**: it signs `msg`, and its top pair gives the leaf above its word, with counter 0. -/
theorem signTreeM_made (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) {msg : Node × Node} {ctr : Nat} {ds : List Nat} (hw : WordAt h seed p l msg ctr ds)
    {pre up : Pre} (h1 : pre.lf = p.leafAt l ^^^ 1) (h2 : pre.coefs = coef h seed l (htTree l p.nat) (pre.lf / 4)) (h3 : pre.nd = leafN h seed l (htTree l p.nat) pre.lf)
    (h4 : up.nd = leafN h seed (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1) ^^^ 1)) {o : LayerOut} {ds' : List Nat}
    (e : evalWithAnswerFn h (signTreeM seed p l ctr pre up ds) = .inr (o, ds')) : (∃ q, Made h seed p l msg o ds q) ∧ WordAt h seed p (l + 1) o.top 0 ds' := by
  have hl4 : l < 4 := by omega
  have hf := leafAt_lt p l hl4
  have hds := wotsOK_getD (decode_spec hl4 hw.dec).1
  have hK : 0 < htHeight l := by interval_cases l <;> decide
  have e1 : ((List.range (htN l)).map (leafOut h seed l (htTree l p.nat) (some pre) ds)).map Prod.fst = nodesL h seed l (htTree l p.nat) := List.map_map
  have e2 : ((List.range (htN l)).map (leafOut h seed l (htTree l p.nat) (some pre) ds)).map Prod.snd =
      (List.range (htN l)).map fun lf => (leafOut h seed l (htTree l p.nat) (some pre) ds lf).2 := List.map_map
  rw [signTreeM, evalWithAnswerFn_bind, eval_leaves h seed hl4 _ _ hds (by rintro q ⟨⟩; exact ⟨h2, h3⟩)] at e
  dsimp only at e
  rw [e1, e2, evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · cases e
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have g1 := Signer.pair_congr h (c := upCtx (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
    (c' := htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) rfl hK (fun j hj => by
    funext i n a b; exact if_neg hj.ne) g1
  rw [show (upCtx (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))).ask (htHeight l) 0 0 q.1.val q.2.val =
    wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val from if_pos rfl] at g2
  obtain ⟨d, d1, d2⟩ := accU_some g2
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, d1, authPath_eq h seed p hl4] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
  refine ⟨⟨q, hw.lim, hw.rule, hw.dec, ?_, g1, rfl, rfl, fun _ => rfl⟩, ?_, skipOK_rule d2, ?_⟩
  · dsimp only
    rw [getD_map_range _ _ hf, leafOut]
    dsimp only
    rw [if_neg]
    simp only [Option.map_some, Option.some.injEq, h1]
    rw [xor_one_eq]; split_ifs <;> omega
  · show 0 < htMaxCtr (l + 1)
    interval_cases l <;> decide
  · rw [← h4]; exact decodeTarget d1

/-- **The signed top layer.** -/
theorem signTopM_made (seed : BitVec 128) (p : HTPos) (q3 : VT × VT) (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3) {msg : Node × Node} {ds : List Nat}
    (hw : WordAt h seed p 3 msg 0 ds) : Made h seed p 3 msg (evalWithAnswerFn h (signTopM seed ⟨nodesL h seed 3 0, q3⟩ p ds)) ds q3 := by
  have ht := Bind2.tree_three p
  have hlf := eval_leaf h seed 3 0 (p.leafAt 3) (wotsOK_getD (decode_spec (by decide) hw.dec).1)
  rw [coef] at hlf
  rw [signTopM]
  dsimp only
  rw [authPath_eq h seed p (by decide)]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hlf]
  refine ⟨hw.lim, hw.rule, hw.dec, ?_, ?_, ?_, rfl, fun h => absurd rfl h⟩
  · rw [ht]
  · rw [ht]; exact h3
  · rw [ht]

/-! ### The verifier -/

theorem climb_congr (ask : Nat → Nat → Node → Node → Query) {s1 s2 : Nat → Node → Node} : ∀ n k idx cur, (∀ j < n, s1 (k + j) = s2 (k + j)) →
    climbM ask s1 n k idx cur = climbM ask s2 n k idx cur
  | 0, _, _, _, _ => rfl
  | n + 1, k, idx, cur, e => by
    have e0 : s1 k = s2 k := e 0 (Nat.succ_pos _)
    rw [climbM, climbM, e0]
    congr 1; funext a
    exact climb_congr ask n (k + 1) _ _ fun j hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact e _ (by omega)

/-- What the signature must hold at layer `l`. -/
structure Sent (p : HTPos) (sg : ParsedSig) (authTop l : Nat) (o : LayerOut) : Prop where
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = o.ctr
  non : sg.non l = o.nonce
  rem : sg.carried l = (auth0Strip l (o.path.getD 0 0)).1
  chain : ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = o.chains.getD c 0
  sib : ∀ j ≤ lvls l (p.leafAt l), ∀ cur, agree (layBits l (p.leafAt l) (j + 1)) cur (o.path.getD (j + 1) 0) = true → sibOf p sg authTop l j cur = o.path.getD (j + 1) 0

/-- The end of a layer, from its ordered top pair. -/
theorem topM_fwd {p : HTPos} {sg : ParsedSig} {authTop l : Nat} {nd : Node} {t : Node × Node}
    (e : order (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) nd (sibOf p sg authTop l (lvls l (p.leafAt l)) nd) = t) :
    ∃ out, evalWithAnswerFn h (topM p sg l nd) = some out ∧
      if l = 3 then order (leafIdx 3 (p.leafAt 3) / 2 ^ (lvls 3 (p.leafAt 3) + 1)) out.1 (topJoin authTop out.1) = t else out = t := by
  have hs : sibOf p sg authTop l (lvls l (p.leafAt l)) nd = if l = 3 then topJoin authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd := by simp [sibOf]
  rw [hs] at e
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl] at e
    refine ⟨(nd, 0), ?_, ?_⟩
    · rw [topM, if_pos rfl, evalWithAnswerFn_pure]
    · rw [if_pos rfl]; exact e
  · rw [if_neg h3] at e
    refine ⟨t, ?_, ?_⟩
    · rw [topM, if_neg h3, e, evalWithAnswerFn_pure]
    · rw [if_neg h3]

/-- The climb, from the two leaves below the nonce node to the top pair. -/
theorem path_fwd {seed : BitVec 128} {l tree lf : Nat} (hl : l < 4) (hf : lf < htN l) {q : VT × VT}
    (hp : PairGood h (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l) q) :
    (openPair q (leafRoute l lf)).1.length = lvls l lf + 1 ∧ (openPair q (leafRoute l lf)).2 < mNonce l ∧ (∀ x ∈ (openPair q (leafRoute l lf)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j ≤ lvls l lf, ∀ cur, agree (layBits l lf (j + 1)) cur ((openPair q (leafRoute l lf)).1.getD j 0) = true →
        sib j cur = (openPair q (leafRoute l lf)).1.getD j 0) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) (openPair q (leafRoute l lf)).2
          (order (leafIdx l lf) (leafN h seed l tree lf) (leafN h seed l tree (lf ^^^ 1))).1
          (order (leafIdx l lf) (leafN h seed l tree lf) (leafN h seed l tree (lf ^^^ 1))).2)))) = nd ∧
        order (leafIdx l lf / 2 ^ (lvls l lf + 1)) nd (sib (lvls l lf) nd) = nodesOf q := by
  obtain ⟨i1, i2, hx, hlen⟩ := leafAtIdx_self l hl _ hf
  obtain ⟨hi, hk⟩ := leafIdx_top l hl _ hf
  have hB := bits_ht l hl _ hf
  have hord := order_fam (fun j => (nodesL h seed l tree).getD (leafAtIdx l (shallow l lf) j) 0) (leafIdx l lf)
  rw [i1, i2, nodesL, getD_map_range _ _ hf, getD_map_range _ _ hx, ← nodesL] at hord
  have hL : pathLen l lf - 1 = lvls l lf + 1 := by unfold lvls; omega
  have hH : htHeight l = shallow l lf + 1 + lvls l lf + 1 := by
    have : 0 < htHeight l := by interval_cases l <;> decide
    omega
  rw [leafRoute, hL] at hB ⊢
  rw [hH] at hp
  clear i1 i2 hx hlen hL hH hk
  generalize lvls l lf = m at *
  generalize shallow l lf = s at *
  generalize leafIdx l lf = i at *
  have hdiv : i / 2 / 2 ^ m = i / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hidx : i / 2 < 2 ^ (m + 1) := by
    rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hdiv]; exact hi
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h _ hp hB hidx
  refine ⟨t1, t2, t3, fun sib hs => ?_⟩
  obtain ⟨nd, n1, n2⟩ := t4 (fun k => sib (k - s - 1)) (fun j hj cur ha => by
    rw [getD_map_range _ _ hj] at ha
    dsimp only
    rw [show s + 1 + j - s - 1 = j by omega]
    exact hs j (by omega) cur ha)
  rw [hord]
  refine ⟨nd, n1, ?_⟩
  rw [← hdiv, ← n2]
  rw [show s + 1 + m - s - 1 = m by omega]

theorem ends_fwd (seed : BitVec 128) (l tree lf : Nat) (hl : l < 4) {ds : List Nat} (hds : ∀ c, ds.getD c 0 ≤ htW l - 1) {x : Nat → Node}
    (hx : ∀ c < htL l, x c = (opened h seed l tree ds lf).getD c 0) : evalWithAnswerFn h (Scheme.Fold.foldLeafM l tree lf ds x) = leafN h seed l tree lf := by
  have hA := foldA_three l
  have hx' {c : Nat} (hc : c < htL l) : x c = cval h seed l tree lf c (htW l - 1 - ds.getD c 0) := by rw [hx c hc, opened, getD_map_range _ _ hc]
  have e1 : evalWithAnswerFn h (Scheme.Fold.lowM l tree lf ds x) = lowEs h seed l tree lf := by
    rw [Scheme.Fold.lowM, eval_seqM_range, ← lowEs_eq]
    refine List.map_congr_left fun c hc => ?_
    have hc := List.mem_range.1 hc
    rw [hx' (by omega)]
    exact low_end h seed _ _ _ _ hc (hds c)
  have e2 : evalWithAnswerFn h (Scheme.Fold.highM l tree lf ds x (lowEs h seed l tree lf)) = (List.range 3).map fun j => cval h seed l tree lf (foldA l + j) (htW l - 1) := by
    rw [Scheme.Fold.highM, eval_seq3]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [hx' (by omega)]
    exact high_end h seed _ _ _ _ (Nat.le_add_right _ _) (hds _)
  rw [Scheme.Fold.foldLeafM, evalWithAnswerFn_bind, e1, evalWithAnswerFn_bind, e2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, leafN]

attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
/-- The verifier's two checks pass. -/
theorem layer_run {p : HTPos} {sg : ParsedSig} {l ctr c : Nat} {msg : Node × Node} {ds : List Nat} {a0 : Node} (hc : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = ctr)
    (hd : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, c)) (hr : FoldOK l ds) (hj : auth0Join l (sg.carried l) c = some a0) :
    evalWithAnswerFn h (verifyLayerM p sg l msg) = evalWithAnswerFn h (restM p sg l ds a0) := by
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
    {sg : ParsedSig} {authTop : Nat} (hs : Sent p sg authTop l o) :
    ∃ out, evalWithAnswerFn h (verifyLayerM p sg l msg) = some out ∧
      if l = 3 then order (leafIdx 3 (p.leafAt 3) / 2 ^ (lvls 3 (p.leafAt 3) + 1)) out.1 (topJoin authTop out.1) = nodesOf q else out = nodesOf q := by
  have hds := wotsOK_getD (decode_spec hl hm.dec).1
  have hjoin : auth0Join l (sg.carried l) (auth0Strip l (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1))).2 = some (leafN h seed l (htTree l p.nat) (p.leafAt l ^^^ 1)) := by
    rw [hs.rem, hm.path, List.getD_cons_zero]; exact auth0_join l (inMerkle_merkleNodeOf _)
  have hends := ends_fwd h seed l (htTree l p.nat) (p.leafAt l) hl hds (x := fun c => sg.chainLike (1 + htChainOff l + c)) fun c hc => by rw [← hm.chains]; exact hs.chain c hc
  obtain ⟨nd, n1, n2⟩ := (path_fwd h hl (leafAt_lt p l hl) hm.pair).2.2.2 (sibOf p sg authTop l) (fun j hj cur ha => by
    have e := hs.sib j hj cur
    rw [hm.path, List.getD_cons_succ] at e
    exact e ha)
  rw [climb_congr _ (s2 := fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) _ _ _ _ (fun j hj => by
    funext cur
    rw [sibOf, if_neg (by omega)])] at n1
  obtain ⟨out, ho, ht⟩ := topM_fwd h n2
  refine ⟨out, ?_, ht⟩
  rw [layer_run h hs.ctr hm.dec hm.rule hjoin, restM, evalWithAnswerFn_bind, hends, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hs.non, hm.nonce, n1]
  exact ho

end ShrincsGolfCandidate.S2769.Corr
