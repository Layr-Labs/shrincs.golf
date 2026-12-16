-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SparseEquiv
import ShrincsGolfCandidate.Match.SignerUnsent
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.SkelCorrHt
section E1SkelCorrLay

/-! # Verification of a signed hypertree layer -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)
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

/-- Output of a successful layer. -/
structure Made (seed : BitVec 128) (p : HTPos) (l : Nat) (msg : Node × Node) (o : LayerOut) (ds : List Nat) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) o.ctr msg.1 msg.2)) = some (ds, (auth0Strip l (sibling p l q)).2)
  chains : o.chains = opened h seed l (htTree l p.nat) ds (p.leafAt l)
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = (authPath l (p.leafAt l) q).1
  nonce : o.nonce = (authPath l (p.leafAt l) q).2
  top : l ≠ 3 → o.top = nodesOf q

theorem skipOK_rule {l : Nat} {ds : List Nat} (e : skipOK l ds = true) : FoldOK l ds := of_decide_eq_true e

/-- The leaf of layer `l` signs `msg` with the counter `ctr` and the word `ds`. -/
structure WordAt (p : HTPos) (l : Nat) (q : VT × VT) (msg : Node × Node) (ctr : Nat) (ds : List Nat) : Prop where
  lim : ctr < htMaxCtr l
  rule : FoldOK l ds
  dec : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, (auth0Strip l (sibling p l q)).2)

theorem accU_some {l cr : Nat} {a : BitVec 256} (e : accU (skipOK l) l cr a = true) : ∃ ds, decodeHWotsTarget l cr a = some ds ∧ skipOK l ds = true := by
  change (decodeHWotsTarget l cr a).any (skipOK l) = true at e
  rcases hd : decodeHWotsTarget l cr a with _ | ds
  · rw [hd] at e; cases e
  · rw [hd] at e; exact ⟨ds, rfl, e⟩

theorem tree_three (p : HTPos) : htTree 3 p.nat = 0 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  refine Nat.div_eq_of_lt ?_
  show p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28 < 2 ^ 37
  omega

theorem signTopM_made (seed : BitVec 128) (p : HTPos) (q3 : VT × VT)
    (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
    {msg : Node × Node} {ds : List Nat} (hw : WordAt h p 3 q3 msg 0 ds) :
    Made h seed p 3 msg (evalWithAnswerFn h (signTopM seed ⟨q3, cache3 h seed⟩ p ds)) ds q3 := by
  rw [eval_signTopM h seed q3 p (leafAt_lt p 3 (by decide)) ds]
  refine ⟨hw.lim, hw.rule, hw.dec, ?_, ?_, rfl, rfl, fun hn => absurd rfl hn⟩
  · rw [tree_three]
  · rw [tree_three]; exact h3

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
structure Sent (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (o : LayerOut) : Prop where
  ctr : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = o.ctr
  non : sg.non l = o.nonce
  rem : sg.carried l = (auth0Strip l (o.path.getD 0 0)).1
  chain : ∀ c < htL l, sg.chainLike (1 + htChainOff l + c) = o.chains.getD c 0
  sib : ∀ j ≤ lvls l (p.leafAt l), ∀ cur, agree (layMod l (p.leafAt l) (j + 1)) cur (o.path.getD (j + 1) 0) = true →
    (l = 3 → j = lvls l (p.leafAt l) → pkSum % PK_R = pkSumOf cur (o.path.getD (j + 1) 0)) →
    sibOf p sg pkSum authTop l j cur = o.path.getD (j + 1) 0

/-- The end of a layer, from its ordered top pair. -/
theorem topM_fwd {p : HTPos} {sg : ParsedSig} {pkSum authTop l : Nat} {nd : Node} {t : Node × Node}
    (e : order (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) nd (sibOf p sg pkSum authTop l (lvls l (p.leafAt l)) nd) = t) :
    evalWithAnswerFn h (topM p sg pkSum authTop l nd) = some (if l = 3 then ((0, 0), evalWithAnswerFn h (pkChainM t)) else (t, 0)) := by
  have hs : sibOf p sg pkSum authTop l (lvls l (p.leafAt l)) nd = if l = 3 then topJoin pkSum authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd := by simp [sibOf]
  rw [hs] at e
  have e2 : topM p sg pkSum authTop l nd = if l = 3 then pkChainM t >>= fun root => pure (some ((0, 0), root)) else pure (some (t, 0)) := by
    rw [← e]; rfl
  rw [e2]
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl, if_pos rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rw [if_neg h3, if_neg h3, evalWithAnswerFn_pure]

theorem climb_ht (l tree s : Nat) (ends : List (List Node)) (a : Node) (sib : Nat → Node → Node) :
    ∀ n k i x, s < k →
    climbM (fun j u => (htCtx l tree ends).ask (j+1) u 0)
      (fun j => if j = s then fun _ => a else sib (j-s-1)) n k i x =
    climbM (fun j u => wireHN l tree u j 0) (fun j => sib (j-s-1)) n k i x
  | 0, _, _, _, _ => rfl
  | n+1, k, i, x, hk => by
    have e : (htCtx l tree ends).ask (k+1) (i/2) 0 = wireHN l tree (i/2) k 0 := by
      funext a b
      simp only [htCtx, if_neg (show ¬ (k+1 = 0 ∨ k+1 = 1 ∧ htDeep l ≤ 2*(i/2)) by omega), Nat.add_sub_cancel]
    rw [climbM, climbM, if_neg hk.ne', e]
    congr 1
    funext y
    exact climb_ht l tree s ends a sib n (k+1) _ _ (by omega)

def folded (seed : BitVec 128) (l tree lf n : Nat) :=
  merkleNodeOf (h (Scheme.Fold.wireFoldLeaf l tree lf n (leafEnds h seed l tree lf)))

theorem leaf_ask (seed : BitVec 128) (l tree lf : Nat) (hf : lf < htN l) (n : Nat) :
    let c := htCtx l tree (nodesL h seed l tree)
    let s := shallow l lf
    let i := leafIdx l lf
    merkleNodeOf (h (c.ask s i n (c.lv s i).1 (c.lv s i).2)) = folded h seed l tree lf n ∧
    c.ask (s+1) (i/2) 0 = wireHN l tree (i/2) s 0 := by
  dsimp only
  have he : leafAtIdx l (shallow l lf) (leafIdx l lf) = lf := by
    by_cases h : htDeep l ≤ lf <;> simp [leafAtIdx, leafIdx, shallow, h]
  have hc : shallow l lf = 0 ∨ shallow l lf = 1 ∧ htDeep l ≤ 2 * leafIdx l lf := by
    have hd : htDeep l % 2 = 0 := by unfold htDeep; split <;> decide
    by_cases h : htDeep l ≤ lf <;> simp [shallow, leafIdx, h]; omega
  have hn : ¬ (shallow l lf + 1 = 0 ∨ shallow l lf + 1 = 1 ∧ htDeep l ≤ 2 * (leafIdx l lf / 2)) := by
    by_cases h : htDeep l ≤ lf <;> simp [shallow, leafIdx, h]; omega
  constructor
  · simp only [htCtx]
    rw [if_pos hc, he, nodesL, getD_map_range _ _ hf]; rfl
  · funext a b
    simp only [htCtx, if_neg hn, Nat.add_sub_cancel]

attribute [local irreducible] evalWithAnswerFn merkleNodeOf wireHN in
set_option maxHeartbeats 600000 in
theorem path_fwd {seed : BitVec 128} {l tree lf : Nat} (hl : l < 4) (hf : lf < htN l) {q : VT × VT}
    (hp : PairGood h (htCtx l tree (nodesL h seed l tree)) (htShape l) (htHeight l) q) :
    let P := authPath l lf q
    P.1.length = lvls l lf + 2 ∧ P.2 < mNonce l ∧ (∀ x ∈ P.1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j ≤ lvls l lf, ∀ cur, agree (layMod l lf (j+1)) cur (P.1.getD (j+1) 0) = true →
        (j = lvls l lf → pkSumOf cur (P.1.getD (j+1) 0) = pkSumOf q.1.val q.2.val) →
        sib j cur = P.1.getD (j+1) 0) →
      let t := order (leafIdx l lf) (folded h seed l tree lf P.2) (P.1.getD 0 0)
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => wireHN l tree i k 0) (fun k => sib (k - shallow l lf - 1)) (lvls l lf) (shallow l lf + 1) (leafIdx l lf / 2)
        (merkleNodeOf (h (wireHN l tree (leafIdx l lf / 2) (shallow l lf) 0 t.1 t.2)))) = nd ∧
        order (leafIdx l lf / 2 ^ (lvls l lf + 1)) nd (sib (lvls l lf) nd) = nodesOf q := by
  obtain ⟨hi, hk⟩ := leafIdx_top l hl _ hf
  have hB := bits_ht l hl _ hf
  have hL : pathLen l lf = lvls l lf + 2 := by have := Bind2.lvls_len l lf; omega
  have hH : htHeight l = shallow l lf + (lvls l lf + 1) + 1 := by
    have : 0 < htHeight l := by interval_cases l <;> decide
    omega
  have ha := leaf_ask h seed l tree lf hf (authPath l lf q).2
  unfold authPath leafRoute at ha ⊢
  rw [leafRoute, hL] at hB
  rw [hL] at ha ⊢
  rw [hH] at hp
  generalize lvls l lf = m at *
  generalize shallow l lf = s at *
  generalize leafIdx l lf = i at *
  have hidx : i < 2 ^ (m + 1 + 1) := by
    rw [pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact hi
  obtain ⟨t1, t2, t3, t4⟩ := tree_fwd h _ (fun _ _ _ => rfl) hp hB hidx
  refine ⟨t1, t2, t3, fun sib hs => ?_⟩
  let a := (openPair q (route (m+2) i)).1.getD 0 0
  obtain ⟨nd, n1, n2⟩ := t4 (fun k => if k = s then fun _ => a else sib (k-s-1)) (by
    intro j hj cur x hag hsum
    cases j with
    | zero => simp only [Nat.add_zero, if_true]; rfl
    | succ j =>
      rw [getD_map_range _ _ hj] at hag
      rw [if_neg (by omega), show s + j.succ - s - 1 = j by omega]
      exact hs j (by omega) cur hag (fun e => hsum (by omega)))
  rw [ha.1, climbM, if_pos rfl, ha.2, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    climb_ht _ _ s _ a sib _ _ _ _ (by omega)] at n1
  rw [if_neg (by omega), show s + (m+1) - s - 1 = m by omega] at n2
  exact ⟨nd,n1,n2⟩

theorem ends_fwd (seed : BitVec 128) (l tree lf n : Nat)
    (hl : l < 4) (ht : tree < 2 ^ 64) (hf : lf < htN l) (hn : n < mNonce l)
    {ds : List Nat} (hds : WotsOK l ds) (hs : FoldOK l ds) {x : Nat → Node}
    (hx : ∀ c < htL l, x c = (opened h seed l tree ds lf).getD c 0) :
    evalWithAnswerFn h (Scheme.Fold.foldLeafM l tree lf n ds x) = folded h seed l tree lf n := by
  have hf' : lf < 4096 := hf.trans_le (by unfold htN; split <;> decide)
  rw [fold_opened h seed hl tree lf n hn hds (decide_eq_true hs) hx, S54F.Row.leafM,
    evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, S54F.Row.finish,
    (row_shape hl).2.2, show (Scheme.Fold.address tree lf).tree.val = tree from Nat.mod_eq_of_lt ht,
    show (Scheme.Fold.address tree lf).leaf.val = lf from Nat.mod_eq_of_lt hf']
  rfl

attribute [local irreducible] decodeHWots auth0Join wireHWots restM in
/-- The verifier's two checks pass. -/
theorem layer_run {p : HTPos} {sg : ParsedSig} {pkSum authTop l ctr c : Nat} {msg : Node × Node} {ds : List Nat} {a0 : Node} (hc : (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) = ctr)
    (hd : decodeHWots l (h (wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)) = some (ds, c)) (hr : FoldOK l ds) (hj : auth0Join l (sg.carried l) c = some a0) :
    evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) = evalWithAnswerFn h (restM p sg pkSum authTop l ds a0) := by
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
    {sg : ParsedSig} {pkSum authTop : Nat} (hs : Sent p sg pkSum authTop l o)
    (hsum : l = 3 → pkSum % PK_R = pkSumOf q.1.val q.2.val) : evalWithAnswerFn h (verifyLayerM p sg pkSum authTop l msg) =
      some (if l = 3 then ((0, 0), evalWithAnswerFn h (pkChainM (nodesOf q))) else (nodesOf q, 0)) := by
  have hds := (decode_spec hl hm.dec).1
  have hp := path_fwd h hl (leafAt_lt p l hl) hm.pair
  have hjoin : auth0Join l (sg.carried l) (auth0Strip l (sibling p l q)).2 = some (sibling p l q) := by
    rw [hs.rem, hm.path]; exact auth0_join l (inLeaf_of_single rfl (getD_in (by decide) hp.2.2.1 _))
  have ht : htTree l p.nat < 2 ^ 64 := by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 992 := p.lf1.isLt
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    have h3 : p.lf3.val < 412 := p.lf3.isLt
    refine (Nat.div_le_self _ _).trans_lt ?_
    unfold HTPos.nat; omega
  have hn : sg.non l < mNonce l := by rw [hs.non, hm.nonce]; exact hp.2.1
  have hends := ends_fwd h seed l (htTree l p.nat) (p.leafAt l) (sg.non l) hl ht (leafAt_lt p l hl) hn hds hm.rule (x := fun c => sg.chainLike (1 + htChainOff l + c)) fun c hc => by rw [← hm.chains]; exact hs.chain c hc
  obtain ⟨nd, n1, n2⟩ := (path_fwd h hl (leafAt_lt p l hl) hm.pair).2.2.2 (sibOf p sg pkSum authTop l) (fun j hj cur ha htop => by
    have e := hs.sib j hj cur
    rw [hm.path] at e
    exact e ha (fun h3 hj => (hsum h3).trans (htop hj).symm))
  rw [climb_congr _ (s2 := fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) _ _ _ _ (fun j hj => by
    funext cur
    rw [sibOf, if_neg (by omega)])] at n1
  rw [layer_run h hs.ctr hm.dec hm.rule hjoin, restM, evalWithAnswerFn_bind, hends, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind, hs.non, hm.nonce, sibling, n1]
  exact topM_fwd h n2

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrLay

section E1SkelCorrOut

/-! # The signature contains the values opened by the signer -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)

private theorem walk_in (h : Hash) (r : S54F.Row) (a : S54F.Address) (v : S54F.Table)
    (c : Nat) : ∀ n st x, InChain x → ∀ i, InChain (evalWithAnswerFn h (r.walkM a v c n st x) i)
  | 0, _, _, hx, _ => hx
  | n+1, st, x, hx, i => by
    rw [S54F.Row.walkM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    split
    · exact hx
    · exact walk_in h r a v c n _ _ (inChain_chainNodeOf _) i

private theorem run_in (h : Hash) (r : S54F.Row) (a : S54F.Address)
    (z : S54F.Sends) (hz : ∀ c, InChain (z c)) :
    ∀ n c i, InChain (evalWithAnswerFn h (r.runM a r.top z n) c i)
  | 0, _, _ => zero_chain
  | n+1, c, i => by
    rw [S54F.Row.runM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    by_cases hc : c = n
    · rw [hc, Function.update_self]; exact walk_in h r a _ n _ _ _ (hz n) i
    · rw [Function.update_of_ne hc]; exact run_in h r a z hz n c i

theorem cval_in (h : Hash) (seed : BitVec 128) (l tree lf c : Nat) : ∀ n, InChain (cval h seed l tree lf c n) :=
  run_in h (Fold.row l) (Scheme.Fold.address tree lf) (startOf l (coef h seed l tree) lf)
    (fun j => start_in _ _ _ j) _ c

section
variable {h : Hash} {seed : BitVec 128} {gd : GoodDigest} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {msg : Nat → Node × Node}
  {ds : Nat → List Nat} {w : Nat → VT × VT} (hm : ∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l))
include hm

theorem path_len {l : Nat} (hl : l < 4) : (o l).path.length = lvls l (gd.pos.leafAt l) + 2 := by
  rw [(hm l hl).path]; exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).1
theorem path_in {l : Nat} (hl : l < 4) : ∀ x ∈ (o l).path, InMerkle x := by
  intro x hx
  rw [(hm l hl).path] at hx
  exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.2.1 x hx
/-- The sibling leaf at the head of the path is in the leaf range of its layer. -/
theorem path_head_in {l : Nat} (hl : l < 4) : InLeaf l ((o l).path.getD 0 0) := by
  exact inLeaf_of_single rfl (getD_in (by decide) (path_in hm hl) _)

theorem blk_len {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := path_len hm hl
  unfold blk layLen
  rw [lvls_len]
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]; omega
  · rw [List.length_drop, e]; omega
theorem blk_getD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blk_len hm hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD]

include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath_spec h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath_spec h hf).1]; exact hj)

omit hf in
theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
omit hf in
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hm]; exact getD_in (by decide) (path_in hm (by decide)) _

omit hm in
theorem edges_len : f.edges.length = 46 := by
  obtain ⟨a,b,c,_,_,_,he⟩ := (fpath_spec h hf).2.2.2.1
  rw [he, List.length_append, rounds_length h seed gd 15 le_rfl]; rfl

theorem chain_lay {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have hlen : ∀ l < 4, (o l).chains.length = htL l := fun l hl => by rw [(hm l hl).chains, opened, List.length_map, List.length_range]
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL (edges_len hf) (fun _ _ => rfl) hlen hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

theorem sib_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) (cur : Node) (ha : agree (layMod l (gd.pos.leafAt l) (j + 1)) cur ((o l).path.getD (j + 1) 0) = true) :
    sibAt gd.pos (mkSig r gd.pos f o) (laySlot gd.pos l + j) cur = (o l).path.getD (j + 1) 0 := by
  rw [← slotMod_lay gd.pos hl hj, ← sent_lay hf hm hl hj] at ha
  rw [← sent_lay hf hm hl hj]
  exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (slot_lt _ hl hj) cur ha

theorem out_sent (pkSum : Nat) {l : Nat} (hl : l < 4) : Sent gd.pos (mkSig r gd.pos f o) pkSum (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1 / PK_R) l (o l) where
  ctr := by rw [dif_pos hl]; rfl
  non := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact if_pos hl
  rem := by unfold ParsedSig.carried; rw [dif_pos hl]; rfl
  chain := fun c hc => chain_lay r hf hm hl hc
  sib := fun j hj cur ha hsum => by
    unfold sibOf
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb : layMod 3 (gd.pos.leafAt 3) (lvls 3 (gd.pos.leafAt 3) + 1) = mMod 3 1 := by
        have e1 := lvls_len 3 (gd.pos.leafAt 3)
        have e2 : pathLen 3 (gd.pos.leafAt 3) = lvls 3 (gd.pos.leafAt 3) + 2 := by omega
        have e3 : 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by have := Bind2.shallow_lt 3 (gd.pos.leafAt 3); unfold pathLen; rw [show htHeight 3 = 9 from rfl]; omega
        unfold layMod; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
      rw [hb] at ha
      rw [top_last hm]; exact topJoin_fwd ha (hsum rfl rfl)
    · have hlt : j < layLen gd.pos l := by
        unfold layLen; rw [lvls_len]; split_ifs <;> omega
      exact sib_lay r hf hm hl hlt cur ha

omit hm in
theorem out_fts : evalWithAnswerFn h (ftsVerifyM gd (mkSig r gd.pos f o)) = f.top := by
  refine (fpath_spec h hf).2.2.2.2 _ ?_ rfl (fun i hi => ?_) (fun j hj cur ha => ?_)
  · unfold ParsedSig.non; rw [dif_pos (by decide)]; rfl
  · have hn : i < N_CHAINS := hi.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold mkSig
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ (by rw [edges_len hf]; exact hi)
  · rw [← slotMod_fts _ hj, ← sent_fts (o := o) hf hj] at ha
    rw [← sent_fts (o := o) hf hj]
    exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (fts_lt _ hj) cur ha

theorem out_encodable (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f o) := by
  have hR := rounds_in h seed gd 15 le_rfl []
  refine ⟨fun l => (hm l.val l.isLt).ctr, fun t => ?_, authTop_rem (top_in hm), fun l => ?_, ?_, fun i => ?_, fun j => ?_, hr⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · rw [(hm _ ht).nonce]; exact (path_fwd h ht (leafAt_lt _ _ ht) (hm _ ht).pair).2.1
    · rw [show t.val = 4 by omega]; exact (fpath_spec h hf).2.1
  · exact auth0_rem l.isLt (path_head_in hm l.isLt)
  · change InStep1 f.guard; rw [hf.guard]; exact hR.1
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l < 4, ∀ x ∈ (o l).chains, InChain x := fun l hl x hx => by
      rw [(hm l hl).chains] at hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact cval_in h seed _ _ _ _ _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨a,b,c,ha,hb,hc,he⟩ := (fpath_spec h hf).2.2.2.1
      rw [he] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | hx
      · exact ha
      · exact hb
      · exact hc
      · exact hR.2 x hx
    · exact hc 0 (by decide) x hx
    · exact hc 1 (by decide) x hx
    · exact hc 2 (by decide) x hx
    · exact hc 3 (by decide) x hx
  · have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
      unfold blk at hx
      split_ifs at hx with h3
      · exact path_in hm (l := 3) (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
      · exact path_in hm hl x (List.mem_of_mem_drop hx)
    have : InMerkle ((sentNodes f o).getD (slotBack gd.pos j.val) 0) := getD_in (by decide) (fun x hx => by
      rw [sent_eq] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (fpath_spec h hf).2.2.1 x hx
      · exact hb 0 (by decide) x hx
      · exact hb 1 (by decide) x hx
      · exact hb 2 (by decide) x hx
      · exact hb 3 (by decide) x hx) _
    exact Bind2.highOf_lt gd.pos (sentNodes f o) j this

end

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrOut
