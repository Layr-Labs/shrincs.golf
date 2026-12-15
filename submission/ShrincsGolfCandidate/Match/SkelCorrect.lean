import ShrincsGolfCandidate.Match.SkelCorrOut
import ShrincsGolfCandidate.Match.Bind2Dec

/-!
# Correctness (`SkelCorrect.lean`)

`verify_sign`: whenever the signer returns a signature, the verifier accepts it, for every hash, key and message.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)

attribute [local irreducible] decodeHMsg decodeHMsgTarget authTopJoin decodeSig encodeSig wireHMsg wireHN merkleNodeOf

/-- A signature made of signed layers. -/
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : MRVal) (sig : Sig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = encodeSig (mkSig r gd.pos f o)

attribute [local irreducible] decodeHWotsTarget wireHWots evalWithAnswerFn fullU

/-- An accepted offer gives both a good pair below the root and a word at the parent. -/
theorem offer_good (h : Hash) (c : Ctx) (t : Tr) (k : Nat) (hk : 0 < k) (p : HTPos)
    {l : Nat} (hl : l < 4) (up q : VT × VT)
    (e : evalWithAnswerFn h (fullU (upCtx c k l (htTree l p.nat) (p.leafAt l))
      (accU (skipOK l) l (auth0Strip l (sibling p l up)).2) t k) = some q) :
    PairGood h c t k q ∧
    WordAt h p l up (nodesOf q) 0 ((decodeHWotsTarget l (auth0Strip l (sibling p l up)).2
      (h (wireHWots l (htTree l p.nat) (p.leafAt l) 0 q.1.val q.2.val))).getD []) := by
  obtain ⟨g, a⟩ := Signer.fullU_good h _ _ _ _ _ e
  refine ⟨Signer.pair_congr h (c' := c) (c := upCtx c k l (htTree l p.nat) (p.leafAt l)) rfl rfl hk
    (fun j hj => by funext i n x y; exact if_neg hj.ne) g, ?_⟩
  rw [show (upCtx c k l (htTree l p.nat) (p.leafAt l)).ask k 0 0 q.1.val q.2.val =
    wireHWots l (htTree l p.nat) (p.leafAt l) 0 q.1.val q.2.val from if_pos rfl] at a
  obtain ⟨ds, hd, ho⟩ := accU_some a
  rw [hd]
  exact ⟨by interval_cases l <;> decide, skipOK_rule ho, decodeTarget hd⟩

theorem ftsOfferM_made (h : Hash) (seed : BitVec 128) (gd : GoodDigest) (up : VT × VT)
    {f : FtsOut} {d0 : List Nat}
    (e : evalWithAnswerFn h (ftsOfferM seed gd (sibling gd.pos 0 up)) = some (f, d0)) :
    (∃ q, FMade h seed gd f q) ∧ WordAt h gd.pos 0 up f.top 0 d0 := by
  rw [ftsOfferM, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · rw [evalWithAnswerFn_pure] at e; cases e
  obtain ⟨g, hw⟩ := offer_good h _ _ (gd.pos.uLog+2) (by omega) gd.pos (l := 0) (by decide) up q hq
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hm : FMade h seed gd (openFts gd q (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).2.1
    (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).2.2) q := ⟨g,rfl⟩
  refine ⟨⟨q,hm⟩, ?_⟩
  rw [hm.top]
  exact hw

/-- At a fixed tree key the next leaf and all its ancestors are fixed. -/
theorem same_parent {l : Nat} (hl : l < 3) {p r : HTPos} (e : htTree l p.nat = htTree l r.nat) :
    htTree (l+1) p.nat = htTree (l+1) r.nat ∧ p.leafAt (l+1) = r.leafAt (l+1) := by
  have hp0 : p.lf0.val < 512 := p.lf0.isLt
  have hp1 : p.lf1.val < 992 := p.lf1.isLt
  have hp2 : p.lf2.val < 512 := p.lf2.isLt
  have hr0 : r.lf0.val < 512 := r.lf0.isLt
  have hr1 : r.lf1.val < 992 := r.lf1.isLt
  have hr2 : r.lf2.val < 512 := r.lf2.isLt
  interval_cases l <;> norm_num [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at e ⊢ <;> omega

abbrev Wins := List ((Nat × Nat) × Selected)
def parent (q3 : VT × VT) (ws : Wins) (p : HTPos) (l : Nat) : Option (VT × VT) :=
  if l = 3 then some q3 else (ws.lookup (l,htTree l p.nat)).map Selected.pair

def GoodWin (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (w : Selected) : Prop :=
  PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) w.pair

/-- Every stored pair has a valid word tied to the parent actually in the cache. -/
def CacheOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (ws : Wins) : Prop :=
  ∀ (p : HTPos) (l : Nat), l < 3 → ∀ w, ws.lookup (l,htTree l p.nat) = some w →
    GoodWin h seed p l w ∧ ∃ up, parent q3 ws p (l+1) = some up ∧ WordAt h p (l+1) up (nodesOf w.pair) 0 w.word

theorem parent_keep {ws : Wins} {key : Nat × Nat} (miss : ws.lookup key = none) (w : Selected)
    {q3 up : VT × VT} {p : HTPos} {l : Nat} (e : parent q3 ws p l = some up) :
    parent q3 ((key,w)::ws) p l = some up := by
  unfold parent at *
  split_ifs at * with h
  · exact e
  rw [List.lookup_cons]
  cases he : (l, htTree l p.nat) == key with
  | false => exact e
  | true => rw [eq_of_beq he, miss] at e; cases e

theorem cache_add {h : Hash} {seed : BitVec 128} {q3 up : VT × VT} {ws : Wins} {l : Nat}
    {p : HTPos} {w : Selected} (hc : CacheOK h seed q3 ws) (hl : l < 3)
    (miss : ws.lookup (l,htTree l p.nat) = none) (hp : parent q3 ws p (l+1) = some up)
    (g : GoodWin h seed p l w) (hw : WordAt h p (l+1) up (nodesOf w.pair) 0 w.word) :
    CacheOK h seed q3 (((l,htTree l p.nat),w)::ws) := by
  intro r j hj v hv
  rw [List.lookup_cons] at hv
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false =>
    rw [he] at hv
    obtain ⟨g',u,hu,hw'⟩ := hc r j hj v hv
    exact ⟨g',u,parent_keep miss w hu,hw'⟩
  | true =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    obtain ⟨et',ef⟩ := same_parent hj et
    refine ⟨?_,up,parent_keep miss w ?_,hw.lim,hw.rule,?_⟩
    · unfold GoodWin; rw [et]; exact g
    · unfold parent; rw [et']; exact hp
    · unfold sibling; rw [et',ef]; exact hw.dec

theorem signTreeM_made {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
    (p : HTPos) {l : Nat} (hl : l < 3) {c c' : PrefixCache} (hc : CacheOK h seed q3 c.wins)
    {up : VT × VT} (hp : parent q3 c.wins p (l+1) = some up) {w : Selected} {a : Active}
    (e : evalWithAnswerFn h (signTreeM seed p l (sibling p (l+1) up) c) = some (w,a,c')) :
    CacheOK h seed q3 c'.wins ∧ parent q3 c'.wins p l = some w.pair ∧ GoodWin h seed p l w ∧
      WordAt h p (l+1) up (nodesOf w.pair) 0 w.word ∧ a = activeAt h seed l (htTree l p.nat) (p.leafAt l) := by
  have hl4 : l < 4 := by omega
  rw [signTreeM] at e
  dsimp only at e
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, ← coef, eval_leaf, evalWithAnswerFn_pure] at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e) |>.imp_right Prod.mk.inj
    obtain ⟨g,u,hu,hw⟩ := hc p l hl v hit
    rw [hp] at hu
    cases hu
    exact ⟨hc,by rw [parent, if_neg hl.ne, hit]; rfl,g,hw,rfl⟩
  | none =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, eval_leaves h seed hl4 _ _ (by rintro i ⟨⟩; exact leafAt_lt p l hl4),
      evalWithAnswerFn_bind] at e
    dsimp only at e
    generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
    rcases s with _ | q
    · rw [evalWithAnswerFn_pure] at e; cases e
    obtain ⟨g,hw⟩ := offer_good h _ _ (htHeight l) (by interval_cases l <;> decide) p (l := l+1) (by omega) up q hq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at e
    rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    refine ⟨cache_add hc hl hit hp g ?_, ?_, g, ?_, rfl⟩
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw
    · simp [parent, hl.ne]
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw

theorem open_made {h : Hash} {seed : BitVec 128} {p : HTPos} {l : Nat} {w : Selected} {a : Active}
    {ds : List Nat} {msg : Node × Node} (g : GoodWin h seed p l w)
    (ha : a = activeAt h seed l (htTree l p.nat) (p.leafAt l)) (hw : WordAt h p l w.pair msg 0 ds) :
    Made h seed p l msg (openLayer p l w a ds) ds w.pair := by
  subst a
  exact ⟨hw.lim,hw.rule,hw.dec,eval_openLayer h seed p l w ds,g,rfl,rfl,fun _ => rfl⟩

def AttemptOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : MRVal) :
    PrefixCache ⊕ Sig → Prop
  | .inl c => CacheOK h seed q3 c.wins
  | .inr sig => Signed h seed q3 gd r sig

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

attribute [local irreducible] signTreeM ftsOfferM signTopM openLayer in
set_option maxHeartbeats 600000 in
theorem attempt_signed (r : MRVal) (gd : GoodDigest) (c : PrefixCache) (hc : CacheOK h seed q3 c.wins) :
    AttemptOK h seed q3 gd r (evalWithAnswerFn h (signAttemptM seed ⟨q3, cache3 h seed⟩ r gd c)) := by
  unfold signAttemptM
  dsimp only
  split
  · rw [evalWithAnswerFn_pure]; exact hc
  rw [evalWithAnswerFn_bind]
  rcases e2 : evalWithAnswerFn h (signTreeM seed gd.pos 2 (sibling gd.pos 3 q3) c) with _ | ⟨w2,a2,c2⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc
  obtain ⟨hc2,hp2,g2,hw3,ha2⟩ := signTreeM_made gd.pos (l := 2) (by decide) hc (up := q3) rfl e2
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e1 : evalWithAnswerFn h (signTreeM seed gd.pos 1 (sibling gd.pos 2 w2.pair) c2) with _ | ⟨w1,a1,c1⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc2
  obtain ⟨hc1,hp1,g1,hw2,ha1⟩ := signTreeM_made gd.pos (l := 1) (by decide) hc2 hp2 e1
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases e0 : evalWithAnswerFn h (signTreeM seed gd.pos 0 (sibling gd.pos 1 w1.pair) c1) with _ | ⟨w0,a0,c0⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc1
  obtain ⟨hc0,_,g0,hw1,ha0⟩ := signTreeM_made gd.pos (l := 0) (by decide) hc1 hp1 e0
  dsimp only
  rw [evalWithAnswerFn_bind]
  rcases ef : evalWithAnswerFn h (ftsOfferM seed gd (sibling gd.pos 0 w0.pair)) with _ | ⟨f,d0⟩
  · dsimp only; rw [evalWithAnswerFn_pure]; exact hc0
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, AttemptOK]
  obtain ⟨⟨q,hq⟩,hw0⟩ := ftsOfferM_made h seed gd w0.pair ef
  let o3 := evalWithAnswerFn h (signTopM seed ⟨q3, cache3 h seed⟩ gd.pos w2.word)
  let os := [openLayer gd.pos 0 w0 a0 d0, openLayer gd.pos 1 w1 a1 w0.word, openLayer gd.pos 2 w2 a2 w1.word, o3]
  refine ⟨f,q,fun l => os.getD l o3,fun l => [f.top,nodesOf w0.pair,nodesOf w1.pair,nodesOf w2.pair].getD l 0,
    fun l => [d0,w0.word,w1.word,w2.word].getD l [],fun l => [w0.pair,w1.pair,w2.pair,q3].getD l q3,
    hq,fun l hl => ?_,rfl,rfl,?_,?_,?_,rfl⟩
  · interval_cases l
    · exact open_made g0 ha0 hw0
    · exact open_made g1 ha1 hw1
    · exact open_made g2 ha2 hw2
    · exact signTopM_made h seed gd.pos q3 h3 hw3
  all_goals unfold os openLayer; rfl

omit h3 in
attribute [local semireducible] decodeHMsgTarget in
theorem digestTarget {t : Nat → Nat} {a : BitVec 256} {gd : GoodDigest} (e : decodeHMsgTarget t a = some gd) : decodeHMsg a = some (gd, t gd.pos.lf3.val) := by
  unfold decodeHMsgTarget at e
  rcases hd : decodeHMsg a with _ | ⟨g, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    subst e; rw [hc]

theorem loop_signed (msg : Message) (r0 : MRVal) (sig : Sig) : ∀ fuel trial rej c, CacheOK h seed q3 c.wins →
    evalWithAnswerFn h (signLoopM seed msg ⟨q3, cache3 h seed⟩ r0 fuel trial rej c) = some sig →
    ∃ r : MRVal, ∃ gd, decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, (authTopStrip (topSib ⟨q3, cache3 h seed⟩ gd.pos.lf3.val)).2) ∧ Signed h seed q3 gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej c hc e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej c hc e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib ⟨q3, cache3 h seed⟩ lf3)).2) (h (wireHMsg (widen (rAtM r0 trial)) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ hc e
    rw [hd] at e
    dsimp only at e
    by_cases hb : c.banned gd.pos = true
    · rw [if_pos hb] at e; exact ih _ _ _ hc e
    rw [if_neg hb, evalWithAnswerFn_bind] at e
    have hs := attempt_signed h3 (rAtM r0 trial) gd c hc
    generalize evalWithAnswerFn h (signAttemptM _ _ _ _ _) = res at hs e
    rcases res with c' | s
    · dsimp only at e
      split_ifs at e
      · rw [evalWithAnswerFn_pure] at e; cases e
      · exact ih _ _ _ hs e
    · dsimp only at e
      rw [evalWithAnswerFn_pure, Option.some.injEq] at e
      subst s
      exact ⟨_,gd,digestTarget hd,hs⟩

end

/-! ### The verifier -/

private theorem verifyBody_eval
    {h : Hash} {dec : Option ParsedSig} {qMsg : ParsedSig → Query}
    {decH : BitVec 256 → Option (GoodDigest × Nat)} {join : ParsedSig → Nat → Option Nat}
    {pad : GoodDigest → ParsedSig → Bool}
    {fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node)}
    {lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey))}
    {pk pk' : PublicKey} {sg : ParsedSig} {gd : GoodDigest} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey}
    (h1 : dec = some sg) (h3 : decH (h (qMsg sg)) = some (gd, c))
    (h4 : join sg c = some t) (hp : pad gd sg = true) (h5 : evalWithAnswerFn h (fts gd sg) = m0)
    (l0 : evalWithAnswerFn h (lay gd sg t 0 m0) = some (m1, a0))
    (l1 : evalWithAnswerFn h (lay gd sg t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (lay gd sg t 2 m2) = some (m3, a2))
    (l3 : evalWithAnswerFn h (lay gd sg t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyBody dec qMsg decH join pad fts lay pk) = (pk' == pk) := by
  unfold verifyBody
  rw [h1]; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3]; dsimp only
  rw [h4]; dsimp only
  rw [hp, Bool.not_true, if_neg Bool.false_ne_true, evalWithAnswerFn_bind, h5, evalWithAnswerFn_bind, l0]; dsimp only
  rw [evalWithAnswerFn_bind, l1]; dsimp only
  rw [evalWithAnswerFn_bind, l2]; dsimp only
  rw [evalWithAnswerFn_bind, l3]; dsimp only
  rw [evalWithAnswerFn_pure]

theorem verify_run {h : Hash} {pk pk' : PublicKey} {msg : Message} {sig : Sig} {sg : ParsedSig} {r : MRVal} {gd : GoodDigest} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey} (h1 : decodeSig sig = some sg) (h2 : sg.r = r) (h3 : decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c = some t) (hp : padOK gd.pos sg = true) (h5 : evalWithAnswerFn h (ftsVerifyM gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 0 m0) = some (m1, a0)) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 2 m2) = some (m3, a2)) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg (pkUnpackSum pk) t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = (pk' == pk) := by
  subst h2
  exact verifyBody_eval h1 h3 h4 hp h5 l0 l1 l2 l3

theorem out_top (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).authTopRem = (authTopStrip ((o 3).path.getLastD 0)).1 := by rw [mkSig]

theorem verify_signed (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (msg : Message) (r : MRVal)
    (gd : GoodDigest) (sig : Sig) (hd : decodeHMsg (h (wireHMsg (widen r) msg)) = some (gd, (authTopStrip (topSib ⟨q3, cache3 h seed⟩ gd.pos.lf3.val)).2))
    (hs : Signed h seed q3 gd r sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (pkChainM (nodesOf q3))) msg sig) = true := by
  obtain ⟨f, q, o, m, ds, w, hf, hm, hw, e0, e1, e2, e3, rfl⟩ := hs
  let pk := evalWithAnswerFn h (pkChainM (nodesOf q3))
  have hl := fun l hl => layer_fwd h hl (hm l hl) (out_sent r hf hm (pkUnpackSum pk) hl) (by
    rintro rfl
    rw [hw, show pkUnpackSum pk = _ from pkChainM_sum h (nodesOf q3), Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
    rfl)
  have l0 := hl 0 (by decide); have l1 := hl 1 (by decide); have l2 := hl 2 (by decide); have l3 := hl 3 (by decide)
  rw [if_neg (by decide), ← (hm 0 (by decide)).top (by decide), e0] at l0
  rw [if_neg (by decide), ← (hm 1 (by decide)).top (by decide), e1] at l1
  rw [if_neg (by decide), ← (hm 2 (by decide)).top (by decide), e2] at l2
  rw [if_pos rfl, hw, e3] at l3
  have ht : topSib ⟨q3, cache3 h seed⟩ gd.pos.lf3.val = (o 3).path.getLastD 0 := by
    rw [(hm 3 (by decide)).path, hw]
    rfl
  rw [ht] at hd
  rw [verify_run (hde _ (out_encodable r hf hm)) rfl hd (by rw [out_top]; exact authTop_join (top_in hm)) (pad_fwd (out_stream r gd.pos f o)) (out_fts (o := o) r hf) l0 l1 l2 l3]
  exact beq_self_eq_true _

section
attribute [local irreducible] htShape searchM signLoopM htTreeM nodesL pkRootOf

theorem keygen_eq {h : Hash} {sk : SecretKey} {t : TreeOut} {q3 : VT × VT} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t) (hq : t.top = some q3) :
    evalWithAnswerFn h (keygenIdeal sk) = evalWithAnswerFn h (pkChainM (nodesOf q3)) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind, ht, hq, Option.map_some, Option.getD_some]

theorem sign_inv {h : Hash} {sk : SecretKey} {t : TreeOut} {msg : Message} {sig : Sig} {fuel : Nat} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    ∃ q3 r0, t.top = some q3 ∧ evalWithAnswerFn h (signLoopM (skSeedOf sk) msg ⟨q3, cache3 h (skSeedOf sk)⟩ r0 fuel 0 0 {}) = some sig := by
  unfold signWithFuel at hs
  rw [evalWithAnswerFn_bind, eval_sparse_tree, ht] at hs
  obtain ⟨_ | q3⟩ := t
  · dsimp only at hs; rw [evalWithAnswerFn_pure] at hs; cases hs
  · dsimp only at hs; rw [evalWithAnswerFn_bind] at hs; exact ⟨q3, _, rfl, hs⟩

theorem verify_fuel (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ht := eval_tree h (skSeedOf sk) (l := 3) (by decide) 0
  obtain ⟨q3, r0, hq, hs⟩ := sign_inv ht hs
  rw [keygen_eq ht hq]
  have hempty : CacheOK h (skSeedOf sk) q3 [] := by intro p l hl w e; cases e
  obtain ⟨r, gd, hd, hsig⟩ := loop_signed (Signer.search2M_good h _ _ _ _ hq) msg r0 sig fuel 0 0 {} hempty hs
  exact verify_signed hde msg r gd sig hd hsig

end

/-- **Whenever the signer returns a signature, the verifier accepts it**, for every hash, key and message. -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  unfold signIdeal at hs
  exact verify_fuel (fun _ => Bind2.decode_encode) _ h sk msg sig hs

end ShrincsGolfCandidate.S2769.Corr
