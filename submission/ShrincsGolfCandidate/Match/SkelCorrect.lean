import ShrincsGolfCandidate.Match.SkelCorrOut
import ShrincsGolfCandidate.Match.Bind2Dec

/-!
# Correctness (`SkelCorrect.lean`)

`verify_sign`: whenever the signer returns a signature, the verifier accepts it, for every hash, key and message.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)

attribute [local irreducible] decodeHMsg decodeHMsgTarget authTopJoin decodeSig encodeSig wireHMsg96 wireHN merkleNodeOf

/-- A signature made of signed layers. -/
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : RVal) (sig : Sig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = encodeSig (mkSig r gd.pos f o)

theorem uLog_pos (p : HTPos) : 0 < p.uLog := by unfold HTPos.uLog; omega

attribute [local irreducible] decodeHWotsTarget wireHWots in
/-- **The few-time top with offers**: its pair is the honest one, and the leaf of layer 0 signs it with counter 0 and carry from `sib`. -/
theorem ftsOfferM_made (h : Hash) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) {f : FtsOut} {d0 : List Nat}
    (e : evalWithAnswerFn h (ftsOfferM seed gd sib) = some (f, d0)) :
    (∃ q, FMade h seed gd f q) ∧ WordAt h gd.pos 0 sib f.top 0 d0 := by
  rw [ftsOfferM, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · rw [evalWithAnswerFn_pure] at e; cases e
  obtain ⟨g1, g2⟩ := Signer.fullU_good h _ _ _ _ _ hq
  have g1 := Signer.pair_congr h (c := upCtx (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (c' := ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) rfl (uLog_pos gd.pos)
    (fun j hj => by funext i n a b; exact if_neg hj.ne) g1
  rw [show (upCtx (ftsCtx gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)).ask
    gd.pos.uLog 0 0 q.1.val q.2.val = wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val from if_pos rfl] at g2
  obtain ⟨d, d1, d2⟩ := accU_some g2
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, d1] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨⟨q, rfl, rfl, g1, rfl, rfl, rfl⟩, by decide, skipOK_rule d2, decodeTarget d1⟩

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (tipsL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

/-- A cached tree 2 entry for `lf3` is valid for every position with that `lf3`. -/
def Cache2Ok (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (lf3 : Nat) (tc : TreeCache) : Prop :=
  ∀ p : HTPos, p.lf3.val = lf3 →
    PairGood h (htCtx 2 (htTree 2 p.nat) (tipsL h seed 2 (htTree 2 p.nat))) (htShape 2) (htHeight 2) tc.pair ∧
    WordAt h p 3 ((authPath 3 (p.leafAt 3) q3).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp

/-- A cached tree 1 entry for `(lf3, lf2)` is valid (against the tree 2 cached for `lf3`). -/
def Cache1Ok (h : Hash) (seed : BitVec 128) (c2 : List (Nat × TreeCache)) (k : Nat × Nat) (tc : TreeCache) : Prop :=
  ∃ tc2, c2.lookup k.1 = some tc2 ∧ ∀ p : HTPos, p.lf3.val = k.1 → p.lf2.val = k.2 →
    PairGood h (htCtx 1 (htTree 1 p.nat) (tipsL h seed 1 (htTree 1 p.nat))) (htShape 1) (htHeight 1) tc.pair ∧
    WordAt h p 2 ((authPath 2 (p.leafAt 2) tc2.pair).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp

omit h3 in
theorem tree2_eq {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) : htTree 2 p.nat = htTree 2 q.nat ∧ p.leafAt 3 = q.leafAt 3 := by
  have := p.lf0.isLt; have := p.lf1.isLt; have := p.lf2.isLt; have := p.lf3.isLt
  have := q.lf0.isLt; have := q.lf1.isLt; have := q.lf2.isLt; have := q.lf3.isLt
  simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt, htN] at *; omega

omit h3 in
theorem tree1_eq {p q : HTPos} (h3 : p.lf3.val = q.lf3.val) (h2 : p.lf2.val = q.lf2.val) :
    htTree 1 p.nat = htTree 1 q.nat ∧ htTree 2 p.nat = htTree 2 q.nat ∧ p.leafAt 2 = q.leafAt 2 := by
  have := p.lf0.isLt; have := p.lf1.isLt; have := p.lf2.isLt; have := p.lf3.isLt
  have := q.lf0.isLt; have := q.lf1.isLt; have := q.lf2.isLt; have := q.lf3.isLt
  simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt, htN] at *; omega

theorem attempt_signed (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) (sig : Sig)
    (hc2 : ∀ tc, c2 = some tc → PairGood h (htCtx 2 (htTree 2 gd.pos.nat) (tipsL h seed 2 (htTree 2 gd.pos.nat))) (htShape 2) (htHeight 2) tc.pair ∧
      WordAt h gd.pos 3 ((authPath 3 (gd.pos.leafAt 3) q3).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp)
    (hc1 : ∀ tc, c1 = some tc → ∃ tc2, c2 = some tc2 ∧
      PairGood h (htCtx 1 (htTree 1 gd.pos.nat) (tipsL h seed 1 (htTree 1 gd.pos.nat))) (htShape 1) (htHeight 1) tc.pair ∧
      WordAt h gd.pos 2 ((authPath 2 (gd.pos.leafAt 2) tc2.pair).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp)
    (e : evalWithAnswerFn h (signAttemptM seed ⟨q3⟩ c2 c1 r gd) = .inr sig) :
    Signed h seed q3 gd r sig := by
  rw [signAttemptM, evalWithAnswerFn_bind] at e
  generalize hr2 : evalWithAnswerFn h (getTreeM seed gd.pos 2 ((authPath 3 (gd.pos.leafAt 3) q3).1.getD 0 0) c2) = x2 at e
  rcases x2 with _ | t2
  · cases e
  have ⟨g2, sv2, w3⟩ : PairGood h (htCtx 2 (htTree 2 gd.pos.nat) (tipsL h seed 2 (htTree 2 gd.pos.nat))) (htShape 2) (htHeight 2) t2.pair ∧
      (∀ sv, t2.saved = some sv → sv = allVals h seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2)) ∧
      WordAt h gd.pos 3 ((authPath 3 (gd.pos.leafAt 3) q3).1.getD 0 0) (nodesOf t2.pair) 0 t2.dsUp := by
    cases hcc2 : c2 with
    | some tc =>
      rw [hcc2, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr2; subst hr2
      obtain ⟨a, b⟩ := hc2 tc hcc2; exact ⟨a, (fun _ h => by cases h), b⟩
    | none =>
      rw [hcc2, getTreeM] at hr2
      obtain ⟨a, b, c⟩ := signTreeM_made h seed gd.pos (by decide) _ hr2
      exact ⟨a, fun sv hs => Option.some.inj (hs.symm.trans b), c⟩
  dsimp only at e; rw [evalWithAnswerFn_bind] at e
  generalize hr1 : evalWithAnswerFn h (getTreeM seed gd.pos 1 ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0) c1) = x1 at e
  rcases x1 with _ | t1
  · cases e
  have ⟨g1, sv1, w2⟩ : PairGood h (htCtx 1 (htTree 1 gd.pos.nat) (tipsL h seed 1 (htTree 1 gd.pos.nat))) (htShape 1) (htHeight 1) t1.pair ∧
      (∀ sv, t1.saved = some sv → sv = allVals h seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1)) ∧
      WordAt h gd.pos 2 ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0) (nodesOf t1.pair) 0 t1.dsUp := by
    cases hcc1 : c1 with
    | some tc =>
      rw [hcc1, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr1; subst hr1
      obtain ⟨tc2, hcc2, a, b⟩ := hc1 tc hcc1
      rw [hcc2, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr2; subst hr2
      exact ⟨a, (fun _ h => by cases h), b⟩
    | none =>
      rw [hcc1, getTreeM] at hr1
      obtain ⟨a, b, c⟩ := signTreeM_made h seed gd.pos (by decide) _ hr1
      exact ⟨a, fun sv hs => Option.some.inj (hs.symm.trans b), c⟩
  dsimp only at e; rw [evalWithAnswerFn_bind] at e
  rcases e0 : evalWithAnswerFn h (signTreeM seed gd.pos 0 ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0)) with _ | t0
  · rw [e0] at e; cases e
  rw [e0] at e; dsimp only at e; rw [evalWithAnswerFn_bind] at e
  obtain ⟨g0, sv0, w1⟩ := signTreeM_made h seed gd.pos (by decide) _ e0
  rcases hf : evalWithAnswerFn h (ftsOfferM seed gd ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0)) with _ | ⟨f, d0⟩
  · rw [hf] at e; cases e
  rw [hf] at e; dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Sum.inr.injEq] at e
  obtain ⟨⟨q, hq⟩, w0⟩ := ftsOfferM_made h seed gd _ hf
  have m3 := signTopM_made h seed gd.pos q3 h3 w3
  have m2 := openLayerM_made h seed gd.pos (by decide) t2 g2 sv2 w2
  have m1 := openLayerM_made h seed gd.pos (by decide) t1 g1 sv1 w1
  have m0 := openLayerM_made h seed gd.pos (by decide) t0 g0 (fun sv hs => Option.some.inj (hs.symm.trans sv0)) w0
  have et2 : (evalWithAnswerFn h (openLayerM seed gd.pos 2 t2 t1.dsUp)).top = nodesOf t2.pair := m2.top (by decide)
  have et1 : (evalWithAnswerFn h (openLayerM seed gd.pos 1 t1 t0.dsUp)).top = nodesOf t1.pair := m1.top (by decide)
  have et0 : (evalWithAnswerFn h (openLayerM seed gd.pos 0 t0 d0)).top = nodesOf t0.pair := m0.top (by decide)
  rw [← et2] at m3; rw [← et1] at m2; rw [← et0] at m1
  refine ⟨f, q, fun l => [evalWithAnswerFn h (openLayerM seed gd.pos 0 t0 d0), evalWithAnswerFn h (openLayerM seed gd.pos 1 t1 t0.dsUp),
      evalWithAnswerFn h (openLayerM seed gd.pos 2 t2 t1.dsUp), evalWithAnswerFn h (signTopM seed ⟨q3⟩ gd.pos t2.dsUp)].getD l (evalWithAnswerFn h (signTopM seed ⟨q3⟩ gd.pos t2.dsUp)),
    fun l => [f.top, (evalWithAnswerFn h (openLayerM seed gd.pos 0 t0 d0)).top, (evalWithAnswerFn h (openLayerM seed gd.pos 1 t1 t0.dsUp)).top,
      (evalWithAnswerFn h (openLayerM seed gd.pos 2 t2 t1.dsUp)).top].getD l 0,
    fun l => [d0, t0.dsUp, t1.dsUp, t2.dsUp].getD l [], fun l => [t0.pair, t1.pair, t2.pair, q3].getD l q3,
    hq, fun l hl => ?_, rfl, rfl, rfl, rfl, rfl, e.symm⟩
  interval_cases l
  · exact m0
  · exact m1
  · exact m2
  · exact m3

theorem attempt_cache (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) {l : Nat} {tc2? tc1? : Option TreeCache}
    (hc2 : ∀ tc, c2 = some tc → Cache2Ok h seed q3 gd.pos.lf3.val tc)
    (hc1 : ∀ tc, c1 = some tc → ∃ tc2, c2 = some tc2 ∧ ∀ p : HTPos, p.lf3.val = gd.pos.lf3.val → p.lf2.val = gd.pos.lf2.val →
      PairGood h (htCtx 1 (htTree 1 p.nat) (tipsL h seed 1 (htTree 1 p.nat))) (htShape 1) (htHeight 1) tc.pair ∧
      WordAt h p 2 ((authPath 2 (p.leafAt 2) tc2.pair).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp)
    (e : evalWithAnswerFn h (signAttemptM seed ⟨q3⟩ c2 c1 r gd) = .inl (l, tc2?, tc1?)) :
    (∀ tc, tc2? = some tc → Cache2Ok h seed q3 gd.pos.lf3.val tc) ∧
    (∀ tc, tc1? = some tc → ∃ tc2, tc2? = some tc2 ∧ ∀ p : HTPos, p.lf3.val = gd.pos.lf3.val → p.lf2.val = gd.pos.lf2.val →
      PairGood h (htCtx 1 (htTree 1 p.nat) (tipsL h seed 1 (htTree 1 p.nat))) (htShape 1) (htHeight 1) tc.pair ∧
      WordAt h p 2 ((authPath 2 (p.leafAt 2) tc2.pair).1.getD 0 0) (nodesOf tc.pair) 0 tc.dsUp) ∧
    (∀ tc2 tc2', c2 = some tc2 → tc2? = some tc2' → tc2' = tc2) := by
  rw [signAttemptM, evalWithAnswerFn_bind] at e
  generalize hr2 : evalWithAnswerFn h (getTreeM seed gd.pos 2 ((authPath 3 (gd.pos.leafAt 3) q3).1.getD 0 0) c2) = x2 at e
  rcases x2 with c | t2
  · rw [evalWithAnswerFn_pure, Sum.inl.injEq] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hsame2 : ∀ tc2, c2 = some tc2 → (⟨t2.pair, t2.dsUp⟩ : TreeCache) = tc2 := fun tc2 hcc2 => by
    rw [hcc2, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr2; subst hr2; rfl
  have hok2 : Cache2Ok h seed q3 gd.pos.lf3.val ⟨t2.pair, t2.dsUp⟩ := by
    cases hcc2 : c2 with
    | some tc =>
      rw [hcc2, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr2; subst hr2; exact hc2 tc hcc2
    | none =>
      rw [hcc2, getTreeM] at hr2
      obtain ⟨g2, -, w3⟩ := signTreeM_made h seed gd.pos (by decide) _ hr2
      intro p hp
      obtain ⟨et, el⟩ := tree2_eq hp
      refine ⟨?_, ?_⟩
      · rw [et]; exact g2
      · refine ⟨w3.lim, w3.rule, ?_⟩
        have htr : htTree 3 p.nat = htTree 3 gd.pos.nat := by rw [Bind2.tree_three, Bind2.tree_three]
        rw [htr, el]; exact w3.dec
  dsimp only at e; rw [evalWithAnswerFn_bind] at e
  generalize hr1 : evalWithAnswerFn h (getTreeM seed gd.pos 1 ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0) c1) = x1 at e
  rcases x1 with c | t1
  · rw [evalWithAnswerFn_pure, Sum.inl.injEq] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ⟨(fun _ h => Option.some.inj h ▸ hok2), (fun _ h => by cases h), (fun tc2 tc2' hcc2 h => Option.some.inj h ▸ hsame2 tc2 hcc2)⟩
  have hok1 : ∀ p : HTPos, p.lf3.val = gd.pos.lf3.val → p.lf2.val = gd.pos.lf2.val →
      PairGood h (htCtx 1 (htTree 1 p.nat) (tipsL h seed 1 (htTree 1 p.nat))) (htShape 1) (htHeight 1) t1.pair ∧
      WordAt h p 2 ((authPath 2 (p.leafAt 2) t2.pair).1.getD 0 0) (nodesOf t1.pair) 0 t1.dsUp := by
    cases hcc1 : c1 with
    | some tc =>
      rw [hcc1, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr1; subst hr1
      obtain ⟨tc2, hcc2, f⟩ := hc1 tc hcc1
      rw [hcc2, getTreeM, evalWithAnswerFn_pure, Sum.inr.injEq] at hr2; subst hr2; exact f
    | none =>
      rw [hcc1, getTreeM] at hr1
      obtain ⟨g1, -, w2⟩ := signTreeM_made h seed gd.pos (by decide) _ hr1
      intro p hp3 hp2
      obtain ⟨et1, et2, el2⟩ := tree1_eq hp3 hp2
      refine ⟨?_, ?_⟩
      · rw [et1]; exact g1
      · refine ⟨w2.lim, w2.rule, ?_⟩
        rw [et2, el2]; exact w2.dec
  dsimp only at e; rw [evalWithAnswerFn_bind] at e
  rcases e0 : evalWithAnswerFn h (signTreeM seed gd.pos 0 ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0)) with c | t0
  · rw [e0, evalWithAnswerFn_pure, Sum.inl.injEq] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ⟨fun _ h => Option.some.inj h ▸ hok2, fun _ h => ⟨⟨t2.pair, t2.dsUp⟩, rfl, Option.some.inj h ▸ hok1⟩, fun tc2 tc2' hcc2 h => Option.some.inj h ▸ hsame2 tc2 hcc2⟩
  rw [e0] at e; dsimp only at e; rw [evalWithAnswerFn_bind] at e
  rcases hf : evalWithAnswerFn h (ftsOfferM seed gd ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0)) with _ | ⟨f, d0⟩
  · rw [hf, evalWithAnswerFn_pure, Sum.inl.injEq] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact ⟨fun _ h => Option.some.inj h ▸ hok2, fun _ h => ⟨⟨t2.pair, t2.dsUp⟩, rfl, Option.some.inj h ▸ hok1⟩, fun tc2 tc2' hcc2 h => Option.some.inj h ▸ hsame2 tc2 hcc2⟩
  · rw [hf] at e; dsimp only at e; rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e; cases e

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

theorem loop_signed (msg : Message) (r0 : RVal) (sig : Sig) : ∀ fuel trial rej bad3 bad2 c2 c1,
    (∀ k tc, c2.lookup k = some tc → Cache2Ok h seed q3 k tc) →
    (∀ k tc, c1.lookup k = some tc → Cache1Ok h seed c2 k tc) →
    evalWithAnswerFn h (signLoopM seed msg ⟨q3⟩ r0 fuel trial rej bad3 bad2 c2 c1) = some sig →
    ∃ r gd, decodeHMsg (h (wireHMsg96 r msg)) = some (gd, (authTopStrip (topSib ⟨q3⟩ gd.pos.lf3.val)).2) ∧ Signed h seed q3 gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej bad3 bad2 c2 c1 _ _ e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej bad3 bad2 c2 c1 hc2 hc1 e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib ⟨q3⟩ lf3)).2) (h (wireHMsg96 (rAt r0 trial) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ _ _ _ hc2 hc1 e
    · rw [hd] at e
      dsimp only at e
      by_cases hb : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb] at e; exact ih _ _ _ _ _ _ hc2 hc1 e
      · rw [if_neg hb, evalWithAnswerFn_bind] at e
        rcases hs : evalWithAnswerFn h (signAttemptM seed ⟨q3⟩ (c2.lookup gd.pos.lf3.val) (c1.lookup (gd.pos.lf3.val, gd.pos.lf2.val)) (rAt r0 trial) gd) with x | s
        · obtain ⟨l, tc2?, tc1?⟩ := x
          rw [hs] at e
          dsimp only at e
          by_cases h4 : 3 < l
          · rw [if_pos h4, evalWithAnswerFn_pure] at e; cases e
          rw [if_neg h4] at e
          by_cases hr : rej + 1 > REJ_CAP
          · rw [if_pos hr, evalWithAnswerFn_pure] at e; cases e
          · rw [if_neg hr] at e
            obtain ⟨ha2, ha1, hsame⟩ := attempt_cache h3 (c2.lookup gd.pos.lf3.val) (c1.lookup (gd.pos.lf3.val, gd.pos.lf2.val)) (rAt r0 trial) gd
              (fun tc htc => hc2 _ tc htc) (fun tc htc => hc1 _ tc htc) hs
            refine ih _ _ _ _ _ _ (fun k tc htc => ?_) (fun k tc htc => ?_) e
            · cases h2e : tc2? with
              | none => rw [h2e] at htc; exact hc2 k tc htc
              | some tc2 =>
                rw [h2e] at htc
                simp only [List.lookup_cons] at htc
                by_cases hk : (k == gd.pos.lf3.val) = true
                · rw [hk] at htc; obtain rfl := Option.some.inj htc; rw [beq_iff_eq.1 hk]; exact ha2 tc2 h2e
                · rw [Bool.eq_false_iff.2 hk] at htc; exact hc2 k tc htc
            · have h2pres : ∀ k0 tc0, c2.lookup k0 = some tc0 → (match tc2? with | some tc => (gd.pos.lf3.val, tc) :: c2 | none => c2).lookup k0 = some tc0 := fun k0 tc0 h0 => by
                cases h2e : tc2? with
                | none => exact h0
                | some tc2 =>
                  simp only [List.lookup_cons]
                  by_cases hk : (k0 == gd.pos.lf3.val) = true
                  · rw [hk]; have hke := beq_iff_eq.1 hk; rw [hke] at h0; rw [hsame tc0 tc2 h0 h2e]
                  · rw [Bool.eq_false_iff.2 hk]; exact h0
              cases h1e : tc1? with
              | none =>
                rw [h1e] at htc
                obtain ⟨tc2, hlu, hf⟩ := hc1 k tc htc
                exact ⟨tc2, h2pres k.1 tc2 hlu, hf⟩
              | some tc1 =>
                rw [h1e] at htc
                simp only [List.lookup_cons] at htc
                by_cases hk : (k == (gd.pos.lf3.val, gd.pos.lf2.val)) = true
                · rw [hk] at htc; obtain rfl := Option.some.inj htc; obtain rfl := beq_iff_eq.1 hk
                  obtain ⟨tc2, h2e, hf⟩ := ha1 tc1 h1e
                  refine ⟨tc2, ?_, hf⟩
                  rw [h2e]; simp only [List.lookup_cons, beq_self_eq_true]
                · rw [Bool.eq_false_iff.2 hk] at htc
                  obtain ⟨tc2, hlu, hf⟩ := hc1 k tc htc
                  exact ⟨tc2, h2pres k.1 tc2 hlu, hf⟩
        · rw [hs] at e
          dsimp only at e
          rw [evalWithAnswerFn_pure, Option.some.injEq] at e
          subst e
          exact ⟨_, gd, digestTarget hd, attempt_signed h3 _ _ _ gd s (fun tc htc => hc2 _ tc htc gd.pos rfl)
            (fun tc htc => by obtain ⟨tc2, hlu, hf⟩ := hc1 _ tc htc; exact ⟨tc2, hlu, hf gd.pos rfl rfl⟩) hs⟩

end

/-! ### The verifier -/

theorem verify_run {h : Hash} {pk pk' : PublicKey} {msg : Message} {sig : Sig} {sg : ParsedSig} {r : RVal} {gd : GoodDigest} {c t : Nat}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 : PublicKey} (h1 : decodeSig sig = some sg) (h2 : sg.r = r) (h3 : decodeHMsg (h (wireHMsg96 r msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c = some t) (hp : padOK gd.pos sg = true) (h5 : evalWithAnswerFn h (ftsVerifyM gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 0 m0) = some (m1, a0)) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 2 m2) = some (m3, a2)) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 3 m3) = some (m4, pk')) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = (pk' == pk) := by
  subst h2
  unfold verifyIdeal
  rw [h1]; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3]; dsimp only
  rw [h4]; dsimp only
  rw [hp, Bool.not_true, if_neg Bool.false_ne_true, evalWithAnswerFn_bind, h5, evalWithAnswerFn_bind, l0]; dsimp only
  rw [evalWithAnswerFn_bind, l1]; dsimp only
  rw [evalWithAnswerFn_bind, l2]; dsimp only
  rw [evalWithAnswerFn_bind, l3]; dsimp only
  rw [evalWithAnswerFn_pure]

theorem out_top (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).authTopRem = (authTopStrip ((o 3).path.getLastD 0)).1 := by rw [mkSig]

theorem verify_signed (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (msg : Message) (r : RVal)
    (gd : GoodDigest) (sig : Sig) (hd : decodeHMsg (h (wireHMsg96 r msg)) = some (gd, (authTopStrip (topSib ⟨q3⟩ gd.pos.lf3.val)).2))
    (hs : Signed h seed q3 gd r sig) : evalWithAnswerFn h (verifyIdeal (pkRootOf (h (wireHN 3 0 0 8 0 (nodesOf q3).1 (nodesOf q3).2))) msg sig) = true := by
  obtain ⟨f, q, o, m, ds, w, hf, hm, hw, e0, e1, e2, e3, rfl⟩ := hs
  have hl := fun l hl => layer_fwd h hl (hm l hl) (out_sent r hf hm hl)
  have l0 := hl 0 (by decide); have l1 := hl 1 (by decide); have l2 := hl 2 (by decide); have l3 := hl 3 (by decide)
  rw [if_neg (by decide), ← (hm 0 (by decide)).top (by decide), e0] at l0
  rw [if_neg (by decide), ← (hm 1 (by decide)).top (by decide), e1] at l1
  rw [if_neg (by decide), ← (hm 2 (by decide)).top (by decide), e2] at l2
  rw [if_pos rfl, hw, Bind2.tree_three, e3] at l3
  have ht : topSib ⟨q3⟩ gd.pos.lf3.val = (o 3).path.getLastD 0 := by
    have e' := (hm 3 (by decide)).path
    rw [hw] at e'
    rw [e']; rfl
  rw [ht] at hd
  rw [verify_run (hde _ (out_encodable r hf hm)) rfl hd (by rw [out_top]; exact authTop_join (top_in hf hm)) (out_pad r hf hm) (out_fts r hf hm) l0 l1 l2 l3]
  exact beq_self_eq_true _

section
attribute [local irreducible] htShape searchM signLoopM htTreeM tipsL pkRootOf

theorem keygen_eq {h : Hash} {sk : SecretKey} {t : TreeOut} {q3 : VT × VT} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t) (hq : t.top = some q3) :
    evalWithAnswerFn h (keygenIdeal sk) = pkRootOf (h (wireHN 3 0 0 8 0 (nodesOf q3).1 (nodesOf q3).2)) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ht, hq, Option.map_some, Option.getD_some]

theorem sign_inv {h : Hash} {sk : SecretKey} {t : TreeOut} {msg : Message} {sig : Sig} {fuel : Nat} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    ∃ q3 r0, t.top = some q3 ∧ evalWithAnswerFn h (signLoopM (skSeedOf sk) msg ⟨q3⟩ r0 fuel 0 0 [] [] [] []) = some sig := by
  unfold signWithFuel at hs
  rw [evalWithAnswerFn_bind, ht] at hs
  obtain ⟨tips, _ | q3⟩ := t
  · dsimp only at hs; rw [evalWithAnswerFn_pure] at hs; cases hs
  · dsimp only at hs; rw [evalWithAnswerFn_bind] at hs; exact ⟨q3, _, rfl, hs⟩

theorem verify_fuel (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ht := eval_tree h (skSeedOf sk) (l := 3) (by decide) 0
  obtain ⟨q3, r0, hq, hs⟩ := sign_inv ht hs
  rw [keygen_eq ht hq]
  obtain ⟨r, gd, hd, hsig⟩ := loop_signed (Signer.search2M_good h _ _ _ _ hq) msg r0 sig _ _ _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hs
  exact verify_signed hde msg r gd sig hd hsig

end

/-- **Whenever the signer returns a signature, the verifier accepts it**, for every hash, key and message. -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  unfold signIdeal at hs
  exact verify_fuel (fun _ => Bind2.decode_encode) _ h sk msg sig hs

end ShrincsGolfCandidate.S2769.Corr
