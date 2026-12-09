import ShrincsGolfCandidate.Match.SkelCorrOut
import ShrincsGolfCandidate.Match.Bind2Dec

/-!
# Correctness (`SkelCorrect.lean`)

`verify_sign`: whenever the signer returns a signature, the verifier accepts it, for every hash, key and message.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery order evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)

attribute [local irreducible] decodeHMsg decodeHMsgTarget authTopJoin decodeSig encodeSig wireHMsg wireHN merkleNodeOf

/-- A signature made of signed layers. -/
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : RVal) (sig : Sig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = encodeSig (mkSig r gd.pos f o)

section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3

theorem attempt_signed (r : RVal) (gd : GoodDigest) (sig : Sig) (e : evalWithAnswerFn h (signAttemptM seed ⟨nodesL h seed 3 0, q3⟩ r gd) = .inr sig) :
    Signed h seed q3 gd r sig := by
  rw [signAttemptM, evalWithAnswerFn_bind] at e
  obtain ⟨c0, k0, s0⟩ := eval_sib h seed gd.pos q3 (l := 0) (by decide)
  obtain ⟨c1, k1, s1⟩ := eval_sib h seed gd.pos q3 (l := 1) (by decide)
  obtain ⟨c2, k2, s2⟩ := eval_sib h seed gd.pos q3 (l := 2) (by decide)
  obtain ⟨c3, -, s3⟩ := eval_sib h seed gd.pos q3 (l := 3) (by decide)
  rw [s0, evalWithAnswerFn_bind] at e
  rcases hf : evalWithAnswerFn h (ftsSignM seed gd ⟨_, c0, leafN h seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1)⟩) with _ | ⟨f, d0⟩
  · rw [hf] at e; cases e
  rw [hf] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s1, evalWithAnswerFn_bind] at e
  obtain ⟨q, hq, ga, gd0⟩ := ftsSignM_made h seed gd _ f d0 hf
  have w0 := fts_word h seed gd.pos q rfl ga gd0
  rw [← hq.top] at w0
  rcases e1 : evalWithAnswerFn h (signTreeM seed gd.pos 0 0 ⟨_, c0, leafN h seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1)⟩
    ⟨_, c1, leafN h seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1 ^^^ 1)⟩ d0) with _ | ⟨o0, d1⟩
  · rw [e1] at e; cases e
  rw [e1] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s2, evalWithAnswerFn_bind] at e
  obtain ⟨⟨v0, m0⟩, w1⟩ := signTreeM_made h seed gd.pos (by decide) w0 rfl (k0 (by decide)) rfl rfl e1
  rcases e2 : evalWithAnswerFn h (signTreeM seed gd.pos 1 0 ⟨_, c1, leafN h seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1 ^^^ 1)⟩
    ⟨_, c2, leafN h seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2 ^^^ 1)⟩ d1) with _ | ⟨o1, d2⟩
  · rw [e2] at e; cases e
  rw [e2] at e; dsimp only at e; rw [evalWithAnswerFn_bind, s3, evalWithAnswerFn_bind] at e
  obtain ⟨⟨v1, m1⟩, w2⟩ := signTreeM_made h seed gd.pos (by decide) w1 rfl (k1 (by decide)) rfl rfl e2
  rcases e3 : evalWithAnswerFn h (signTreeM seed gd.pos 2 0 ⟨_, c2, leafN h seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2 ^^^ 1)⟩
    ⟨_, c3, leafN h seed 3 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3 ^^^ 1)⟩ d2) with _ | ⟨o2, d3⟩
  · rw [e3] at e; cases e
  rw [e3] at e; dsimp only at e; rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Sum.inr.injEq] at e
  obtain ⟨⟨v2, m2⟩, w3⟩ := signTreeM_made h seed gd.pos (by decide) w2 rfl (k2 (by decide)) rfl rfl e3
  have m3 := signTopM_made h seed gd.pos q3 h3 w3
  generalize evalWithAnswerFn h (signTopM seed ⟨nodesL h seed 3 0, q3⟩ gd.pos d3) = o3 at e m3
  refine ⟨f, q, fun l => [o0, o1, o2, o3].getD l o3, fun l => [f.top, o0.top, o1.top, o2.top].getD l 0, fun l => [d0, d1, d2, d3].getD l [],
    fun l => [v0, v1, v2, q3].getD l q3, hq, fun l hl => ?_, rfl, rfl, rfl, rfl, rfl, e.symm⟩
  interval_cases l
  · exact m0
  · exact m1
  · exact m2
  · exact m3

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

theorem loop_signed (msg : Message) (r0 : RVal) (sig : Sig) : ∀ fuel trial rej bad3 bad2,
    evalWithAnswerFn h (signLoopM seed msg ⟨nodesL h seed 3 0, q3⟩ r0 fuel trial rej bad3 bad2) = some sig →
    ∃ r gd, decodeHMsg (h (wireHMsg r msg)) = some (gd, (authTopStrip (topSib ⟨nodesL h seed 3 0, q3⟩ gd.pos.lf3.val)).2) ∧ Signed h seed q3 gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej bad3 bad2 e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej bad3 bad2 e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib ⟨nodesL h seed 3 0, q3⟩ lf3)).2) (h (wireHMsg (rAt r0 trial) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ _ e
    · rw [hd] at e
      dsimp only at e
      by_cases hb : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb] at e; exact ih _ _ _ _ e
      · rw [if_neg hb, evalWithAnswerFn_bind] at e
        rcases hs : evalWithAnswerFn h (signAttemptM seed ⟨nodesL h seed 3 0, q3⟩ (rAt r0 trial) gd) with l | s
        · rw [hs] at e
          dsimp only at e
          by_cases h4 : 3 < l
          · rw [if_pos h4, evalWithAnswerFn_pure] at e; cases e
          rw [if_neg h4] at e
          by_cases hr : rej + 1 > REJ_CAP
          · rw [if_pos hr, evalWithAnswerFn_pure] at e; cases e
          · rw [if_neg hr] at e; exact ih _ _ _ _ e
        · rw [hs] at e
          dsimp only at e
          rw [evalWithAnswerFn_pure, Option.some.injEq] at e
          subst e
          exact ⟨_, gd, digestTarget hd, attempt_signed h3 _ gd s hs⟩

end

/-! ### The verifier -/

theorem verifyTopM_true {h : Hash} {pk : PublicKey} {lf3 rem carry b v : Nat} {nd : Node}
    (hb : b < K_TOP) (hv : authTopJoin rem carry b = some v)
    (hp : pkRootOf (h (wireHN 3 0 0 8 0 (order (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd (topJoin v nd)).1
      (order (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd (topJoin v nd)).2)) = pk) :
    evalWithAnswerFn h (verifyTopM pk lf3 nd rem carry) = true := by
  unfold verifyTopM
  have hhit : ∀ (b0 : Nat) (bs : List Nat), authTopJoin rem carry b0 = some v →
      evalWithAnswerFn h (tryTopM pk (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd rem carry (b0 :: bs)) = true := fun b0 bs h0 => by
    rw [tryTopM, h0]
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hp, beq_self_eq_true, if_pos rfl, evalWithAnswerFn_pure]
  have hstep : ∀ (b0 : Nat) (bs : List Nat), b0 ≤ b →
      evalWithAnswerFn h (tryTopM pk (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd rem carry bs) = true →
      evalWithAnswerFn h (tryTopM pk (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd rem carry (b0 :: bs)) = true := fun b0 bs hle ih => by
    obtain ⟨v0, hv0⟩ := authTopJoin_mono hle hv
    rw [tryTopM, hv0]
    dsimp only
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    split_ifs
    · rw [evalWithAnswerFn_pure]
    · exact ih
  have hb' : b < 3 := hb
  interval_cases b
  · exact hhit 0 [1, 2] hv
  · exact hstep 0 [1, 2] (by decide) (hhit 1 [2] hv)
  · exact hstep 0 [1, 2] (by decide) (hstep 1 [2] (by decide) (hhit 2 [] hv))

theorem verify_run {h : Hash} {pk : PublicKey} {msg : Message} {sig : Sig} {sg : ParsedSig} {r : RVal} {gd : GoodDigest} {c t0 : Nat}
    {m0 m1 m2 m3 : Node × Node} {nd3 n3 : Node} (h1 : decodeSig sig = some sg) (h2 : sg.r = r) (h3 : decodeHMsg (h (wireHMsg r msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c 0 = some t0) (hp : padOK gd.pos sg = true) (h5 : evalWithAnswerFn h (ftsVerifyM gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg 0 m0) = some m1) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg 1 m1) = some m2)
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg 2 m2) = some m3) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg 3 m3) = some (nd3, n3))
    (htop : evalWithAnswerFn h (verifyTopM pk gd.pos.lf3.val nd3 sg.authTopRem c) = true) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = true := by
  subst h2
  unfold verifyIdeal
  rw [h1]; dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3]; dsimp only
  rw [h4]; dsimp only
  rw [hp, Bool.not_true, if_neg Bool.false_ne_true, evalWithAnswerFn_bind, h5, evalWithAnswerFn_bind, l0]; dsimp only
  rw [evalWithAnswerFn_bind, l1]; dsimp only
  rw [evalWithAnswerFn_bind, l2]; dsimp only
  rw [evalWithAnswerFn_bind, l3]; dsimp only
  exact htop

theorem out_top (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).authTopRem = (authTopStrip ((o 3).path.getLastD 0)).1 := by rw [mkSig]

theorem verify_signed (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (msg : Message) (r : RVal)
    (gd : GoodDigest) (sig : Sig) (hd : decodeHMsg (h (wireHMsg r msg)) = some (gd, (authTopStrip (topSib ⟨nodesL h seed 3 0, q3⟩ gd.pos.lf3.val)).2))
    (hs : Signed h seed q3 gd r sig) : evalWithAnswerFn h (verifyIdeal (pkRootOf (h (wireHN 3 0 0 8 0 (nodesOf q3).1 (nodesOf q3).2))) msg sig) = true := by
  obtain ⟨f, q, o, m, ds, w, hf, hm, hw, e0, e1, e2, e3, rfl⟩ := hs
  have hl := fun l hl => layer_fwd h hl (hm l hl) (out_sent r hf hm hl)
  obtain ⟨m1, l0, hm1⟩ := hl 0 (by decide)
  obtain ⟨m2, l1, hm2⟩ := hl 1 (by decide)
  obtain ⟨m3, l2, hm3⟩ := hl 2 (by decide)
  obtain ⟨⟨nd3, n3⟩, l3, hm3'⟩ := hl 3 (by decide)
  rw [if_neg (by decide), ← (hm 0 (by decide)).top (by decide), ← e1] at hm1
  rw [if_neg (by decide), ← (hm 1 (by decide)).top (by decide), ← e2] at hm2
  rw [if_neg (by decide), ← (hm 2 (by decide)).top (by decide), ← e3] at hm3
  rw [e0] at l0; rw [← hm1] at l1; rw [← hm2] at l2; rw [← hm3] at l3
  rw [if_pos rfl, hw] at hm3'
  have ht : topSib ⟨nodesL h seed 3 0, q3⟩ gd.pos.lf3.val = (o 3).path.getLastD 0 := by
    have e := authPath_eq h seed gd.pos (l := 3) (by decide) 0 q3
    have e' := (hm 3 (by decide)).path
    rw [hw, Bind2.tree_three] at e'
    rw [e']; unfold topSib
    exact congrArg (fun x => x.1.getLastD 0) e
  rw [ht] at hd
  obtain ⟨t0, ht0⟩ := authTop_join_zero (top_in hf hm)
  have htop : evalWithAnswerFn h (verifyTopM (pkRootOf (h (wireHN 3 0 0 8 0 (nodesOf q3).1 (nodesOf q3).2))) gd.pos.lf3.val nd3
      (mkSig r gd.pos f o).authTopRem (authTopStrip ((o 3).path.getLastD 0)).2) = true := by
    refine verifyTopM_true (b := ((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1 / HMSG_T % K_TOP)
      (Nat.mod_lt _ (by decide)) (by rw [out_top]; exact authTop_join (top_in hf hm)) ?_
    rw [Bind2.lvls_len]
    have hord : order (leafIdx 3 gd.pos.lf3.val / 2 ^ (Bind.lvls 3 gd.pos.lf3.val + 1)) nd3
        (topJoin (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1) nd3) = nodesOf q3 := hm3'
    rw [hord]
  exact verify_run (hde _ (out_encodable r hf hm)) rfl hd (by rw [out_top]; exact ht0) (pad_fwd (out_stream r gd.pos f o)) (out_fts r hf hm) l0 l1 l2 l3 htop

section
attribute [local irreducible] htShape searchM signLoopM htTreeM nodesL pkRootOf

theorem keygen_eq {h : Hash} {sk : SecretKey} {t : TreeOut} {q3 : VT × VT} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0 none []) = t) (hq : t.top = some q3) :
    evalWithAnswerFn h (keygenIdeal sk) = pkRootOf (h (wireHN 3 0 0 8 0 (nodesOf q3).1 (nodesOf q3).2)) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ht, hq, Option.map_some, Option.getD_some]

theorem sign_inv {h : Hash} {sk : SecretKey} {t : TreeOut} {msg : Message} {sig : Sig} {fuel : Nat} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0 none []) = t)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    ∃ q3 r0, t.top = some q3 ∧ evalWithAnswerFn h (signLoopM (skSeedOf sk) msg ⟨t.nds, q3⟩ r0 fuel 0 0 [] []) = some sig := by
  unfold signWithFuel at hs
  rw [evalWithAnswerFn_bind, ht] at hs
  obtain ⟨nds, mids, _ | q3⟩ := t
  · dsimp only at hs; rw [evalWithAnswerFn_pure] at hs; cases hs
  · dsimp only at hs; rw [evalWithAnswerFn_bind] at hs; exact ⟨q3, _, rfl, hs⟩

theorem verify_fuel (hde : ∀ p : ParsedSig, Encodable p → decodeSig (encodeSig p) = some p) (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ht := eval_tree h (skSeedOf sk) (l := 3) (by decide) 0 none (ds := []) (fun c => by rw [List.getD_nil]; exact Nat.zero_le _) (fun _ hp => by cases hp)
  obtain ⟨q3, r0, hq, hs⟩ := sign_inv ht hs
  rw [keygen_eq ht hq]
  obtain ⟨r, gd, hd, hsig⟩ := loop_signed (Signer.search2M_good h _ _ _ _ hq) msg r0 sig _ _ _ _ _ hs
  exact verify_signed hde msg r gd sig hd hsig

end

/-- **Whenever the signer returns a signature, the verifier accepts it**, for every hash, key and message. -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) : evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  unfold signIdeal at hs
  exact verify_fuel (fun _ => Bind2.decode_encode) _ h sk msg sig hs

end ShrincsGolfCandidate.S2769.Corr
