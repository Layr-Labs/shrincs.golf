import ShrincsGolfCandidate.Bgs4.CarryLocalize
import ShrincsGolfCandidate.Bgs4.CarryHonest
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.NoForgery

namespace ShrincsGolfCandidate.Bgs4.CarryNoForgery

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Wire Codebook Scheme Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (Disclosed2899)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem verify_prefix {h : Hash} {msg : Message} {pk : PublicKey} {sig : Bytes S_BYTES}
    (hv : evalWithAnswerFn h (CarryScheme.verifyIdeal (msg, pk, sig)) = some ()) :
    CarryWire.carry sig = 0 ∧ ∃ p, decodeSig sig = some p ∧
      wireHMsg p.r msg ∈ queriedOn h (CarryScheme.verifyIdeal (msg, pk, sig)) := by
  unfold CarryScheme.verifyIdeal at hv ⊢
  dsimp only at hv ⊢
  by_cases hc : CarryWire.carry sig = 0
  · rw [if_neg (not_not_intro hc)] at hv ⊢
    cases hs : decodeSig sig with
    | none => simp only [hs, evalWithAnswerFn_pure] at hv; cases hv
    | some p =>
      refine ⟨hc, p, rfl, ?_⟩
      exact List.mem_cons_self
  · simp only [hc, ne_eq, not_false_eq_true, if_true, evalWithAnswerFn_pure] at hv
    cases hv

/-- The honest signer's first accepted trial is unique: if trials below `i` (resp. `j`) are all rejected and
    trial `i` (resp. `j`) decodes with every `H_wots` search succeeding, then `i = j`. -/
theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i j : Nat}
    {gi gj : GoodDigest}
    (hri : ∀ k < i, CarryHonest.TrialRejected h v r0 msg k)
    (hdi : HMsgCarry.strict (CarryCircuit.topPair v) (h (wireHMsg (rAt r0 i) msg)) = some gi)
    (hai : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l ⟨gi.pos.toNat, gi.pos.isLt⟩)).isSome)
    (hrj : ∀ k < j, CarryHonest.TrialRejected h v r0 msg k)
    (hdj : HMsgCarry.strict (CarryCircuit.topPair v) (h (wireHMsg (rAt r0 j) msg)) = some gj)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l ⟨gj.pos.toNat, gj.pos.isLt⟩)).isSome) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨l, hl⟩ := hrj i hlt gi hdi
    have := hai l; rw [hl] at this; cases this
  · exact heq
  · obtain ⟨l, hl⟩ := hri j hgt gj hdj
    have := haj l; rw [hl] at this; cases this

/-- **No forgery on good runs (2,899 B).** -/
theorem no_forgery_when_good {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {log : SigningLog bgs4Sizes} {msg : Message} {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h_real (skSeedOf sk) v)
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v w = some (ctr0, cw0))
    (hver : evalWithAnswerFn h_real (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q ∈ queriedOn h_real (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)), Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) →
      matchesSite v s (h_real q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed2899 sd sw u)
    (hWots : ∀ q w c lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, c, lt, rt) →
      sw w = some (ctr0, cw0) → decodeHWotsTarget w.l.val (auth0CarryOf v w) (h_real q) = some cw0 →
      c = ctr0 % 2 ^ 24 ∧ (lt, rt) = honestMsgPair v w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      HMsgCarry.strict (CarryCircuit.topPair v) (h_real q) = some gd → bgsDigestCoveredGT sd gd →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (CarryScheme.signIdealPlain (sk, m)) = some sig' ∧
        ∃ (i : Nat) (gd' : GoodDigest),
          (∀ k < i, CarryHonest.TrialRejected h_real v (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k) ∧
          HMsgCarry.strict (CarryCircuit.topPair v) (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS,
            (honestWotsSearch h_real v (wotsLeafOfPos l ⟨gd'.pos.toNat, gd'.pos.isLt⟩)).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := by
  classical
  let h_ver : Hash := fun q =>
    if Q_ver q then h_real q
    else match frame q with
      | some (s, _) => v.raw s ^^^ 1#256
      | none => 0#256
  have hcongr : evalWithAnswerFn h_real (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) =
      evalWithAnswerFn h_ver (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq
    simp [h_ver, hQver q hq]
  have hver' : evalWithAnswerFn h_ver (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some () :=
    hcongr.symm.trans hver
  have hrun : GoodVerificationRun2899 h_ver v (Disclosed2899 sd sw) sw sd := {
    circuitBind := by
      intro q s xs hfr hmatch
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hmatch
        exact hCirc q s xs hq hfr hmatch
      · simp only [h_ver, hq, ↓reduceIte, hfr] at hmatch
        exact absurd hmatch (not_matchesSite_xor v s)
    wotsBind := by
      intro w ctr lt rt ctr0 cw0 hsw hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hdec
        have hRes := hWots q w (ctr % 2 ^ 24) lt rt ctr0 cw0 hq (wotsFrame_wireHWots w ctr lt rt) hsw hdec
        have hsr := hswReal w ctr0 cw0 hsw
        unfold honestWotsSearch at hsr
        obtain ⟨_, hctr0Lt, _⟩ := evalWithAnswerFn_searchLoop_some h_real _ _ (htMaxCtr w.l.val) 0 ctr0 cw0 hsr
        have hc24 : ctr0 < 2 ^ 24 := by
          rw [Nat.zero_add] at hctr0Lt
          exact lt_of_lt_of_le hctr0Lt (le_trans (htMaxCtr_le _) (by decide))
        exact ⟨hRes.1.trans (Nat.mod_eq_of_lt hc24), hRes.2⟩
      · exfalso
        have hfrNone : frame q = none := by
          cases hf : frame q with
          | none => rfl
          | some res =>
            have h0 := queryTag_eq_zero_of_frame hf
            have h4 := queryTag_wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
            rw [h0] at h4; simp [TAG_CIRCUIT, TAG_H_WOTS] at h4
        simp only [h_ver, hq, ↓reduceIte, hfrNone, decodeHWots_zero] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
    htDisclosed := disclosed_htDisclosed sd sw
    bgsLeafDisclosed := disclosed_bgsLeafDisclosed sd sw
    bgsEdgeDisclosed := disclosed_bgsEdgeDisclosed sd sw
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, _, hsigEq⟩ :=
    CarryLocalize.localize_forgery hrun hver'
  obtain ⟨hcarry, skel, hskel, hqSkel⟩ := verify_prefix hver
  obtain ⟨p', hp', hr⟩ := CarryCodec.decode_restore_exists hskel
    (HMsgCarry.answerByte (h_ver (wireHMsg p.r msg)))
  have hpEq : p' = p := Option.some.inj (hp'.symm.trans hdecSig)
  have hqMsgMem : wireHMsg p.r msg ∈
      queriedOn h_real (CarryScheme.verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    rw [← hpEq, hr]
    exact hqSkel
  have hqMsg : Q_ver (wireHMsg p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : HMsgCarry.strict (CarryCircuit.topPair v) (h_real (wireHMsg p.r msg)) = some gd := by
    simpa only [h_ver, hqMsg, ↓reduceIte] using hdecMsg
  obtain ⟨sig', hLog', hSign', i, gd', hrej, hdec', hacc, hrEq⟩ :=
    hMsg _ p.r msg gd hqMsg (hMsgFrame_wireHMsg p.r msg) hdecMsgReal hcov
  obtain ⟨i', gd'', ctrs', cws', _, hrej', hdec'', hS', hsigEq'⟩ := CarryHonest.eval_sign_plain_honest hag hSign'
  have hacc' : ∀ l : Fin D_LAYERS,
      (honestWotsSearch h_real v (wotsLeafOfPos l ⟨gd''.pos.toNat, gd''.pos.isLt⟩)).isSome := by
    intro l; rw [hS' l]; rfl
  have hii : i = i' := trial_index_unique hrej hdec' hacc hrej' hdec'' hacc'
  subst hii
  have hgd' : gd' = gd'' := by rw [hdec'] at hdec''; exact Option.some.inj hdec''
  subst hgd'
  have hgdEq : gd = gd' := by
    rw [hrEq] at hdecMsgReal
    rw [hdecMsgReal] at hdec'; exact Option.some.inj hdec'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hswReal (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      rw [h1] at h2
      injection h2 with hp
      exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hsigSame : sig = sig' := by rw [hsigEq, hsigEq', hrEq]
  rwa [hsigSame]

end ShrincsGolfCandidate.Bgs4.CarryNoForgery
