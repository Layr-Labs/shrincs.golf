import ShrincsGolfCandidate.Cubic3S.Security.Localize
import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Lib.QueriedOn
import ShrincsGolfCandidate.Lib.BudgetsInfra

/-!
# Cubic3S Track S1: Uniqueness of First Accepted Trial & `no_forgery_when_good` (`NoForgery.lean`)

Combines `Localize.localize_forgery`, `Localize.eval_signIdealPlain_honest`, `Disclosed`,
and `Wire.encodeSig_of_decodeSig` to prove the master deterministic SUF-CMA reduction:
if the verification run avoids circuit/WOTS/`H_msg` bad events, any accepting `(msg, sig)`
is already in the signing `log` (`log.Contains msg sig`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.NoForgery

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Cubic3S.Security.Localize
open ShrincsGolfCandidate.Lib.FiniteTable (queriedOn evalWithAnswerFn_congr_queriedOn hQuery)
open ShrincsGolfCandidate.Lib.BudgetsInfra

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. First Accepted Trial Uniqueness & Off-Trace Sentinel Lemmas -/

theorem trial_index_unique {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message}
    {i j : Nat} {gd1 gd2 : HMsgOut}
    (hrej1 : ∀ k < i, TrialRejected h v r0 msg k)
    (hdec1 : decodeHMsg (h (wireHMsg (rAt r0 i) msg)) = some gd1)
    (hacc1 : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l gd1.pos)).isSome)
    (hrej2 : ∀ k < j, TrialRejected h v r0 msg k)
    (hdec2 : decodeHMsg (h (wireHMsg (rAt r0 j) msg)) = some gd2)
    (hacc2 : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l gd2.pos)).isSome) :
    i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hr := hrej2 i hlt
    simp only [TrialRejected, hdec1] at hr
    obtain ⟨l, hl⟩ := hr
    have hs := hacc1 l
    rw [hl] at hs
    simp at hs
  · exact heq
  · have hr := hrej1 j hgt
    simp only [TrialRejected, hdec2] at hr
    obtain ⟨l, hl⟩ := hr
    have hs := hacc2 l
    rw [hl] at hs
    simp at hs

private theorem toNat_mod_two_xor_one (x : BitVec 256) :
    (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
  have hb : (x ^^^ 1#256).getLsbD 0 = !x.getLsbD 0 := by
    rw [BitVec.getLsbD_xor]; simp
  have hx : ∀ y : BitVec 256, y.getLsbD 0 = decide (y.toNat % 2 = 1) := by
    intro y; simp [BitVec.getLsbD, Nat.testBit_zero]
  rw [hx, hx] at hb
  intro heq
  rw [heq] at hb
  cases decide (x.toNat % 2 = 1) <;> simp at hb

private theorem pkRootOf_ne_xor_one (x : BitVec 256) :
    pkRootOf (x ^^^ 1#256) ≠ pkRootOf x := by
  intro heq
  have h0 := congrArg (fun b : PublicKey => b.toNat % 2) heq
  simp only [pkRootOf, BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at h0
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 128),
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 128)] at h0
  exact toNat_mod_two_xor_one x h0

private theorem frac_ne_xor_one (A k : Nat) (hk : 1 ≤ k) (f : BitVec 256 → Node)
    (hf : ∀ a, (f a).toNat = (a.extractLsb' 0 k).toNat + ((a.extractLsb' 128 64).toNat % A) * 2 ^ k)
    (x : BitVec 256) : f (x ^^^ 1#256) ≠ f x := by
  intro heq
  have h0 := congrArg (fun nd : Node => nd.toNat % 2) heq
  rw [hf, hf] at h0
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  obtain ⟨q, hq⟩ := h2dvd
  have hm : ∀ a : BitVec 256, ((a.extractLsb' 0 k).toNat + ((a.extractLsb' 128 64).toNat % A) * 2 ^ k) % 2 = a.toNat % 2 := by
    intro a
    rw [hq, show ((a.extractLsb' 128 64).toNat % A) * (2 * q) = 2 * (((a.extractLsb' 128 64).toNat % A) * q) by ring,
      Nat.add_mul_mod_self_left, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.mod_mod_of_dvd _ (by rw [hq]; exact dvd_mul_right 2 q)]
  rw [hm, hm] at h0
  exact toNat_mod_two_xor_one x h0

theorem not_matchesSite_xor (v : CircuitVals) (s : Site) :
    ¬ matchesSite v s (v.av s ^^^ 1#256) := by
  unfold matchesSite
  by_cases htop : s = topRootSite
  · subst htop; rw [if_pos rfl]; exact pkRootOf_ne_xor_one (v.av topRootSite)
  · rw [if_neg htop]
    have hch : ∀ a, chainNodeOf (a ^^^ 1#256) ≠ chainNodeOf a :=
      frac_ne_xor_one 134 121 (by decide) chainNodeOf chainNodeOf_toNat
    have hmk : ∀ a, merkleNodeOf (a ^^^ 1#256) ≠ merkleNodeOf a :=
      frac_ne_xor_one 134 120 (by decide) merkleNodeOf merkleNodeOf_toNat
    have hs1 : ∀ a, step1NodeOf (a ^^^ 1#256) ≠ step1NodeOf a :=
      frac_ne_xor_one 141 121 (by decide) step1NodeOf step1NodeOf_toNat
    cases s with
    | ftsTermLeafGuard _ _ _ st =>
      simp only [labelNode, siteRed]; split_ifs <;> [exact hs1 _; exact hch _]
    | ftsTermLeaf => exact hch _
    | ftsTermEdgeGuard => exact hch _
    | ftsTermNode => exact hch _
    | ftsMidEdgeGuard => exact hch _
    | ftsMidNode _ r _ j _ =>
      simp only [labelNode, siteRed]; split_ifs <;> [exact hmk _; exact hch _]
    | ftsUpper => exact hmk _
    | htF _ _ _ _ st =>
      simp only [labelNode, siteRed]; split_ifs <;> [exact hs1 _; exact hch _]
    | htLeaf => exact hmk _
    | htH => exact hmk _

theorem decodeHWots_zero (l : Nat) (hl : l < D_LAYERS) :
    decodeHWots l 0#256 = none := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-! ### 2. Master Deterministic Reduction (`no_forgery_when_good`) -/

/-- **No forgery when good** (`Cubic3S` SUF-CMA core):
    if `verifyIdeal` accepts `(msg, pk, sig)` on `h_real`, and on the verified query set `Q_ver`
    all circuit hits bind to canonical disclosed parents, all `H_wots` hits bind to the signed
    `(ctr0, honestMsgChild)`, and every covered `H_msg` digest matches an honest signing call
    in `log`, then `log.Contains msg sig`. -/
theorem no_forgery_when_good
    {h_real : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h_real (skSeedOf sk) v)
    {log : SigningLog cubicSizes}
    {sd : List HMsgOut} {sw : SignedWots}
    (hcons : SignedConsistent sd sw)
    (hswReal : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → honestWotsSearch h_real v w = some (ctr0, cw0))
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some ())
    (Q_ver : Query → Prop)
    (hQver : ∀ q, q ∈ queriedOn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) → Q_ver q)
    (hCirc : ∀ q s xs, Q_ver q → frame q = some (s, xs) → matchesSite v s (h_real q) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)
    (hWots : ∀ q w ctr lt rt ctr0 cw0, Q_ver q → wotsFrame q = some (w, ctr, lt, rt) →
      sw w = some (ctr0, cw0) → decodeHWots w.l.val (h_real q) = some cw0 →
      ctr = ctr0 ∧ (lt, rt) = honestMsgChild v w)
    (hMsg : ∀ q r m gd, Q_ver q → hMsgFrame q = some (r, m) →
      decodeHMsg (h_real q) = some gd → ftsDigestCoveredGT sd gd →
      ∃ sig', log.Contains m sig' ∧ evalWithAnswerFn h_real (signIdealPlain (sk, m)) = some sig' ∧
        ∃ (i : Nat) (gd' : HMsgOut),
          (∀ k < i, TrialRejected h_real v (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) m k) ∧
          decodeHMsg (h_real (wireHMsg (rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) m)) = some gd' ∧
          (∀ l : Fin D_LAYERS, (honestWotsSearch h_real v (wotsLeafOfPos l gd'.pos)).isSome) ∧
          r = rAt (rOfAns (h_real (wirePrfMsg (skPrfOf sk) m))) i) :
    log.Contains msg sig := by
  classical
  let h_ver : Hash := fun q =>
    if Q_ver q then h_real q
    else match frame q with
      | some (s, _) => v.av s ^^^ 1#256
      | none => 0#256
  have hcongr : evalWithAnswerFn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) =
      evalWithAnswerFn h_ver (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    apply evalWithAnswerFn_congr_queriedOn
    intro q hq
    simp [h_ver, hQver q hq]
  have hver' : evalWithAnswerFn h_ver (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) = some () :=
    hcongr.symm.trans hver
  have hrun : GoodVerificationRun h_ver v (Disclosed sd sw) sw sd := {
    circuitBind := by
      intro q s xs hfr hmatch
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hmatch
        exact hCirc q s xs hq hfr hmatch
      · simp only [h_ver, hq, ↓reduceIte, hfr] at hmatch
        exact absurd hmatch (not_matchesSite_xor v s)
    wotsBind := by
      intro w ctr lt rt ctr0 cw0 hsw hctr hdec
      set q := wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt
      have hwf : wotsFrame q = some (w, ctr, lt, rt) := wotsFrame_wireHWots w ctr hctr lt rt
      by_cases hq : Q_ver q
      · simp only [h_ver, hq, ↓reduceIte] at hdec
        exact hWots q w ctr lt rt ctr0 cw0 hq hwf hsw hdec
      · exfalso
        have hfrNone : frame q = none := frame_eq_none_of_wotsFrame hwf
        simp only [h_ver, hq, ↓reduceIte, hfrNone, decodeHWots_zero w.l.val w.l.isLt] at hdec
        cases hdec
    signedWotsValid := hcons.validWots
    htDisclosed := disclosed_htDisclosed sd sw
    ftsTermLeafDisclosed := disclosed_ftsTermLeafDisclosed sd sw
    ftsTermEdgeDisclosed := disclosed_ftsTermEdgeDisclosed sd sw
    ftsMidEdgeDisclosed := disclosed_ftsMidEdgeDisclosed sd sw
  }
  obtain ⟨p, gd, ctrs, cws, hdecSig, hdecMsg, hcov, hswAll, hsigEq⟩ :=
    localize_forgery hrun hver'
  have hqMsgMem : wireHMsg p.r msg ∈
      queriedOn h_real (verifyIdeal (msg, pkRootOf (v.av topRootSite), sig)) := by
    unfold verifyIdeal
    simp only [hdecSig]
    simp [queriedOn, hQuery]
  have hqMsg : Q_ver (wireHMsg p.r msg) := hQver _ hqMsgMem
  have hdecMsgReal : decodeHMsg (h_real (wireHMsg p.r msg)) = some gd := by
    simpa only [h_ver, hqMsg, ↓reduceIte] using hdecMsg
  obtain ⟨sig', hLog', hSign', i, gd', hrej, hdec', hacc, hrEq⟩ :=
    hMsg _ p.r msg gd hqMsg (hMsgFrame_wireHMsg p.r msg) hdecMsgReal hcov
  obtain ⟨i', gd'', ctrs', cws', _, hrej', hdec'', hS', hsigEq'⟩ :=
    eval_signIdealPlain_honest hag hSign'
  have hacc' : ∀ l : Fin D_LAYERS,
      (honestWotsSearch h_real v (wotsLeafOfPos l gd''.pos)).isSome := by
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
      have h1 := hswReal (wotsLeafOfPos l gd.pos) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      rw [h1] at h2
      injection h2 with hp
      exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  have hsigSame : sig = sig' := by rw [hsigEq, hsigEq', hrEq]
  rwa [hsigSame]

end ShrincsGolfCandidate.Cubic3S.Security.NoForgery
