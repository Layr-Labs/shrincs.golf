import ShrincsGolfCandidate.Cubic3S.Security.Sim.Overlay
import ShrincsGolfCandidate.Cubic3S.Security.Localize

/-!
# Cubic3S Track S3: Signing from Secrets (`Sim/SignSecrets.lean`)

Port of `Bgs4/Ext2899/BlindGame2899/SignSecrets.lean` onto `Cubic3S`:
- `plantedWots ω l pos : Option (Nat × WotsDigits l.val)` (dependent on `l.val`).
- `trialFromSecrets`, `signLoopFromSecrets`, `signFromSecrets`.
- `eval_keygenIdeal_fullOverlay`, `honestWotsSearch_fullOverlay`, `trialRejected_iff`.
- `eval_signIdeal_fullOverlay_some` and `eval_signIdealPlain_fullOverlay`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Localize
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.BudgetsInfra (searchLoop evalWithAnswerFn_hQuery)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-- Planted result of the layer-`l` `H_wots` search at position `pos`. -/
noncomputable def plantedWots {mFts mWots : Nat} (ω : FullSecrets mFts mWots) (l : Fin D_LAYERS)
    (pos : Fin HT_INST) : Option (Nat × WotsDigits l.val) :=
  firstSome (decodeHWots l.val) (htSearchCap mWots l.val)
    (vecPrefix (htSearchCap mWots l.val) (htSearchCap_le mWots l.val) (ω.wotsRaw (wotsLeafOfPos l pos)))

/-- One PR trial from secrets: `H_msg` from `base` at `R_i`, then all 4 planted WOTS searches. -/
noncomputable def trialFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) : Option (Bytes S_BYTES) := by
  classical
  exact match decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => none
  | some gd =>
      if h : ∀ l : Fin D_LAYERS, (plantedWots ω l gd.pos).isSome then
        some (canonicalSig ω.v (rAt (rOfAns (ω.prfMsg msg)) i) gd
          (fun l => ((plantedWots ω l gd.pos).get (h l)).1)
          (fun l => ((plantedWots ω l gd.pos).get (h l)).2))
      else none

/-- The PR retry loop from secrets: first accepted trial in `[i, i + fuel)`. -/
noncomputable def signLoopFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Nat → Nat → Option (Bytes S_BYTES)
  | 0, _ => none
  | fuel + 1, i =>
      match trialFromSecrets base ω msg i with
      | some sig => some sig
      | none => signLoopFromSecrets base ω msg fuel (i + 1)

/-- Deterministic signing from secrets (`M_FTS` trials from `R_0`). -/
noncomputable def signFromSecrets {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) : Option (Bytes S_BYTES) :=
  signLoopFromSecrets base ω msg M_FTS 0

theorem eval_keygenIdeal_fullOverlay {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) :
    evalWithAnswerFn (fullOverlay base ω) (keygenIdeal ω.sk) = some (pkRootOf (ω.v.av topRootSite)) :=
  eval_keygenIdeal_honest (fullOverlay_agrees base ω)

/-! ### 1. Trial-Level Lemmas -/

theorem trialFromSecrets_some {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots} {msg : Message}
    {i : Nat} {sig : Bytes S_BYTES} (h : trialFromSecrets base ω msg i = some sig) :
    ∃ (gd : HMsgOut) (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val),
      decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd ∧
      (∀ l : Fin D_LAYERS, plantedWots ω l gd.pos = some (ctrs l, cws l)) ∧
      sig = canonicalSig ω.v (rAt (rOfAns (ω.prfMsg msg)) i) gd ctrs cws := by
  classical
  unfold trialFromSecrets at h
  cases hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) with
  | none => rw [hd] at h; cases h
  | some gd =>
    rw [hd] at h
    dsimp only at h
    split_ifs at h with hall
    injection h with hsig
    refine ⟨gd, fun l => ((plantedWots ω l gd.pos).get (hall l)).1,
      fun l => ((plantedWots ω l gd.pos).get (hall l)).2, rfl, fun l => ?_, hsig.symm⟩
    exact (Option.some_get (hall l)).symm

theorem trialFromSecrets_of_accept {mFts mWots : Nat} {base : Hash} {ω : FullSecrets mFts mWots}
    {msg : Message} {i : Nat} {gd : HMsgOut}
    {ctrs : Fin D_LAYERS → Nat} {cws : (l : Fin D_LAYERS) → WotsDigits l.val}
    (hd : decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd)
    (hS : ∀ l : Fin D_LAYERS, plantedWots ω l gd.pos = some (ctrs l, cws l)) :
    trialFromSecrets base ω msg i =
      some (canonicalSig ω.v (rAt (rOfAns (ω.prfMsg msg)) i) gd ctrs cws) := by
  classical
  unfold trialFromSecrets
  rw [hd]
  dsimp only
  have hall : ∀ l : Fin D_LAYERS, (plantedWots ω l gd.pos).isSome := fun l => by rw [hS l]; rfl
  rw [dif_pos hall]
  have h1 : (fun l : Fin D_LAYERS => ((plantedWots ω l gd.pos).get (hall l)).1) = ctrs := by
    funext l; simp [hS l]
  have h2 : (fun l : Fin D_LAYERS => ((plantedWots ω l gd.pos).get (hall l)).2) = cws := by
    funext l; simp [hS l]
  exact congrArg some (congrArg₂ (canonicalSig ω.v (rAt (rOfAns (ω.prfMsg msg)) i) gd) h1 h2)

theorem trialFromSecrets_eq_none_iff {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) (i : Nat) :
    trialFromSecrets base ω msg i = none ↔
      ∀ gd, decodeHMsg (base (wireHMsg (rAt (rOfAns (ω.prfMsg msg)) i) msg)) = some gd →
        ∃ l : Fin D_LAYERS, plantedWots ω l gd.pos = none := by
  constructor
  · intro hnone gd hd
    by_contra hall
    push Not at hall
    have hS : ∀ l : Fin D_LAYERS, ∃ p, plantedWots ω l gd.pos = some p :=
      fun l => Option.ne_none_iff_exists'.mp (hall l)
    choose p hp using hS
    have := trialFromSecrets_of_accept (ctrs := fun l => (p l).1) (cws := fun l => (p l).2) hd
      (fun l => by rw [hp l])
    rw [hnone] at this; cases this
  · intro hrej
    cases hs : trialFromSecrets base ω msg i with
    | none => rfl
    | some sig =>
      exfalso
      obtain ⟨gd, ctrs, cws, hd, hS, _⟩ := trialFromSecrets_some hs
      obtain ⟨l, hl⟩ := hrej gd hd
      rw [hS l] at hl; cases hl

/-! ### 2. Loop-Level Lemmas -/

theorem signLoopFromSecrets_of_first {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) {j : Nat} {sig : Bytes S_BYTES} (hj : trialFromSecrets base ω msg j = some sig) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel →
      (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) →
      signLoopFromSecrets base ω msg fuel i0 = some sig := by
  intro fuel
  induction fuel with
  | zero => intro i0 h1 h2 _; omega
  | succ fuel ih =>
    intro i0 h1 h2 hrej
    unfold signLoopFromSecrets
    by_cases hij : i0 = j
    · subst hij; rw [hj]
    · rw [hrej i0 le_rfl (by omega)]
      exact ih (i0 + 1) (by omega) (by omega) (fun k hk1 hk2 => hrej k (by omega) hk2)

theorem signLoopFromSecrets_some {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots)
    (msg : Message) :
    ∀ fuel i0 (sig : Bytes S_BYTES), signLoopFromSecrets base ω msg fuel i0 = some sig →
      ∃ j, i0 ≤ j ∧ j < i0 + fuel ∧ (∀ k, i0 ≤ k → k < j → trialFromSecrets base ω msg k = none) ∧
        trialFromSecrets base ω msg j = some sig := by
  intro fuel
  induction fuel with
  | zero => intro i0 sig h; simp [signLoopFromSecrets] at h
  | succ fuel ih =>
    intro i0 sig h
    unfold signLoopFromSecrets at h
    cases ht : trialFromSecrets base ω msg i0 with
    | some s =>
      rw [ht] at h
      simp only at h
      exact ⟨i0, le_rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), by rw [ht]; exact h⟩
    | none =>
      rw [ht] at h
      obtain ⟨j, hj1, hj2, hrej, hjs⟩ := ih (i0 + 1) sig h
      refine ⟨j, by omega, by omega, fun k hk1 hk2 => ?_, hjs⟩
      by_cases hk : k = i0
      · subst hk; exact ht
      · exact hrej k (by omega) hk2

/-! ### 3. `fullOverlay` Evaluation -/

/-- Under `fullOverlay`, every honest merged-input `H_wots` search equals `plantedWots`. -/
theorem honestWotsSearch_fullOverlay {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS)
    (pos : Fin HT_INST) (l : Fin D_LAYERS) :
    honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l pos) = plantedWots ω l pos := by
  unfold honestWotsSearch plantedWots
  let w := wotsLeafOfPos l pos
  let k := htSearchCap M_WOTS l.val
  have hkEq : htMaxCtr l.val = k := (htSearchCap_M_WOTS l.val l.isLt).symm
  have hev := eval_searchLoop_eq_firstSome (fullOverlay base ω)
    (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgChild ω.v w).1 (honestMsgChild ω.v w).2)
    (decodeHWots w.l.val) k 0 (vecPrefix k (htSearchCap_le M_WOTS l.val) (ω.wotsRaw w))
    (fun c hc => by
      rw [Nat.zero_add]
      exact fullOverlay_wireHWots M_WOTS_le_pow24 base ω w (wotsActive_wotsLeafOfPos l pos) c hc)
  change evalWithAnswerFn (fullOverlay base ω) (searchLoop
      (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (honestMsgChild ω.v w).1 (honestMsgChild ω.v w).2)
      (decodeHWots w.l.val) (htMaxCtr l.val) 0) = _
  have hmap0 : ∀ o : Option (Nat × WotsDigits w.l.val), (fun p : Nat × WotsDigits w.l.val => (0 + p.1, p.2)) <$> o = o := by
    intro o; cases o <;> simp
  rw [hkEq, hev, hmap0]
  rfl

/-- `TrialRejected` under `fullOverlay` is equivalent to `trialFromSecrets = none`. -/
private theorem trialRejected_iff_aux {h : Hash} {v : CircuitVals} {r0 : RVal} {msg : Message} {i : Nat}
    {P : Fin D_LAYERS → Fin HT_INST → Prop} {ans : BitVec 256}
    (hh : h (wireHMsg (rAt r0 i) msg) = ans)
    (hp : ∀ (gd : HMsgOut) (l : Fin D_LAYERS), (honestWotsSearch h v (wotsLeafOfPos l gd.pos) = none) ↔ P l gd.pos) :
    TrialRejected h v r0 msg i ↔ ∀ gd, decodeHMsg ans = some gd → ∃ l : Fin D_LAYERS, P l gd.pos := by
  unfold TrialRejected
  rw [hh]
  cases decodeHMsg ans with
  | none =>
    refine ⟨?_, fun _ => trivial⟩
    intro _ _ h; cases h
  | some gd =>
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl⟩ gd' hgd
      injection hgd with h; subst h
      exact ⟨l, (hp gd l).mp hl⟩
    · intro h
      obtain ⟨l, hl⟩ := h gd rfl
      exact ⟨l, (hp gd l).mpr hl⟩

theorem trialRejected_iff {mFts : Nat} (base : Hash) (ω : FullSecrets mFts M_WOTS) (msg : Message) (i : Nat) :
    TrialRejected (fullOverlay base ω) ω.v (rOfAns (ω.prfMsg msg)) msg i ↔
      trialFromSecrets base ω msg i = none :=
  (trialRejected_iff_aux (P := fun l pos => plantedWots ω l pos = none)
    (fullOverlay_wireHMsg base ω (rAt (rOfAns (ω.prfMsg msg)) i) msg)
    (fun gd l => ⟨fun hl => (honestWotsSearch_fullOverlay base ω gd.pos l).symm.trans hl,
                  fun hl => (honestWotsSearch_fullOverlay base ω gd.pos l).trans hl⟩)).trans
    (trialFromSecrets_eq_none_iff base ω msg i).symm

attribute [local irreducible] ftsSignM signHtLoopE

/-- If every trial in `[i0, j)` is rejected and trial `j` is accepted, `signTryLoopPlain` succeeds. -/
theorem signTryLoopPlain_isSome_of_accept {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (r0 : RVal) (msg : Message) {j : Nat} {gd : HMsgOut}
    (hdj : decodeHMsg (h (wireHMsg (rAt r0 j) msg)) = some gd)
    (haj : ∀ l : Fin D_LAYERS, (honestWotsSearch h v (wotsLeafOfPos l gd.pos)).isSome) :
    ∀ fuel i0, i0 ≤ j → j < i0 + fuel → (∀ k, i0 ≤ k → k < j → TrialRejected h v r0 msg k) →
      (evalWithAnswerFn h (signTryLoopPlain skSeed r0 msg fuel i0)).isSome := by
  intro fuel
  induction fuel with
  | zero => intro i0 h1 h2 _; omega
  | succ fuel ih =>
    intro i0 h1 h2 hrej
    unfold signTryLoopPlain
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases hij : i0 = j
    · subst hij
      rw [hdj]
      dsimp only
      simp only [evalWithAnswerFn_bind, eval_ftsSignM_honest hag gd]
      let ctrs : Fin D_LAYERS → Nat := fun l => ((honestWotsSearch h v (wotsLeafOfPos l gd.pos)).get (haj l)).1
      let cws : (l : Fin D_LAYERS) → WotsDigits l.val := fun l => ((honestWotsSearch h v (wotsLeafOfPos l gd.pos)).get (haj l)).2
      have hsw : ∀ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = some (ctrs l, cws l) :=
        fun l => (Option.some_get (haj l)).symm
      rw [(eval_signHtLoopE_honest hag gd.pos).1 ctrs cws hsw]
      simp
    · have hrejI := hrej i0 le_rfl (by omega)
      have ihI := ih (i0 + 1) (by omega) (by omega) (fun k hk1 hk2 => hrej k (by omega) hk2)
      cases hdec : decodeHMsg (h (wireHMsg (rAt r0 i0) msg)) with
      | none => exact ihI
      | some gd0 =>
        dsimp only
        simp only [evalWithAnswerFn_bind, eval_ftsSignM_honest hag gd0]
        simp only [TrialRejected, hdec] at hrejI
        obtain ⟨fl, hloop⟩ := (eval_signHtLoopE_honest hag gd0.pos).2 hrejI
        rw [hloop]
        exact ihI

theorem signIdealPlain_isSome_of_loop {h : Hash} {sk : SecretKey} {msg : Message}
    (hl : (evalWithAnswerFn h (signTryLoopPlain (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg
      M_FTS 0)).isSome) :
    (evalWithAnswerFn h (signIdealPlain (sk, msg))).isSome := by
  unfold signIdealPlain
  dsimp only
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Option.isSome_map]
  exact hl

/-- Soundness of `signIdeal` against `fullOverlay`: whenever `signIdeal` returns `some sig`,
    `signFromSecrets` returns `some sig`. -/
theorem eval_signIdeal_fullOverlay_some (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message)
    {sig : Bytes S_BYTES}
    (hsg : evalWithAnswerFn (fullOverlay base ω) (signIdeal (ω.sk, msg)) = some sig) :
    signFromSecrets base ω msg = some sig := by
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  set r0 := rOfAns (ω.prfMsg msg) with hr0
  have hr : rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg)) = r0 := by
    change rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrf ω.sk) msg)) = r0
    rw [fullOverlay_wirePrfMsg]
  obtain ⟨i, gd, ctrs, cws, hi, hrej, hd, hS, hsig⟩ := eval_signIdeal_honest hag hsg
  simp only [hr] at hrej hd hsig
  rw [fullOverlay_wireHMsg] at hd
  have hS' : ∀ l : Fin D_LAYERS, plantedWots ω l gd.pos = some (ctrs l, cws l) :=
    fun l => (honestWotsSearch_fullOverlay base ω gd.pos l).symm.trans (hS l)
  have htri : trialFromSecrets base ω msg i = some sig := by
    rw [trialFromSecrets_of_accept hd hS', hsig]
  exact signLoopFromSecrets_of_first base ω msg htri M_FTS 0 (Nat.zero_le _) (by omega)
    (fun k _ hk => (trialRejected_iff base ω msg k).1 (hrej k hk))

/-- `signIdealPlain` evaluated against `fullOverlay` equals `signFromSecrets`. -/
theorem eval_signIdealPlain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (signIdealPlain (ω.sk, msg)) = signFromSecrets base ω msg := by
  have hag : AgreesOnCircuit (fullOverlay base ω) (skSeedOf ω.sk) ω.v := fullOverlay_agrees base ω
  set r0 := rOfAns (ω.prfMsg msg) with hr0
  have hr : rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrfOf ω.sk) msg)) = r0 := by
    change rOfAns ((fullOverlay base ω) (wirePrfMsg (skPrf ω.sk) msg)) = r0
    rw [fullOverlay_wirePrfMsg]
  cases hsg : evalWithAnswerFn (fullOverlay base ω) (signIdealPlain (ω.sk, msg)) with
  | some sig =>
    obtain ⟨i, gd, ctrs, cws, hi, hrej, hd, hS, hsig⟩ := eval_signIdealPlain_honest hag hsg
    simp only [hr] at hrej hd hsig
    rw [fullOverlay_wireHMsg] at hd
    have hS' : ∀ l : Fin D_LAYERS, plantedWots ω l gd.pos = some (ctrs l, cws l) :=
      fun l => (honestWotsSearch_fullOverlay base ω gd.pos l).symm.trans (hS l)
    have htri : trialFromSecrets base ω msg i = some sig := by
      rw [trialFromSecrets_of_accept hd hS', hsig]
    symm
    exact signLoopFromSecrets_of_first base ω msg htri M_FTS 0 (Nat.zero_le _) (by omega)
      (fun k _ hk => (trialRejected_iff base ω msg k).1 (hrej k hk))
  | none =>
    symm
    cases hsl : signFromSecrets base ω msg with
    | none => rfl
    | some sig =>
      exfalso
      obtain ⟨j, _, hj, hrej, hjs⟩ := signLoopFromSecrets_some base ω msg M_FTS 0 sig hsl
      obtain ⟨gd, ctrs, cws, hd, hS, _⟩ := trialFromSecrets_some hjs
      have hd' : decodeHMsg ((fullOverlay base ω) (wireHMsg (rAt r0 j) msg)) = some gd := by
        rw [fullOverlay_wireHMsg]; exact hd
      have haj : ∀ l : Fin D_LAYERS,
          (honestWotsSearch (fullOverlay base ω) ω.v (wotsLeafOfPos l gd.pos)).isSome := by
        intro l; rw [honestWotsSearch_fullOverlay, hS l]; rfl
      have hloop := signTryLoopPlain_isSome_of_accept hag r0 msg hd' haj M_FTS 0 (Nat.zero_le _) (by omega)
        (fun k _ hk => (trialRejected_iff base ω msg k).2 (hrej k (Nat.zero_le _) hk))
      rw [← hr] at hloop
      have hsome := signIdealPlain_isSome_of_loop hloop
      rw [hsg] at hsome
      cases hsome

end ShrincsGolfCandidate.Cubic3S.Security.Sim
