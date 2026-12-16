-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedSign

/-!
# The signer's run as a function of digests and words (`RedSignRun.lean`)

`signRun D W` is the signer's loop with everything secret taken out: from the digest of each trial and the word of each leaf it gives the
trial, digest and words that are signed, caps and remembered leaves included. `eval_signIdeal_run` is exact: the signature is `sigVals` of that.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Counter and word of each leaf, if it finds one. -/
abbrev CWords : Type := WotsLeaf → Option (Nat × List Nat)

/-- Trial, digest, counters and words that the signer uses. -/
def signRun (D : Nat → Option GoodDigest) (W : CWords) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat))
  | 0, _, _, _, _ => none
  | fuel + 1, trial, rej, bad3, bad2 =>
    match D trial with
    | none => signRun D W fuel (trial + 1) rej bad3 bad2
    | some gd =>
      if bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val) then signRun D W fuel (trial + 1) rej bad3 bad2
      else match attemptV W gd.pos with
        | .inr x => some (trial, gd, x)
        | .inl l => if rej + 1 > REJ_CAP then none
          else signRun D W fuel (trial + 1) (rej + 1) (if l = 3 then gd.pos.lf3.val :: bad3 else bad3)
            (if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: bad2 else bad2)

/-- What is signed is the digest of its trial, with the words of its four leaves. -/
theorem signRun_some {D : Nat → Option GoodDigest} {W : CWords} {y : Nat × GoodDigest × (Fin 4 → Nat × List Nat)} : ∀ {fuel trial rej bad3 bad2},
    signRun D W fuel trial rej bad3 bad2 = some y → trial ≤ y.1 ∧ y.1 < trial + fuel ∧ D y.1 = some y.2.1 ∧ ∀ l, W (wotsLeafAt l y.2.1.pos) = some (y.2.2 l)
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, trial, rej, bad3, bad2, h => by
    have next : ∀ {rej' b3 b2}, signRun D W fuel (trial + 1) rej' b3 b2 = some y →
        trial ≤ y.1 ∧ y.1 < trial + (fuel + 1) ∧ D y.1 = some y.2.1 ∧ ∀ l, W (wotsLeafAt l y.2.1.pos) = some (y.2.2 l) := fun h => by
      obtain ⟨a, b, c⟩ := signRun_some h; exact ⟨by omega, by omega, c⟩
    rw [signRun] at h
    rcases hd : D trial with _ | gd
    · rw [hd] at h; exact next h
    rw [hd] at h
    dsimp only at h
    by_cases hc : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hc] at h; exact next h
    rw [if_neg hc] at h
    rcases attemptV_spec W gd.pos with ⟨x, e, hx⟩ | ⟨l, e, -⟩
    · rw [e] at h
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, by dsimp only; omega, hd, hx⟩
    · rw [e] at h
      dsimp only at h
      by_cases hcap : rej + 1 > REJ_CAP
      · rw [if_pos hcap] at h; cases h
      · rw [if_neg hcap] at h; exact next h

/-- **The run uses only the digests of the trials and the words of the leaves.** -/
theorem signRun_congr {D D' : Nat → Option GoodDigest} {W W' : CWords} (hD : ∀ i, D i = D' i) (hW : ∀ w, W w = W' w) : signRun D W = signRun D' W' := by
  rw [funext hD, funext hW]

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_signLoop_run (sk : BitVec 128) (msg : Message) (r0 : RVal) (hst : Starts h sk v) : ∀ fuel trial rej bad3 bad2,
    evalWithAnswerFn h (signLoopM sk msg (topRows v) r0 fuel trial rej bad3 bad2) =
      (signRun (trialDigest h v r0 msg) (leafWord h v) fuel trial rej bad3 bad2).map fun y => encodeSig (sigVals v (rAt r0 y.1) y.2.1 y.2.2)
  | 0, _, _, _, _ => rfl
  | fuel + 1, trial, rej, bad3, bad2 => by
    have ih := eval_signLoop_run sk msg r0 hst fuel (trial + 1)
    have hdec : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib (topRows v) lf3)).2) (h (wireHMsg (rAt r0 trial) msg)) = trialDigest h v r0 msg trial :=
      decodeHMsgTarget_congr (fun lf hf => l3CarryOf_eq hf) _
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hdec, signRun]
    rcases trialDigest h v r0 msg trial with _ | gd
    · exact ih _ _ _
    dsimp only
    by_cases hc : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hc, if_pos hc]; exact ih _ _ _
    rw [if_neg hc, if_neg hc, evalWithAnswerFn_bind, eval_signAttempt_eq ha sk (rAt r0 trial) gd hst]
    rcases attemptV (leafWord h v) gd.pos with l | x
    · dsimp only [Sum.map_inl, id]
      by_cases hcap : rej + 1 > REJ_CAP
      · rw [if_pos hcap, if_pos hcap]; rfl
      · rw [if_neg hcap, if_neg hcap]; exact ih _ _ _
    · rfl

/-- **The signer, exactly**: the run says what is signed, and the signature holds the circuit's values for it. -/
theorem eval_signIdeal_run (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    evalWithAnswerFn h (signIdeal sk msg) = (signRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) M_FTS 0 0 [] []).map
      fun y => encodeSig (sigVals v (rAt (saltOf h sk msg) y.1) y.2.1 y.2.2) := by
  unfold signIdeal
  rw [eval_signWithFuel ha M_FTS sk msg hst]; exact eval_signLoop_run ha _ _ _ hst _ _ _ _ _
end

end ShrincsGolfCandidate.S2795.Red
