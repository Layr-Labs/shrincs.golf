-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.RedBillSite

/-!
# The signer in the planted game (`RedSignPlant.lean`)

On the planted hash every leaf opens the word `tabWords t` of its counter table. These words do not depend on the circuit, so they do not depend
on any secret that is still hidden. `sign_planted_congr`: two planted games with the same salts and counter tables, whose circuits agree on
everything disclosed, sign the same digest with the same signature. `query_price_signer` is `query_price` for the signer's words.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (cE)
open scoped ENNReal

/-- Counters and words of all leaves, from the counter tables alone. -/
def tabWords (t : HTab) : CWords := fun w => searchRaw w.l.val (t.raw w)

theorem tabWords_congr {t t' : HTab} (h : ∀ w c, t (.wots w c) = t' (.wots w c)) : tabWords t = tabWords t' := by
  funext w; unfold tabWords; congr 1; funext c; exact h w _

theorem tabOk_tabWords (t : HTab) : TabOk (tabWords t).words := fun w ds e => by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨n, -, -, -, h2, h3, -⟩ := searchV_some hx
  exact ⟨decodeHWotsTarget_ok w.l.isLt h2, of_decide_eq_true h3⟩

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

/-- **Every leaf opens the word of its counter table.** -/
theorem leafWord_planted : leafWord (planted sk t base) t.vals = tabWords t := by
  funext w
  have e := eval_search_planted sk t base w
  rw [eval_searchSkipM] at e; exact e

theorem starts_planted : Starts (planted sk t base) (skSeedOf sk) t.vals := ⟨planted_treeStarts sk t base, planted_guardStarts sk t base⟩

theorem saltOf_planted (m : Message) : saltOf (planted sk t base) sk m = rOfAns (t (.msg m)) := by unfold saltOf; rw [planted_msg]

theorem trialDigest_planted (r0 : RVal) (m : Message) (i : Nat) :
    trialDigest (planted sk t base) t.vals r0 m i = decodeHMsgTarget (l3CarryOf t.vals) (base (wireHMsg (rAt r0 i) m)) := by
  unfold trialDigest; rw [planted_hMsg]

/-- What the planted signer signs for `m`. -/
noncomputable def plantRun (m : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) := signedAt (planted sk t base) t.vals sk m

theorem plantRun_eq (m : Message) : plantRun sk t base m =
    signRun (fun i => decodeHMsgTarget (l3CarryOf t.vals) (base (wireHMsg (rAt (rOfAns (t (.msg m))) i) m))) (tabWords t) M_FTS 0 0 [] [] := by
  unfold plantRun signedAt
  rw [leafWord_planted, saltOf_planted, show trialDigest (planted sk t base) t.vals (rOfAns (t (.msg m))) m = _ from funext (trialDigest_planted sk t base _ m)]

theorem eval_sign_planted (m : Message) : evalWithAnswerFn (planted sk t base) (signIdeal sk m) =
    (plantRun sk t base m).map fun y => encodeSig (sigVals t.vals (rAt (rOfAns (t (.msg m))) y.1) y.2.1 y.2.2) := by
  rw [eval_signIdeal_run (planted_site sk t base) sk m (starts_planted sk t base), saltOf_planted]
  unfold plantRun signedAt; rw [saltOf_planted]

/-- **Every list of requests to the planted signer.** -/
theorem planted_requests (ms : List Message) :
    SignedConsistent (signedList (planted sk t base) t.vals sk ms) (signedWords (tabWords t).words (signedList (planted sk t base) t.vals sk ms)) ∧
    SkipOk (signedWords (tabWords t).words (signedList (planted sk t base) t.vals sk ms)) := by
  have h := signer_requests (planted_site sk t base) sk (starts_planted sk t base) ms
  rw [leafWord_planted] at h; exact ⟨h.1, h.2.1⟩
end

/-! ### Nothing hidden matters -/

section
variable {sd : List GoodDigest} {sw : Words} {t t' : HTab}

/-- Secrets that agree on everything seen have the same disclosed values. -/
theorem Seen.labels {w0 w : Plant} (h : Seen sd sw w0 w) (u : Label) (hu : Disclosed sd sw u) : labelNode w.vals u = labelNode w0.vals u := by
  rcases u with (g | c) | s
  · exact congrArg seedNode (h.gs g hu)
  · exact congrArg feNode (h.fe c hu)
  · exact congrArg (siteRed s) (h.av s hu)

theorem l3CarryOf_congr {v v' : CircuitVals} (hv : ∀ u, Disclosed sd sw u → labelNode v u = labelNode v' u) : l3CarryOf v = l3CarryOf v' := by
  funext lf; unfold l3CarryOf; rw [hv _ (disclosed_topChild _)]

/-- Trial, digest, counters and words use only the salts, the counter tables, the fresh answers, and the two top nodes, which are always disclosed. -/
theorem plantRun_congr (sk sk' : SecretKey) (base : Hash) (hm : ∀ m, t (.msg m) = t' (.msg m)) (hc : ∀ w c, t (.wots w c) = t' (.wots w c))
    (hv : ∀ u, Disclosed sd sw u → labelNode t.vals u = labelNode t'.vals u) (m : Message) : plantRun sk t base m = plantRun sk' t' base m := by
  rw [plantRun_eq, plantRun_eq, tabWords_congr hc, l3CarryOf_congr hv, hm]

/-- **A signature does not depend on hidden secrets**: same salts and counter tables, and circuits that agree on everything disclosed once the
digest of `m` is in `sd`. -/
theorem sign_planted_congr (sk sk' : SecretKey) (base : Hash) (hm : ∀ m, t (.msg m) = t' (.msg m)) (hc : ∀ w c, t (.wots w c) = t' (.wots w c))
    (hv : ∀ u, Disclosed sd (signedWords (tabWords t).words sd) u → labelNode t.vals u = labelNode t'.vals u) (m : Message)
    (hd : ∀ y, plantRun sk t base m = some y → y.2.1 ∈ sd) :
    evalWithAnswerFn (planted sk t base) (signIdeal sk m) = evalWithAnswerFn (planted sk' t' base) (signIdeal sk' m) := by
  rw [eval_sign_planted, eval_sign_planted, ← plantRun_congr sk sk' base hm hc hv m, ← hm]
  rcases hy : plantRun sk t base m with _ | y
  · rw [Option.map_none, Option.map_none]
  have hw : ∀ l, tabWords t (wotsLeafAt l y.2.1.pos) = some (y.2.2 l) := leafWord_planted sk t base ▸ (signedAt_spec (h := planted sk t base) (v := t.vals) hy).2.2
  rw [Option.map_some, Option.map_some, sigVals_congr (hd y hy) (fun l => ?_) hv]
  rw [signedWords_at (hd y hy)]; unfold CWords.words; rw [hw l]; rfl

/-- **The form that `rem_reveal` needs**: secrets `a`, `b` that agree on everything seen for `sd` give the same next digest, and the same
signature once that digest is in `sd`. -/
theorem sign_seen (base : Hash) {a b : Plant} {pa pb : PrfTab} (ha : pa ∈ support (prfGiven a)) (hb : pb ∈ support (prfGiven b)) (pm : MsgTab)
    (raw : CtrTab) (hs : Seen sd (signedWords (tabWords (a.tab pa pm raw)).words sd) a b) (m : Message) :
    plantRun a.key (a.tab pa pm raw) base m = plantRun b.key (b.tab pb pm raw) base m ∧
    ((∀ y, plantRun a.key (a.tab pa pm raw) base m = some y → y.2.1 ∈ sd) →
      evalWithAnswerFn (planted a.key (a.tab pa pm raw) base) (signIdeal a.key m) =
        evalWithAnswerFn (planted b.key (b.tab pb pm raw) base) (signIdeal b.key m)) := by
  have hv : ∀ u, Disclosed sd (signedWords (tabWords (a.tab pa pm raw)).words sd) u →
      labelNode (a.tab pa pm raw).vals u = labelNode (b.tab pb pm raw).vals u := fun u hu => by
    rw [Plant.tab_vals ha, Plant.tab_vals hb]; exact (hs.labels u hu).symm
  have hm : ∀ m, a.tab pa pm raw (.msg m) = b.tab pb pm raw (.msg m) := fun _ => rfl
  have hc : ∀ w c, a.tab pa pm raw (.wots w c) = b.tab pb pm raw (.wots w c) := fun _ _ => rfl
  clear hs
  generalize a.tab pa pm raw = t at hv hm hc ⊢
  generalize b.tab pb pm raw = t' at hv hm hc ⊢
  exact And.intro (plantRun_congr a.key b.key base hm hc hv m) (sign_planted_congr a.key b.key base hm hc hv m)

/-- **Price of one hash call against the real signer**: `query_price` with the signer's words. They are fixed by the counter tables before the
secrets `w` are drawn. -/
theorem query_price_signer (sk : SecretKey) (t : HTab) (base : Hash) (ms : List Message) (w0 : Plant) (q : Query) :
    let sd := signedList (planted sk t base) t.vals sk ms
    let sw := signedWords (tabWords t).words sd
    Pr[fun x : BitVec 256 × Plant => queryBad (tabWords t).words sd sw q x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] + repCost q ≤
      cE + cE * surcharge sd :=
  query_price _ (planted_requests sk t base ms).2 (planted_requests sk t base ms).1 w0 q
end

end ShrincsGolfCandidate.S2795.Red
