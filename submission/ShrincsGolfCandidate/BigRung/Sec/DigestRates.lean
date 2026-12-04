/-
GAME-T stream, hop H7 of `big/HOPS.md` for the message-digest class: the two events of a probe of MDIG class,
(B4a) the WIDE flag and (B4b) a fresh digest covered by the signing tape, are charged per probe at the MDIG row
of the skeleton's rate table, `2^-128 + W * 2^-128`.

* `prob_covered`: a uniform 256-bit answer is `Covered` by a history `T` with probability exactly
  `price T * 2^-128` (the definition of the price).
* `FreshCovered T s`: some fresh answer logged by the digest component is `Covered` by `T`.
* **`covered_charged`**: for every handler `hb` of the rest of the game, every program, every tape the game runs
  on and every FIXED history `T`: `Pr[FreshCovered T] ≤ E[sum of coverRate (price T) over the logged probes]`,
  `coverRate W q = W * 2^-128` for a probe of MDIG class, `0` otherwise. The history `T` is a parameter: it need
  not be what the game has used so far. With `T` the digests of the whole tape this is the argument of
  `notes/FTS.md`, Theorem 1: the tape is drawn first, a fresh answer is uniform given the tape and everything
  before it, and whatever the signatures returned so far cover is covered by the whole tape
  (`Sec.Cover.price_mono`; the passage from the returned history to the tape is in `Sec/TapeOrigin`).
* `digestRate W q = advanceRate q + coverRate W q`; `digestRate_eq_callRate` (on the MDIG class it IS the
  skeleton's `callRate W q`), `digestRate_of_not_mdig` (it is `0` elsewhere), `digestRate_le_callRate`.
* **`digest_charged`**, **`digest_charged_callRate`**: `Pr[advance or FreshCovered T]` is at most the expected sum
  over the logged probes of `digestRate (price T)`, hence of `callRate (price T)`: the shape of
  `BlindFacts.charged`, for the two events of the digest class. `digest_charged_tape`: the same with `T` the
  digests of the tape the game runs on and the price `TapeMean.tapePrice`.

What is NOT here: the other classes (`Sec/Rates`), the union of the four families of events and the comparison
of the digest component's log with the experiment's list of probes (final assembly).
-/
import ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger
import ShrincsGolfCandidate.BigRung.Sec.TapeMean

namespace ShrincsGolfCandidate.BigRung.Sec.DigestRates

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest
open ShrincsGolfCandidate.BigRung.Sec.AdvanceLedger

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### A fresh answer against a fixed history -/

private theorem price_unit_aux (c : ℝ≥0∞) :
    2 ^ 128 * c / 2 ^ 256 * ((2 : ℝ≥0∞) ^ 128)⁻¹ = c / 2 ^ 256 := by
  have h0 : ((2 : ℝ≥0∞) ^ 128) ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : ((2 : ℝ≥0∞) ^ 128) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc 2 ^ 128 * c / 2 ^ 256 * ((2 : ℝ≥0∞) ^ 128)⁻¹
      = (2 ^ 128 * ((2 : ℝ≥0∞) ^ 128)⁻¹) * (c / 2 ^ 256) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ = c / 2 ^ 256 := by rw [ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **A fresh answer is covered with probability `price * 2^-128`.** For every history `T`, a uniform 256-bit
answer is `Covered` by `T` with probability exactly `price T * 2^-128`. -/
theorem prob_covered (T : List (BitVec 256)) :
    Pr[fun y : BitVec 256 => Cover.Covered T y | $ᵗ BitVec 256] = Cover.price T * Skeleton.unit := by
  classical
  rw [probEvent_uniformSample, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  unfold Cover.price Skeleton.unit
  rw [price_unit_aux]

/-- What a probe is charged for coverage at the price `W`: `W * 2^-128` if it is of MDIG class, nothing
otherwise. -/
noncomputable def coverRate (W : ℝ≥0∞) (q : Query) : ℝ≥0∞ :=
  if Spec.classOf q = some .mdig then W * Skeleton.unit else 0

/-- Some fresh answer logged by the digest component is `Covered` by the history `T`. -/
def FreshCovered (T : List (BitVec 256)) (s : DState) : Prop :=
  ∃ e ∈ s.fresh, Cover.Covered T e.2

theorem not_freshCovered_init (T : List (BitVec 256)) (tape : List Row) :
    ¬ FreshCovered T (init tape) := by
  rintro ⟨e, he, -⟩
  cases he

/-- **The conditional rate of coverage at a probe.** From a state in which no logged fresh answer is covered
by `T`, a probe ends with a covered logged fresh answer with probability at most `coverRate (price T)`. -/
theorem covered_rate_probe (T : List (BitVec 256)) (q : Query) (s : DState) (h0 : ¬ FreshCovered T s) :
    Pr[fun z => FreshCovered T z.2 | probeStep q s] ≤ coverRate (Cover.price T) q := by
  cases hq : s.table q with
  | some y =>
    rw [probeStep_some hq]
    refine le_trans (le_of_eq (probEvent_eq_zero fun z hz hf => ?_)) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h0 hf
  | none =>
    rw [probeStep_none hq, bind_pure_comp, probEvent_map]
    by_cases hc : Spec.classOf q = some .mdig
    · unfold coverRate
      rw [if_pos hc, ← prob_covered T]
      refine probEvent_mono fun y _ hf => ?_
      obtain ⟨e, he, hcov⟩ := hf
      change e ∈ (if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh) at he
      rw [if_pos hc] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact hcov
      · exact absurd ⟨e, he, hcov⟩ h0
    · refine le_trans (le_of_eq (probEvent_eq_zero fun y _ hf => ?_)) zero_le
      obtain ⟨e, he, hcov⟩ := hf
      change e ∈ (if Spec.classOf q = some .mdig then (q, y) :: s.fresh else s.fresh) at he
      rw [if_neg hc] at he
      exact h0 ⟨e, he, hcov⟩

/-- A request logs no fresh answer. -/
theorem requestStep_fresh {n : ℕ} {m : Message} {s : DState} :
    ∀ z ∈ support (requestStep n m s), z.2.fresh = s.fresh := by
  intro z hz
  rcases requestStep_support hz with ⟨-, hz2⟩ | ⟨-, t₀, -, -, hz2⟩ <;>
  · rw [hz2] <;> rfl

/-! ### The whole run -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- The conditional rate of coverage at every step of the game. -/
theorem covered_rate_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (T : List (BitVec 256))
    (q : ι ⊕ Op) (st : S × DState) (h0 : ¬ FreshCovered T st.2) :
    Pr[fun x => FreshCovered T x.2.2 | ((hb.parallelStateT (digest n)) q).run st] ≤
      SecBase.PublicTrace.charge (spec := Base + DigestSpec) probeOf (coverRate (Cover.price T)) q st := by
  obtain ⟨s, d⟩ := st
  rcases q with b | (q' | m)
  · rw [parallel_inl, probEvent_map]
    exact le_trans (le_of_eq (probEvent_eq_zero fun w _ hf => h0 hf)) zero_le
  · rw [parallel_inr, probEvent_map]
    exact covered_rate_probe T q' d h0
  · rw [parallel_inr, probEvent_map]
    refine le_trans (le_of_eq (probEvent_eq_zero fun w hw hf => h0 ?_)) zero_le
    obtain ⟨e, he, hcov⟩ := hf
    change e ∈ w.2.fresh at he
    rw [requestStep_fresh w hw] at he
    exact ⟨e, he, hcov⟩

/-- **A fresh digest covered by a fixed history is charged `price * 2^-128` per probe of MDIG class.** For
every handler `hb` of the rest of the game, every program, every state `s` of the rest, every tape the game runs
on and every history `T`: the probability that some fresh answer logged by the digest component is `Covered` by
`T` is at most the expected sum of `coverRate (price T)` over the logged probes. -/
theorem covered_charged (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) (T : List (BitVec 256)) :
    Pr[fun z => FreshCovered T z.2.2 |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.map (coverRate (Cover.price T))).sum) := by
  have h1 := flag_le_sumRisk (hb.parallelStateT (digest n)) (fun st : S × DState => FreshCovered T st.2)
    (SecBase.PublicTrace.charge (spec := Base + DigestSpec) probeOf (coverRate (Cover.price T)))
    (fun _ => True) (fun _ _ _ _ _ => trivial) (fun q st _ h0 => covered_rate_run n hb T q st h0)
    p (s, init tape) trivial (not_freshCovered_init T tape)
  have h3 := expected_log (hb.parallelStateT (digest n)) (fun st : S × DState => st.2.probes)
    (probeOf (ι := ι)) (probes_log n hb) (coverRate (Cover.price T)) p (s, init tape)
  have hnil : (((init tape).probes).map (coverRate (Cover.price T))).sum = 0 := by simp [init]
  rw [h3]
  change _ ≤ _ + (((init tape).probes).map (coverRate (Cover.price T))).sum
  rw [hnil, add_zero]
  exact h1

/-! ### The MDIG row of the rate table -/

/-- What a probe is charged for the two events of the digest class at the price `W`. -/
noncomputable def digestRate (W : ℝ≥0∞) (q : Query) : ℝ≥0∞ := advanceRate q + coverRate W q

/-- On the MDIG class, `digestRate` is the skeleton's `callRate`: `2^-128 + W * 2^-128`. -/
theorem digestRate_eq_callRate (W : ℝ≥0∞) {q : Query} (h : Spec.classOf q = some .mdig) :
    digestRate W q = Skeleton.callRate W q := by
  unfold digestRate advanceRate coverRate Skeleton.callRate
  rw [if_pos h, if_pos h, h]
  rfl

/-- Outside the MDIG class, `digestRate` is `0`. -/
theorem digestRate_of_not_mdig (W : ℝ≥0∞) {q : Query} (h : Spec.classOf q ≠ some .mdig) :
    digestRate W q = 0 := by
  unfold digestRate advanceRate coverRate
  rw [if_neg h, if_neg h, add_zero]

/-- `digestRate` is at most the skeleton's `callRate`, for every call. -/
theorem digestRate_le_callRate (W : ℝ≥0∞) (q : Query) : digestRate W q ≤ Skeleton.callRate W q := by
  by_cases h : Spec.classOf q = some .mdig
  · exact (digestRate_eq_callRate W h).le
  · rw [digestRate_of_not_mdig W h]
    exact zero_le

/-- **The two events of the digest class, charged per probe.** For every handler `hb` of the rest of the game,
every program, every tape the game runs on and every history `T`: the probability that the WIDE flag is raised
or that some logged fresh answer is `Covered` by `T` is at most the expected sum of `digestRate (price T)` over
the probes logged by the digest component. -/
theorem digest_charged (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) (T : List (BitVec 256)) :
    Pr[fun z => z.2.2.advance = true ∨ FreshCovered T z.2.2 |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.map (digestRate (Cover.price T))).sum) := by
  have hsum : ∀ l : List Query, (l.map (digestRate (Cover.price T))).sum =
      (l.map advanceRate).sum + (l.map (coverRate (Cover.price T))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, ih, digestRate]
      ac_rfl
  simp only [hsum]
  rw [expectedValue_add]
  exact (probEvent_or_le _ _ _).trans
    (add_le_add (advance_charged n hb p s tape) (covered_charged n hb p s tape T))

/-- **The digest class in the shape of `BlindFacts.charged`.** The same bound with the skeleton's `callRate`
at the price of `T`, on the probes logged by the digest component (a probe that is not of MDIG class is charged
its own class's rate, which is more than the nothing it costs here). -/
theorem digest_charged_callRate (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) (T : List (BitVec 256)) :
    Pr[fun z => z.2.2.advance = true ∨ FreshCovered T z.2.2 |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.map (Skeleton.callRate (Cover.price T))).sum) :=
  (digest_charged n hb p s tape T).trans (expectedValue_mono _ fun _ =>
    List.sum_le_sum fun q _ => digestRate_le_callRate _ q)

/-- **The digest class against the tape the game runs on.** With `T` the digests of the tape and the price
`TapeMean.tapePrice` of the tape: the flag or a logged fresh answer covered by the WHOLE tape is charged per
logged probe at `callRate (tapePrice tape)`. -/
theorem digest_charged_tape (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (tape : List Row) :
    Pr[fun z => z.2.2.advance = true ∨ FreshCovered (tape.map Subtype.val) z.2.2 |
        (simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape)] ≤
      expectedValue ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init tape))
        (fun z => (z.2.2.probes.map (Skeleton.callRate (TapeMean.tapePrice tape))).sum) :=
  digest_charged_callRate n hb p s tape (tape.map Subtype.val)

end Run

/-- The MDIG row, spelled out: a probe of MDIG class is charged `2^-128 + W * 2^-128`. -/
example (W : ℝ≥0∞) (c : BitVec 56) (R : BitVec 128) (m : Message) :
    digestRate W (Spec.mdigQuery c R m) = ((2 : ℝ≥0∞) ^ 128)⁻¹ + W * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [digestRate_eq_callRate W (Spec.classOf_mdig c R m)]
  unfold Skeleton.callRate
  rw [Spec.classOf_mdig]
  rfl

/-- A RAND input is charged nothing by the digest component. -/
example (W : ℝ≥0∞) (sk : SecretKey) (m : Message) : digestRate W (Spec.randQuery sk m) = 0 :=
  digestRate_of_not_mdig W (by rw [Spec.classOf_rand]; decide)

end ShrincsGolfCandidate.BigRung.Sec.DigestRates

#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.prob_covered
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.covered_rate_probe
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.covered_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.digestRate_eq_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.digestRate_le_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.digest_charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.digest_charged_callRate
#print axioms ShrincsGolfCandidate.BigRung.Sec.DigestRates.digest_charged_tape
