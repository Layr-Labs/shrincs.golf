/-
GAME-F stream (final assembly): the blind experiment of `big/HOPS.md` section 1 and the four fields of the
skeleton's `BlindFacts` from the hop-level ingredients.

`Parts` is the list of what the hops deliver, each field in the exact shape the assembly consumes:

* the experiment E7 (`Out`, `law a Q t`, `probes`), its verdict and its four flags: `keyHit` (B5),
  `ghost` (the blind handler's silent flag: (B1), (B2), (B3)), `advance` (B4a, the WIDE flag of GAME-T's digest
  component) and the logged fresh MDIG answers `fresh` (B4b);
* `transfer` (hops H1-H6 composed, T-free): a win within budget in the functional game is at most the mean over
  the tape of `Pr[verdict some true ∨ keyHit ∨ advance ∨ ghost | E7]`;
* `terminal` (hop H8): on a run of E7 on a tape of `2^40` rows with verdict `some true` and none of the three
  flags, some fresh MDIG answer is `Covered` by the tape;
* `key_law`, `ghost_law`, `digest_law` (hop H7): each flag charged at its FINE rate (`Sec/Accounting`) over a
  sub-list of the probes;
* `reserved` (hop H1): fewer than `Q` probes.

The tape (`tape40 = TapeDigest.sample (2^40)`), the rows (`TapeDigest.Row`, admissible digests) and the price
(`TapeMean.tapePrice`) are fixed here, and `mean_price` is proved (GAME-T's H9 on COVER's `meanPrice_le`).

`blindFacts_of_parts`: the experiment of a `Parts` satisfies `Skeleton.BlindFacts`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Accounting
import ShrincsGolfCandidate.BigRung.Skeleton.Coverage

namespace ShrincsGolfCandidate.BigRung.Sec.Assembly

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest

/-- The event (B4b) of an outcome on the tape `t`: some logged fresh MDIG answer is covered by the tape. -/
def FreshCovered {Out : Type} (fresh : Out → List (BitVec 256)) (t : List Row) (z : Out) : Prop :=
  ∃ d ∈ fresh z, Cover.Covered (t.map Subtype.val) d

/-- The tape: `2^40` independent uniform admissible digests. Irreducible, so that no unification ever unfolds
the recursion of `sample` on `2^40`. -/
@[irreducible] noncomputable def tape40 : ProbComp (List Row) := sample (2 ^ 40)

theorem tape40_length : ∀ t ∈ support tape40, t.length = 2 ^ 40 := by
  unfold tape40
  exact sample_length _

theorem tape40_mean_price : expectedValue tape40 TapeMean.tapePrice ≤ 1 - Skeleton.priceSlack := by
  unfold tape40
  exact TapeMean.mean_price

/-- What the hops deliver, in the shape the assembly consumes. Every field but the first eight is a proof
obligation of a named hop (`big/PROGRESS-GAMEF.md`, dependency table). -/
structure Parts where
  /-- The outcome of one run of E7. -/
  Out : Type
  /-- E7: draw the key and the planted table, run the cut marked game with private tables, the programmed
  digest component on the tape `t` and the blind handler. -/
  law : Adversary Skeleton.sizes → ℕ → List Row → ProbComp Out
  /-- The adversary's hash calls and those of the final verification, in order. -/
  probes : Out → List Query
  /-- The verdict of the cut game (`none`: cut). -/
  verdict : Out → Option Bool
  keyHit : Out → Prop
  ghost : Out → Prop
  advance : Out → Prop
  /-- The fresh answers of MDIG probes (`DState.fresh`). -/
  fresh : Out → List (BitVec 256)
  /-- The probes each component logs (each charged at most what `probes` is charged at its fine rate, on every
  run: a sub-list, a rearrangement of a part, or a list whose extra entries are honest calls of rate zero). -/
  keyProbes : Out → List Query
  ghostProbes : Out → List Query
  digestProbes : Out → List Query
  keyProbes_le : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row), ∀ z ∈ support (law a Q t),
    ((keyProbes z).map PrivateEncoding.keyRate).sum ≤ ((probes z).map PrivateEncoding.keyRate).sum
  ghostProbes_le : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row), ∀ z ∈ support (law a Q t),
    ((ghostProbes z).map Accounting.ghostRate).sum ≤ ((probes z).map Accounting.ghostRate).sum
  digestProbes_le : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row), ∀ z ∈ support (law a Q t),
    ∀ W, ((digestProbes z).map (DigestRates.digestRate W)).sum ≤
      ((probes z).map (DigestRates.digestRate W)).sum
  /-- **H1-H6** (cut, private tables, programmed digest search, tape first, planted circuit with label-reading
  honest programs, blind handler). -/
  transfer : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ), 1 ≤ Q →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Skeleton.Spec.program a] ≤
      expectedValue tape40 fun t =>
        Pr[fun z => verdict z = some true ∨ keyHit z ∨ advance z ∨ ghost z | law a Q t]
  /-- **H8** (terminal step, with EXT's `winning_frozen` and GAME-T's origin of digest points). -/
  terminal : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row), t.length = 2 ^ 40 →
    ∀ z ∈ support (law a Q t), verdict z = some true → ¬ keyHit z → ¬ advance z → ¬ ghost z →
      FreshCovered fresh t z
  /-- **H2** rate: (B5) at `keyRate`. -/
  key_law : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row),
    Pr[keyHit | law a Q t] ≤
      expectedValue (law a Q t) fun z => ((keyProbes z).map PrivateEncoding.keyRate).sum
  /-- **H6 / H7** rate: the silent flag at `ghostRate` (sites and ODIG). -/
  ghost_law : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row),
    Pr[ghost | law a Q t] ≤
      expectedValue (law a Q t) fun z => ((ghostProbes z).map Accounting.ghostRate).sum
  /-- **H3 / H7** rate: advance or a fresh answer covered by the tape, at `digestRate (tapePrice t)`. -/
  digest_law : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row),
    Pr[fun z => advance z ∨ FreshCovered fresh t z | law a Q t] ≤
      expectedValue (law a Q t) fun z =>
        ((digestProbes z).map (DigestRates.digestRate (TapeMean.tapePrice t))).sum
  /-- **H1** consequence: one honest call is reserved. -/
  reserved : ∀ (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List Row) (z : Out), 1 ≤ Q →
    z ∈ support (law a Q t) → (probes z).length < Q

/-- The blind experiment of a `Parts` (`big/HOPS.md` section 1). -/
noncomputable def Parts.experiment (P : Parts) : Skeleton.BlindExperiment where
  Row := Row
  Out := P.Out
  tape := tape40
  law := P.law
  probes := P.probes
  price := TapeMean.tapePrice
  bad := fun t z => P.keyHit z ∨ P.ghost z ∨ (P.advance z ∨ FreshCovered P.fresh t z)

/-- **`BlindFacts.mean_price`** for every experiment built on the tape (no hypothesis). -/
theorem mean_price (P : Parts) :
    expectedValue P.experiment.tape P.experiment.price ≤ 1 - Skeleton.priceSlack :=
  tape40_mean_price

/-- **`BlindFacts.charged`** from the three fine laws. -/
theorem charged (P : Parts) (a : Adversary Skeleton.sizes) (Q : ℕ) (t : List P.experiment.Row) :
    Pr[P.experiment.bad t | P.experiment.law a Q t] ≤
      expectedValue (P.experiment.law a Q t)
        (fun z => ((P.experiment.probes z).map (Skeleton.callRate (P.experiment.price t))).sum) :=
  Accounting.charged_of_parts_le (P.law a Q t) P.probes P.keyProbes P.ghostProbes P.digestProbes
    (TapeMean.tapePrice t) P.keyHit P.ghost (fun z => P.advance z ∨ FreshCovered P.fresh t z)
    (P.key_law a Q t) (P.ghost_law a Q t) (P.digest_law a Q t)
    (P.keyProbes_le a Q t) (P.ghostProbes_le a Q t) (fun z hz => P.digestProbes_le a Q t z hz _)

/-- **`BlindFacts.winning`**: H1-H6, then H8 on the unflagged runs. -/
theorem winning (P : Parts) (a : Adversary Skeleton.sizes) (Q : ℕ) (hQ : 1 ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Skeleton.Spec.program a] ≤
      expectedValue P.experiment.tape (fun t => Pr[P.experiment.bad t | P.experiment.law a Q t]) := by
  refine (P.transfer a Q hQ).trans (expectedValue_mono_of_support fun t ht => ?_)
  have hlen : t.length = 2 ^ 40 := tape40_length t ht
  refine probEvent_mono fun z hz h => ?_
  change P.keyHit z ∨ P.ghost z ∨ (P.advance z ∨ FreshCovered P.fresh t z)
  by_cases hk : P.keyHit z
  · exact Or.inl hk
  by_cases hg : P.ghost z
  · exact Or.inr (Or.inl hg)
  by_cases ha : P.advance z
  · exact Or.inr (Or.inr (Or.inl ha))
  rcases h with hv | hk' | ha' | hg'
  · exact Or.inr (Or.inr (Or.inr (P.terminal a Q t hlen z hz hv hk ha hg)))
  · exact absurd hk' hk
  · exact absurd ha' ha
  · exact absurd hg' hg

/-- **The skeleton's `BlindFacts` for the experiment of a `Parts`.** -/
theorem blindFacts_of_parts (P : Parts) : Skeleton.BlindFacts P.experiment where
  winning := winning P
  charged := charged P
  reserved := P.reserved
  mean_price := mean_price P

/-- **`blind_experiment` from the parts.** -/
theorem blind_experiment_of_parts (P : Parts) : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  ⟨P.experiment, blindFacts_of_parts P⟩

end ShrincsGolfCandidate.BigRung.Sec.Assembly

#print axioms ShrincsGolfCandidate.BigRung.Sec.Assembly.mean_price
#print axioms ShrincsGolfCandidate.BigRung.Sec.Assembly.charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.Assembly.winning
#print axioms ShrincsGolfCandidate.BigRung.Sec.Assembly.blindFacts_of_parts
#print axioms ShrincsGolfCandidate.BigRung.Sec.Assembly.blind_experiment_of_parts
