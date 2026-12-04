/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

Second level of the security field: `FunctionalSecurity` (what `Certificate.security_of` consumes) is
derived from an abstract "blind experiment" with four facts, `BlindFacts`. The derivation is the
accounting of `big/SECURITY.md` section 5.3 (class switching) and it is machine-checked here:

    Pr[win and calls ≤ Q] ≤ E_tape[ sum over probes of rate(class, W_tape) ]
                          ≤ (Q - 1) (1 + 2^-130 + E[W]) u ≤ Q / 2^127        (u = 2^-128, E[W] ≤ 1 - δ).

It is the reference's `ShrincsSecurityDomainRates.one_call` / `AdaptiveRates.transcript` /
`BlindAllocation.total`, with this design's rate table: 14 classes, 129-bit chain classes at `u`, the
digest class at `(1 + W) u`, and the mean of the price over the tape in place of the reference's
occupancy cap.

The rate table is `classRate`. Two rows deserve a reviewer's eye:
* `onode`, `fnode`, `froot` carry NO guess term: a hit on a Merkle sibling that no signature revealed is
  not an event (`big/SECURITY.md` section 3, "hidden siblings"). A proof that blinds node inputs the way
  the reference's `ShrincsSecurityBlindPayload.inspect` does would have to charge `2 u` here, and
  `classRate_le` would be false.
* `opk`, `fpk`, `fgrp` carry a guess term for TWO hidden slot values (`2^-258`), not one: their inputs are
  all hidden or all derivable (`big/SECURITY.md` section 3, "all-or-nothing"), and `l, k, s ≥ 2`.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Certificate
import ShrincsGolfCandidate.BigRung.Spec.Parse

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist

/-! ### Call classes

INTEGRATION (l1/b-int): `CallClass`, `queryTag`, `classOf` were verbatim copies of SPEC-A's (`Spec/Parse`);
they are now aliases of SPEC-A's constants. -/

export ShrincsGolfCandidate.BigRung.Spec (CallClass queryTag classOf)

/-! ### The rate table (`big/SECURITY.md` section 3) -/

/-- `u = 2^-128`. -/
noncomputable def unit : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- What the classes other than the digest class may cost, in units of `u`, above 1: the pair-guess
terms of the compression classes. -/
noncomputable def classSlack : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 130)⁻¹

/-- Probability that ONE call of the adversary or of the final verification advances a forgery, by class;
`W` is the price of the signing tape in units of `u`.

| class | events | rate |
|---|---|---|
| OSEED, FSEED, RAND | (B5) the key field is the secret key | `2^-256` |
| OSTEP, FSTEP, FGSTEP | (B1) second preimage on 129 bits; (B2) the value is a hidden honest slot value | `2^-129 + 2^-129` |
| FGRP | (B1) on 129 bits; (B2) the honest tuple of hidden chain ends | `2^-129 + 2^-258` |
| OPK, FPK | (B1) on 128 bits; (B2) the honest tuple of hidden ends | `2^-128 + 2^-258` |
| ONODE, FNODE, FROOT | (B1) on 128 bits; NO guess term | `2^-128` |
| ODIG | (B3) layer-digest match: the 128 pinned bits of the honest accepted answer | `2^-128` |
| MDIG | (B4a) the randomizer of a message not yet signed; (B4b) admissible and covered | `2^-128 + W 2^-128` |
-/
noncomputable def classRate (W : ℝ≥0∞) : CallClass → ℝ≥0∞
  | .oseed | .fseed | .rand => ((2 : ℝ≥0∞) ^ 256)⁻¹
  | .ostep | .fstep | .fgstep => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹
  | .fgrp => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 258)⁻¹
  | .opk | .fpk => ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 258)⁻¹
  | .onode | .fnode | .froot => ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .odig => ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .mdig => ((2 : ℝ≥0∞) ^ 128)⁻¹ + W * ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- The rate of a call: its class's rate, zero outside the 14 classes. -/
noncomputable def callRate (W : ℝ≥0∞) (q : Query) : ℝ≥0∞ :=
  match classOf q with
  | some c => classRate W c
  | none => 0

set_option exponentiation.threshold 1024 in
private theorem key_le : ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ (1 + classSlack) * unit := by
  unfold classSlack unit
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem chain_le :
    ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹ ≤ (1 + classSlack) * unit := by
  unfold classSlack unit
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow]

set_option exponentiation.threshold 1024 in
private theorem group_le :
    ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 258)⁻¹ ≤ (1 + classSlack) * unit := by
  unfold classSlack unit
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow]

set_option exponentiation.threshold 1024 in
private theorem compress_le :
    ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 258)⁻¹ ≤ (1 + classSlack) * unit := by
  unfold classSlack unit
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem node_le : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ (1 + classSlack) * unit := by
  unfold classSlack unit
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow]

/-- **`one_call`.** Every class costs at most `(1 + 2^-130 + W) u`: the non-digest classes at most
`(1 + 2^-130) u` whatever the tape, the digest class `(1 + W) u`. -/
theorem classRate_le (W : ℝ≥0∞) (c : CallClass) : classRate W c ≤ (1 + classSlack + W) * unit := by
  have base : (1 + classSlack) * unit ≤ (1 + classSlack + W) * unit :=
    mul_le_mul' le_self_add le_rfl
  cases c
  case mdig =>
    change unit + W * unit ≤ _
    calc unit + W * unit = (1 + W) * unit := by ring
      _ ≤ (1 + classSlack + W) * unit :=
        mul_le_mul' (by rw [add_right_comm]; exact le_self_add) le_rfl
  case oseed => exact key_le.trans base
  case fseed => exact key_le.trans base
  case rand => exact key_le.trans base
  case ostep => exact chain_le.trans base
  case fstep => exact chain_le.trans base
  case fgstep => exact chain_le.trans base
  case fgrp => exact group_le.trans base
  case opk => exact compress_le.trans base
  case fpk => exact compress_le.trans base
  case onode => exact node_le.trans base
  case fnode => exact node_le.trans base
  case froot => exact node_le.trans base
  case odig => exact node_le.trans base

theorem callRate_le (W : ℝ≥0∞) (q : Query) : callRate W q ≤ (1 + classSlack + W) * unit := by
  unfold callRate
  cases classOf q with
  | none => exact zero_le
  | some c => exact classRate_le W c

/-- The rates of a list of probes: at most its length times the per-call bound. -/
theorem probes_rate_le (W : ℝ≥0∞) (qs : List Query) :
    (qs.map (callRate W)).sum ≤ (qs.length : ℝ≥0∞) * ((1 + classSlack + W) * unit) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one]
    calc callRate W q + (qs.map (callRate W)).sum
        ≤ (1 + classSlack + W) * unit + (qs.length : ℝ≥0∞) * ((1 + classSlack + W) * unit) :=
          add_le_add (callRate_le W q) ih
      _ = ((qs.length : ℝ≥0∞) + 1) * ((1 + classSlack + W) * unit) := by ring

/-! ### The blind experiment -/

/-- Slack of the mean price: `E[W] ≤ 1 - 1/64`. The cover certificate gives `1 - 0.0264`
(`big/SECURITY.md` section 6); any slack above `2^-130` closes the accounting. -/
noncomputable def priceSlack : ℝ≥0∞ := (64 : ℝ≥0∞)⁻¹

/-- The experiment the security streams build: the contract's game on the functional programs after the
game hops of `big/SECURITY.md` section 5 (secret-key calls replaced by independent values, the honest
structure planted, the signing digests drawn from a tape sampled first, hidden slot values answered
blind). The reference's counterpart is `ShrincsSecurityBlindRisk.law` with `ShrincsSecurityLifetimeTape`. -/
structure BlindExperiment where
  /-- One row of the signing tape: what the first signature of a message consumes (the accepted digest,
  uniform on the admissible digests, and its counter). -/
  Row : Type
  /-- The outcome of one blind run: verdict, flags, the probes. -/
  Out : Type
  /-- The whole tape, `2^40` rows, sampled before the game. -/
  tape : ProbComp (List Row)
  /-- The blind game for an adversary and a budget, given the tape. -/
  law : Adversary sizes → ℕ → List Row → ProbComp Out
  /-- The oracle calls of the adversary and of the final verification, in order; honest calls of key
  generation and signing are not probes. -/
  probes : Out → List Query
  /-- `W_T`: the price of the tape in units of `u`, `2^128 g 2^-H` times the sum over instances of the
  probability that a uniform admissible digest landing there is covered. -/
  price : List Row → ℝ≥0∞
  /-- Some probe is an event of type (B1)-(B5) of `big/SECURITY.md` section 4. -/
  bad : List Row → Out → Prop

/-- What the security streams owe about the blind experiment. -/
structure BlindFacts (E : BlindExperiment) : Prop where
  /-- **Game hops and classification** (SEC-GAME, SEC-EXTRACT): a win within budget in the real functional
  game is, up to identical-until-bad steps whose bad events are among (B1)-(B5), a blind run in which
  some probe is an event. The classification (`big/SECURITY.md` section 4) is what shows that a winning
  run without (B1), (B2), (B3), (B5) has a (B4) probe: the verifier's digest call. -/
  winning :
    ∀ (a : Adversary sizes) (Q : ℕ), 1 ≤ Q →
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Spec.program a] ≤
        expectedValue E.tape (fun t => Pr[E.bad t | E.law a Q t])
  /-- **The rate table** (SEC-RATES): given the tape, the event is charged call by call at the rate of
  each probe's class. One lemma per class behind this field. -/
  charged :
    ∀ (a : Adversary sizes) (Q : ℕ) (t : List E.Row),
      Pr[E.bad t | E.law a Q t] ≤
        expectedValue (E.law a Q t) (fun z => ((E.probes z).map (callRate (E.price t))).sum)
  /-- One honest call is reserved (key generation makes 381,951): the probes of a run within budget are
  fewer than `Q`. -/
  reserved :
    ∀ (a : Adversary sizes) (Q : ℕ) (t : List E.Row) (z : E.Out), 1 ≤ Q →
      z ∈ support (E.law a Q t) → (E.probes z).length < Q
  /-- **Mean price** (SEC-COVER): `E[W_T] = 2^128 g E[cov] ≤ 1 - δ`, from the cover certificate
  (`BigRung/Cover`, `cover(1..5)`) and the mixture bound over Binomial(2^40, 2^-39) loads. -/
  mean_price : expectedValue E.tape E.price ≤ 1 - priceSlack

private theorem two_unit : 2 * unit = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
  unfold unit
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem slack_le : 1 + classSlack + (1 - priceSlack) ≤ 2 := by
  have h1 : classSlack ≤ priceSlack := by
    unfold classSlack priceSlack
    apply ENNReal.inv_le_inv.mpr
    norm_num
  have h2 : priceSlack ≤ 1 := by
    unfold priceSlack
    apply ENNReal.inv_le_one.mpr
    norm_num
  calc 1 + classSlack + (1 - priceSlack) ≤ 1 + priceSlack + (1 - priceSlack) := by gcongr
    _ = 1 + (priceSlack + (1 - priceSlack)) := by ring
    _ = 1 + 1 := by rw [add_tsub_cancel_of_le h2]
    _ = 2 := one_add_one_eq_two

/-- **Security of the functional scheme from the blind experiment.** The accounting of
`big/SECURITY.md` section 5.3: per-call rates on every path, the mean of the price over the tape. -/
theorem functionalSecurity_of (E : BlindExperiment) (F : BlindFacts E) : FunctionalSecurity := by
  intro a Q hQ
  change _ ≤ (Q : ℝ≥0∞) / 2 ^ 127
  refine (F.winning a Q hQ).trans ?_
  have step : ∀ t, Pr[E.bad t | E.law a Q t] ≤
      ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + E.price t) * unit) := by
    intro t
    refine (F.charged a Q t).trans ?_
    apply expectedValue_le_of_support
    intro z hz
    refine (probes_rate_le _ _).trans ?_
    gcongr
    exact Nat.le_sub_one_of_lt (F.reserved a Q t z hQ hz)
  refine (expectedValue_mono _ step).trans ?_
  have hlin : (fun t => ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + E.price t) * unit)) =
      fun t => E.price t * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
        ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit) := by
    funext t
    ring
  rw [hlin, expectedValue_add, expectedValue_mul_const]
  calc expectedValue E.tape E.price * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
        expectedValue E.tape (fun _ => ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit))
      ≤ (1 - priceSlack) * (((Q - 1 : ℕ) : ℝ≥0∞) * unit) +
          ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack) * unit) :=
        add_le_add (mul_le_mul' F.mean_price le_rfl) (expectedValue_le_of_le _ fun _ => le_rfl)
    _ = ((Q - 1 : ℕ) : ℝ≥0∞) * ((1 + classSlack + (1 - priceSlack)) * unit) := by ring
    _ ≤ ((Q - 1 : ℕ) : ℝ≥0∞) * (2 * unit) := by
        gcongr
        exact slack_le
    _ ≤ (Q : ℝ≥0∞) * (2 * unit) := by
        gcongr
        exact Nat.sub_le Q 1
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := by rw [two_unit, div_eq_mul_inv]

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.classRate_le
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.functionalSecurity_of
