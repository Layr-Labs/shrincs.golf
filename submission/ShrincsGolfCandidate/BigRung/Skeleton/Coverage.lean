/-
PLANNING SKELETON (ARCH stream). Never submitted. `sorry` is allowed in this directory only: this file
has five, each a headline statement of a stream (marked PLAN).

The few-time layer in the security proof, at statement level:
* what "covered" means for a digest and a signing history, in terms of the predicate `Cover.Derivable`
  of the cover certificate (`BigRung/Cover/Defs`), and the price of a history;
* the mean-price bound that `SecurityPlan.BlindFacts.mean_price` instantiates, and the arithmetic
  inequality behind it (the mixture over Binomial loads of the certified `cover` values);
* gap (iii), combinatorial half: the forward-hashing closure of the slot values that signatures carry,
  and its equality with `Cover.Derivable` (`closure_eq_derivable`); the refinement that the extraction
  uses (`not_derivable_gives_step`); both hold on nine toy children (`calc/arch/closure_check.py`);
* the antichain property of exact-sum codewords (`equal_sum_antichain`, proved).
-/
import ShrincsGolfCandidate.BigRung.Skeleton.SecurityPlan
import ShrincsGolfCandidate.BigRung.Spec.ChildCodec
import ShrincsGolfCandidate.BigRung.Mix.Audit
import ShrincsGolfCandidate.BigRung.Sec.Cover.Price
import ShrincsGolfCandidate.BigRung.Sec.Extract.Closure

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf ENNReal
open ShrincsGolfCandidate.BigRung (Cover.Params Cover.Codeword Cover.Derivable Cover.cover)

/-! ### Coverage of a digest by a history

INTEGRATION (l1/b-int, second pass): `unrankCodeword`, `digestCodeword`, `sameChild`, `Covered`, `price`,
`AdmissibleDigest`, `meanPrice` are COVER's (`Sec/Cover/Price.lean`, verbatim copies of this file's former
definitions); exported here as aliases, one constant each. -/

export ShrincsGolfCandidate.BigRung.Sec.Cover (unrankCodeword digestCodeword sameChild Covered price
  AdmissibleDigest meanPrice)

/-- `unrankCodeword` is injective on `[0, |C|)` and hits every codeword there. -/
theorem unrankCodeword_some_iff (ρ : ℕ) (c : Cover.Codeword child) :
    unrankCodeword ρ = some c ↔ ∃ h : ρ < CODEWORDS, Spec.unrankCodeword ⟨ρ, h⟩ = c := by
  unfold Sec.Cover.unrankCodeword
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- **Mean price of the full tape** (`big/SECURITY.md` sections 5.4 and 6): `E[W_T] ≤ 1 - 1/64`
(`0.9736` with the certified cover bounds).

PLAN: stream SEC-COVER. From `instance_coverage` (the probability that a uniform selection is covered,
given the loads, is the product over trees of `cover(load)`; needs `unrankCodeword` bijective and the
disjoint digest fields), linearity over the `2^39` instances with the Binomial(2^40, 2^-39) marginal
load, and `mixture_le`. -/
theorem meanPrice_le : meanPrice (2 ^ 40) ≤ 1 - priceSlack := Sec.Cover.meanPrice_le

/-- Coverage is monotone in the history: the signatures actually returned are a sub-family of the tape.

INTEGRATION (l1/b-int): hypothesis `hadm` added. Without it the statement is false once `unrankCodeword` is
defined: a non-admissible `e` in `hist'` with the instance and child of a covered `d` has no codeword, so
`Covered hist' d` fails while `Covered hist d` holds. Histories are lists of accepted digests, so `hadm`
holds wherever the statement is used. -/
theorem price_mono {hist hist' : List (BitVec 256)} (h : hist.Sublist hist')
    (hadm : ∀ e ∈ hist', Admissible e) : price hist ≤ price hist' := Sec.Cover.price_mono h hadm

/-! ### The mixture bound (arithmetic on the certified cover values) -/

/-- `sum_x Bin(r, 1/n; x) cover(x)`: a tree of an instance with `r` signatures covers a fresh uniform
selection with this probability. -/
noncomputable def childCoverage (r : ℕ) : ℚ :=
  ∑ x ∈ Finset.range (r + 1),
    (r.choose x : ℚ) * (1 / CHILDREN) ^ x * (1 - 1 / CHILDREN) ^ (r - x) * Cover.cover child x

/-- `E[cov]` after `n` signatures: `sum_r Bin(n, 2^-H; r) (childCoverage r)^kt`. -/
noncomputable def meanCoverage (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (n + 1),
    (n.choose r : ℚ) * (1 / 2 ^ HYPERTREE_BITS) ^ r * (1 - 1 / 2 ^ HYPERTREE_BITS) ^ (n - r) *
      childCoverage r ^ FOREST_TREES

/-- **The mixture bound**: `g E[cov] ≤ 2^-128 (1 - 1/64)` for the full lifetime.

PLAN: stream SEC-COVER (in progress elsewhere as `BigRung/Mix`). Inputs: `Cover.Audit.childA_cover`
(`cover(1) = 1/|C|`, bounds for `x = 2..5`, `cover ≤ 1` beyond), the majorant
`Bin(2^40, 2^-39; r) ≤ 2^r e^-2 / r! (1 - 2^-39)^-r`, loads `1..60` and a factorial tail
(`big/calc/certificate.py`: `0.97359`). The certificate must reach `x = 5` (FRZ-8). -/
theorem mixture_le :
    (ADMISSIBLE_NUM : ℚ) / ADMISSIBLE_DEN * meanCoverage (2 ^ 40) ≤ (1 - 1 / 64) / 2 ^ 128 := by
  -- INTEGRATION (l1/b-int): from MIX's `Mix.mixture_frozen` (`calc/mix/skeleton_mixture_le.lean`), for any
  -- `GATE_THRESHOLD ≤ Mix.tauFrozen` (the scheme's gate constant stays `GATE_THRESHOLD`; `tauFrozen` is the
  -- largest threshold MIX certified at `35/36`).
  have h := Mix.mixture_frozen
  have hg : (ADMISSIBLE_NUM : ℚ) / ADMISSIBLE_DEN = Mix.gate GATE_THRESHOLD := by
    norm_num [ADMISSIBLE_NUM, ADMISSIBLE_DEN, CODEWORDS, FOREST_TREES, GATE_BITS, RANK_BITS,
      Mix.gate, Mix.cardC]
    ring
  have hm : meanCoverage (2 ^ 40)
      = Mix.expCov (Cover.cover Cover.C75.child) (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) := by
    unfold meanCoverage childCoverage Mix.expCov Mix.binomExp
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Mix.instCov, Mix.binomExp, Mix.binomPMF, HYPERTREE_BITS, FOREST_TREES, CHILDREN,
      FOREST_HEIGHT]
    norm_num
    exact Or.inl rfl
  have htau : GATE_THRESHOLD ≤ Mix.tauFrozen := by decide
  have hE := Mix.expCov_nonneg' (Cover.cover_nonneg Cover.C75.child) (2 ^ 40)
  rw [hg, hm]
  refine (mul_le_mul_of_nonneg_right (Mix.gate_mono htau) hE).trans (h.trans ?_)
  norm_num

/-! ### Gap (iii), combinatorial half: forward closure = derivability -/

namespace ChildClosure

/-! INTEGRATION (l1/b-int, second pass): `Slot`, `carried`, `Closure`, `Stepped` are EXT's
(`Sec/Extract/Closure.lean`, verbatim copies of this file's former definitions), exported as aliases. -/

export ShrincsGolfCandidate.BigRung.Sec.Extract.ChildClosure (Slot carried Closure Stepped)

variable {P : Cover.Params}

/-- **Forward closure = derivability.** The slots of the target signature all lie in the forward closure
of the slots of the earlier signatures of the same child iff the target is `Cover.Derivable`.
This identifies the predicate whose law the cover certificate computes with forward hashing.

PLAN: stream SEC-EXTRACT, module `Security/Closure`. Induction on `Closure` for the invariant "a chain
slot of `g` is in the closure iff `g` was revealed with a distance at least as large; a group slot iff
`g` was revealed once or hidden with a distance at least as large", then `Cover.derivable_iff`. -/
theorem closure_eq_derivable (hs : 0 < P.s) {x : ℕ} (h : Fin x → Cover.Codeword P)
    (target : Cover.Codeword P) :
    (∀ y, y ∈ carried target → Closure (⋃ t, carried (h t)) y) ↔ Cover.Derivable h target :=
  Sec.Extract.ChildClosure.closure_eq_derivable hs h target

/-- **What the extraction uses.** If the target is not derivable, its signature carries a slot value
outside the forward closure on which the verifier makes a chain-step call: event (B2). Needs a
revealed group in every codeword (`j < k`) and `d_g > 0` (a never-opened child: its revealed groups have
a chain at distance at least 1); a hidden group above every earlier distance is at distance at least 1
once the child was opened.

PLAN: stream SEC-EXTRACT, module `Security/Closure`; `big/SECURITY.md` section 4 step 3. -/
theorem not_derivable_gives_step (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) {x : ℕ}
    (h : Fin x → Cover.Codeword P) (target : Cover.Codeword P) (hnot : ¬ Cover.Derivable h target) :
    ∃ y, y ∈ carried target ∧ Stepped y ∧ ¬ Closure (⋃ t, carried (h t)) y :=
  Sec.Extract.ChildClosure.not_derivable_gives_step hs hj hd h target hnot

end ChildClosure

/-! ### The one-time layer in the extraction: exact-sum codewords form an antichain -/

/-- **Two different digit vectors with the same sum: the first exceeds the second on some chain.** In the classification (`big/SECURITY.md` section 4 step 2): a forged layer codeword `x`
different from the signed one `y` needs, on some chain, more steps than the signature revealed, so the
value it carries lies strictly below the revealed one and is hidden: event (B2). Proved. -/
theorem equal_sum_antichain {l : ℕ} (x y : Fin l → ℕ) (h : ∑ c, x c = ∑ c, y c) (hne : x ≠ y) :
    ∃ c, y c < x c := by
  by_contra hno
  have hle : ∀ c, x c ≤ y c := fun c => not_lt.mp fun hc => hno ⟨c, hc⟩
  apply hne
  funext c
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp h c (Finset.mem_univ c)

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.equal_sum_antichain
