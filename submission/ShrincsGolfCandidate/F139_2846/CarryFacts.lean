import ShrincsGolfCandidate.F139_2846.Wire

/-!
# F139_2846 WOTS+C Carry Facts & Parameterized Submission Constructor

Provides:
- `f5Sub`: parameterized `Submission` with `sizes := { signature := SIG_BYTES }`, so
  `Completeness`, `Budgets`, and `Security` compile independently of `Images.lean`;
- `wots_pos_chainC`: every structurally valid carry digest has a digit below `w - 1`;
- `wots_incomparableC`: pointwise ordered WOTS digit vectors have equal ranks;
- `verify_steps_sumC`: constant WOTS+C verification step sum.
-/

namespace ShrincsGolfCandidate.F139_2846.Spec

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.BgsCode

/-- Parameterized `F139_2846` submission (`sizes.signature = 2846` definitionally). -/
def f5Sub (layout : Layout) (image : Program → Riscv.Image) : Submission :=
  { sizes := { signature := SIG_BYTES }, layout := layout, image := image }

/-- Output refinement interface for any `F139_2846` RV64IM image pair against `Spec` + `Wire`. -/
def F5OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  (∀ h sk, (evalWithAnswerFn h ((f5Sub layout image).run .keygen sk)).output =
    some (keygenF h sk)) ∧
  (∀ h sk msg, (evalWithAnswerFn h ((f5Sub layout image).run .sign (sk, msg))).output =
    (signStructF h sk msg).map WireCodec.encodeSig) ∧
  (∀ h msg pk sig, (evalWithAnswerFn h ((f5Sub layout image).run .verify (msg, pk, sig))).output =
    if verifyWireF h pk msg sig then some () else none)

/-- Every oracle query made by all three `F139_2846` programs has at most 6 compression blocks (`q.1 < 6`). -/
def F5QueriesBounded (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (p : Program) (input : Input (f5Sub layout image).sizes p),
    AllQueriesBounded ((f5Sub layout image).run p input)

/-- The constant sum forces a digit below `w - 1` in every structurally valid digest. -/
theorem wots_pos_chainC (l : Fin 4) (a : BitVec 256) :
    ∃ c : Fin (htL l), unrankWots l (wotsRank l a) c < htW l - 1 := by
  have hs := unrankWots_sum l (wotsRank l a)
  by_contra hn
  push Not at hn
  have hge : htL l * (htW l - 1) ≤ ∑ c : Fin (htL l), unrankWots l (wotsRank l a) c := by
    calc htL l * (htW l - 1) = ∑ _c : Fin (htL l), (htW l - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun c _ => hn c
  rw [hs] at hge
  have hlt : htTargetSum l < htL l * (htW l - 1) := by fin_cases l <;> decide
  omega

/-- Pointwise ordered digit vectors have the same decoded rank. -/
theorem wots_incomparableC (l : Fin 4) {p q : BitVec 256}
    (hle : ∀ c : Fin (htL l), unrankWots l (wotsRank l p) c ≤ unrankWots l (wotsRank l q) c) :
    wotsRank l p = wotsRank l q := by
  apply unrankWots_injective l
  have hsum : (∑ c, unrankWots l (wotsRank l p) c) = ∑ c, unrankWots l (wotsRank l q) c := by
    rw [unrankWots_sum, unrankWots_sum]
  exact funext fun c =>
    (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum c (Finset.mem_univ c)

/-- Constant WOTS+C verification step sum for any structurally valid carry digest. -/
theorem verify_steps_sumC (l : Fin 4) (a : BitVec 256) :
    (∑ c : Fin (htL l), unrankWots l (wotsRank l a) c) = htVerifyChains l :=
  unrankWots_sum l (wotsRank l a)

end ShrincsGolfCandidate.F139_2846.Spec
