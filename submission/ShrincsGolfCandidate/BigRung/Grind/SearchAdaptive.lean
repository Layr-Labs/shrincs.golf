import ShrincsGolfCandidate.BigRung.Grind.Search

/-! # Kill test K2 (A'): searches whose inputs depend on the oracle

A search's inputs may be computed from oracle answers (a randomizer `H(sk, msg)`, a tree root),
provided they lie in a search domain `T` and depend only on the answers outside `T`. Then, for a
uniform table, the search still fails with probability exactly `(1 - p) ^ cutoff`. -/

open OracleComp OracleSpec ENNReal

namespace ShrincsGolfCandidate.BigRung.Grind

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Nonempty R]
  [SampleableType R]

/-- Inputs of one search as a function of the answer table: injective in the try, inside the
search domain `T`, and determined by the answers outside `T`. -/
structure AdaptiveInputs (T : Finset D) (cutoff : Nat) where
  inputs : (D → R) → Fin cutoff → D
  injective : ∀ g, Function.Injective (inputs g)
  mem : ∀ g i, inputs g i ∈ T
  outside : ∀ g g', (∀ x, x ∉ T → g x = g' x) → inputs g = inputs g'

omit [DecidableEq R] in
theorem card_tables_rejecting_adaptive {T : Finset D} {cutoff : Nat}
    (A : AdaptiveInputs (R := R) T cutoff) (accept : R → Prop) [DecidablePred accept] :
    (Finset.univ.filter fun g : D → R => ∀ i, ¬ accept (g (A.inputs g i))).card
      = (Finset.univ.filter fun r => ¬ accept r).card ^ cutoff
        * Fintype.card R ^ (Fintype.card D - cutoff) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : D => x ∈ T) (fun _ => R)
  -- inputs as a function of the outside part
  let glue : ({x // x ∈ T} → R) → ({x // x ∉ T} → R) → D → R := fun gi go => e.symm (gi, go)
  have hglue_out : ∀ gi gi' go, ∀ x, x ∉ T → glue gi go x = glue gi' go x := by
    intro gi gi' go x hx; simp [glue, e, Equiv.piEquivPiSubtypeProd, hx]
  have hglue_in : ∀ gi go (x : {x // x ∈ T}), glue gi go x = gi x := by
    intro gi go x; simp [glue, e, Equiv.piEquivPiSubtypeProd, x.2]
  let pts : ({x // x ∉ T} → R) → Fin cutoff → {x // x ∈ T} := fun go i =>
    ⟨A.inputs (glue (fun _ => Classical.arbitrary R) go) i, A.mem _ i⟩
  have hpts : ∀ gi go i, A.inputs (glue gi go) i = (pts go i).1 := by
    intro gi go i
    simp only [pts]
    rw [A.outside _ _ (hglue_out gi _ go)]
  have hpinj : ∀ go, Function.Injective (pts go) := by
    intro go i j h
    exact A.injective _ (congrArg Subtype.val h)
  have hTle : ∀ go : {x // x ∉ T} → R, cutoff ≤ T.card := by
    intro go
    simpa using Fintype.card_le_of_injective _ (hpinj go)
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  have hinner : ∀ go : {x // x ∉ T} → R,
      (∑ gi : {x // x ∈ T} → R, if ∀ i, ¬ accept (e.symm (gi, go) (A.inputs (e.symm (gi, go)) i))
        then 1 else 0)
        = (Finset.univ.filter fun r => ¬ accept r).card ^ cutoff
          * Fintype.card R ^ (T.card - cutoff) := by
    intro go
    rw [← Finset.card_filter]
    have := card_tables_rejecting (D := {x // x ∈ T}) (R := R) (pts go) (hpinj go) accept
    rw [Fintype.card_coe] at this
    rw [← this]
    congr 1
    apply Finset.filter_congr
    intro gi _
    refine forall_congr' fun i => ?_
    change ¬ accept (glue gi go (A.inputs (glue gi go) i)) ↔ ¬ accept (gi (pts go i))
    rw [hpts gi go i, hglue_in]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, smul_eq_mul,
    Fintype.card_subtype_compl, Fintype.card_coe]
  have hle := hTle (fun _ => Classical.arbitrary R)
  have hTD : T.card ≤ Fintype.card D := Finset.card_le_univ T
  rw [mul_comm, mul_assoc, ← pow_add]
  congr 2
  omega

omit [DecidableEq R] in
/-- One adaptive search fails, for a uniform table, with probability exactly
`rejectRate accept ^ cutoff`. -/
theorem probEvent_table_adaptiveSearchFails {T : Finset D} {cutoff : Nat}
    (A : AdaptiveInputs (R := R) T cutoff) (accept : R → Prop) [DecidablePred accept] :
    Pr[fun g => SearchFails (A.inputs g) accept g | ($ᵗ (D → R) : ProbComp (D → R))]
      = rejectRate accept ^ cutoff := by
  classical
  have hle : cutoff ≤ Fintype.card D := by
    simpa using Fintype.card_le_of_injective _ (A.injective fun _ => Classical.arbitrary R)
  unfold SearchFails
  rw [probEvent_uniformSample, card_tables_rejecting_adaptive A accept, rejectRate,
    Fintype.card_fun]
  have hR : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp
  have hR' : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm, Nat.add_sub_cancel_left, pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow,
    ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hR) (pow_ne_top hR'), div_eq_mul_inv,
    div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- **(A'), adaptive inputs.** As `lazy_failure_le`, but search `s` has a search domain `T s`
and inputs computed from the answers outside `T s`. -/
theorem lazy_failure_le_adaptive {S : Type} [Fintype S] {cutoff : S → Nat} (T : S → Finset D)
    (A : (s : S) → AdaptiveInputs (R := R) (T s) (cutoff s))
    (accept : S → R → Prop) [∀ s, DecidablePred (accept s)]
    (program : OracleComp (D →ₒ R) Bool)
    (hcorrect : ∀ g : D → R, (∀ s, ¬ SearchFails ((A s).inputs g) (accept s) g) →
      evalWithAnswerFn (QueryImpl.ofFn g) program = true) :
    Pr[= false | (simulateQ randomOracle program).run' ∅]
      ≤ ∑ s, rejectRate (accept s) ^ cutoff s := by
  classical
  have h := evalSPMF_simulateQ_randomOracle_run'_empty_eq_uniformTable program
  rw [probOutput_congr rfl h, ← probEvent_eq_eq_probOutput,
    show (do let g ← ($ᵗ (D → R) : ProbComp (D → R))
             pure (evalWithAnswerFn (QueryImpl.ofFn g) program))
      = ($ᵗ (D → R) : ProbComp (D → R)) >>=
          pure ∘ fun g => evalWithAnswerFn (QueryImpl.ofFn g) program from rfl,
    probEvent_bind_pure_comp]
  refine (probEvent_mono fun g _ hg => ?_).trans
    ((probEvent_table_exists_le fun s g => SearchFails ((A s).inputs g) (accept s) g).trans
      (le_of_eq (Finset.sum_congr rfl fun s _ =>
        probEvent_table_adaptiveSearchFails (A s) (accept s))))
  by_contra hno
  push_neg at hno
  have := hcorrect g hno
  simp_all

end ShrincsGolfCandidate.BigRung.Grind
