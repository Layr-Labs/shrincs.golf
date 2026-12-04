import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable

/-! # Kill test K2 (A): completeness of a family of bounded retry searches

Abstract model. An oracle `D →ₒ R` on a finite domain. A finite family of searches indexed by
`S`; search `s` tries the inputs `inputs s 0, …, inputs s (cutoff - 1)` (pairwise distinct for one
search) and succeeds if some answer satisfies `accept`. Searches may share inputs (a search
used by many messages is the same index), and nothing is assumed about inputs of different
searches.

* `probEvent_table_searchFails`: for a uniform table, one search fails with probability exactly
  `(#rejecting answers / #answers) ^ cutoff`.
* `probEvent_table_someSearchFails_le`: union bound, `|S| * (1 - p) ^ cutoff`.
* `lazy_failure_le`: the contract-shaped statement. If a Boolean program returns `true` under
  every answer function for which every search succeeds, then its lazy-random-oracle run returns
  `false` with probability at most `|S| * (1 - p) ^ cutoff`. The lazy oracle is handled by VCVio's
  lazy = eager theorem (`evalSPMF_simulateQ_randomOracle_run'_empty_eq_uniformTable`). -/

open OracleComp OracleSpec ENNReal

namespace ShrincsGolfCandidate.BigRung.Grind

variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Nonempty R]
  [SampleableType R]

/-- A search with `cutoff` tries at the given inputs fails under the answer function `g`:
no try is accepted. -/
def SearchFails {cutoff : Nat} (inputs : Fin cutoff → D) (accept : R → Prop) (g : D → R) : Prop :=
  ∀ i, ¬ accept (g (inputs i))

/-- Rejection rate `1 - p` of one fresh answer. -/
noncomputable def rejectRate (accept : R → Prop) [DecidablePred accept] : ℝ≥0∞ :=
  ((Finset.univ.filter fun r => ¬ accept r).card : ℝ≥0∞) / Fintype.card R

omit [DecidableEq R] [Nonempty R] [SampleableType R] in
/-- Counting core: tables rejecting at `cutoff` distinct points. -/
theorem card_tables_rejecting {cutoff : Nat} (pts : Fin cutoff → D)
    (hinj : Function.Injective pts) (accept : R → Prop) [DecidablePred accept] :
    (Finset.univ.filter fun g : D → R => ∀ i, ¬ accept (g (pts i))).card
      = (Finset.univ.filter fun r => ¬ accept r).card ^ cutoff
        * Fintype.card R ^ (Fintype.card D - cutoff) := by
  classical
  set T : Finset D := Finset.univ.image pts with hT
  have hTc : T.card = cutoff := by
    rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hiff : ∀ g : D → R, (∀ i, ¬ accept (g (pts i))) ↔ ∀ t : {x // x ∈ T}, ¬ accept (g t) := by
    intro g; constructor
    · rintro h ⟨t, ht⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact h i
    · intro h i; exact h ⟨pts i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  rw [Finset.filter_congr (fun g _ => hiff g), ← Fintype.card_subtype]
  let e : {g : D → R // ∀ t : {x // x ∈ T}, ¬ accept (g t)} ≃
      ({x // x ∈ T} → {r // ¬ accept r}) × ({x // x ∉ T} → R) :=
    { toFun := fun g => (fun t => ⟨g.1 t, g.2 t⟩, fun t => g.1 t)
      invFun := fun pr => ⟨fun x => if h : x ∈ T then (pr.1 ⟨x, h⟩).1 else pr.2 ⟨x, h⟩,
        fun t => by simpa [t.2] using (pr.1 t).2⟩
      left_inv := fun g => by
        apply Subtype.ext; funext x; by_cases h : x ∈ T <;> simp [h]
      right_inv := fun pr => by
        rcases pr with ⟨f1, f2⟩
        refine Prod.ext ?_ ?_
        · funext t; apply Subtype.ext; simp [t.2]
        · funext t; simp [t.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_coe, hTc]

omit [DecidableEq R] in
/-- One search with `cutoff` distinct inputs fails, for a uniform table, with probability
exactly `rejectRate accept ^ cutoff`. -/
theorem probEvent_table_searchFails {cutoff : Nat} (inputs : Fin cutoff → D)
    (hinj : Function.Injective inputs) (accept : R → Prop) [DecidablePred accept] :
    Pr[fun g => SearchFails inputs accept g | ($ᵗ (D → R) : ProbComp (D → R))]
      = rejectRate accept ^ cutoff := by
  classical
  have hle : cutoff ≤ Fintype.card D := by
    simpa using Fintype.card_le_of_injective _ hinj
  unfold SearchFails
  rw [probEvent_uniformSample]
  rw [card_tables_rejecting inputs hinj accept, rejectRate, Fintype.card_fun]
  have hR : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp
  have hR' : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm, Nat.add_sub_cancel_left, pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow,
    ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hR) (pow_ne_top hR'), div_eq_mul_inv,
    div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

omit [DecidableEq R] [Nonempty R] in
/-- Union bound for a uniform table over any finite family of events. -/
theorem probEvent_table_exists_le {S : Type} [Fintype S] (E : S → (D → R) → Prop)
    [∀ s, DecidablePred (E s)] :
    Pr[fun g => ∃ s, E s g | ($ᵗ (D → R) : ProbComp (D → R))]
      ≤ ∑ s, Pr[fun g => E s g | ($ᵗ (D → R) : ProbComp (D → R))] := by
  classical
  rw [probEvent_uniformSample]
  simp_rw [probEvent_uniformSample]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  gcongr
  have hsub : (Finset.univ.filter fun g : D → R => ∃ s, E s g) ⊆
      Finset.univ.biUnion fun s => Finset.univ.filter fun g : D → R => E s g := by
    intro g hg
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **(A), abstract contract shape.** Searches indexed by a finite `S`; search `s` has its own
cutoff, acceptance predicate, and inputs (distinct within the search; searches may overlap or
coincide). A Boolean program over a finite random oracle that returns `true` for every answer
function under which every search succeeds (the functional refinement fact a machine proof must
supply) returns `false`, under the lazy random oracle started empty, with probability at most
`∑ s, (1 - p_s) ^ cutoff_s`. -/
theorem lazy_failure_le {S : Type} [Fintype S] {cutoff : S → Nat}
    (inputs : (s : S) → Fin (cutoff s) → D) (hinj : ∀ s, Function.Injective (inputs s))
    (accept : S → R → Prop) [∀ s, DecidablePred (accept s)]
    (program : OracleComp (D →ₒ R) Bool)
    (hcorrect : ∀ g : D → R, (∀ s, ¬ SearchFails (inputs s) (accept s) g) →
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
    ((probEvent_table_exists_le fun s g => SearchFails (inputs s) (accept s) g).trans
      (le_of_eq (Finset.sum_congr rfl fun s _ =>
        probEvent_table_searchFails (inputs s) (hinj s) (accept s))))
  by_contra hno
  push_neg at hno
  have := hcorrect g hno
  simp_all

end ShrincsGolfCandidate.BigRung.Grind
