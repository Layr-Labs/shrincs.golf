/-
MIX stream: the interface for the security proof of the frozen design A39-3312.

What the game-level proof gets (`mean_price_le`): for a signing tape of at most `2^40` rows, uniform over the
selections of admissible digests, the mean over the tape of its price

    price tau T = 2^128 · gate tau · coverage T,      coverage T = Pr over a uniform selection d [d covered by T]

is at most `35/36` at the frozen gate threshold (`tau ≤ 119,008`) and at most `31/32` for `tau ≤ 118,584`.
No numeric fact has to be reopened: the theorem takes the model (types and four cardinalities) and returns
the bound.

The model:
* a selection `d : Selection ι κ τ = ι × (τ → κ × Codeword child)` is what an admissible digest selects
  (`big/SPEC.md` section 6): a hypertree instance and, in each tree of the forest, a child and a codeword of the
  frozen child (7,3,32,31,5,16,25);
* a tape is a family `T : ρ → Selection ι κ τ` of selections (the rows the signer used);
* `d` is covered by `T` (`CoveredBy`) iff in every tree `t` the codeword of `d` is derivable (forward hashing)
  from the codewords that rows of `T` signed with the same child of the same tree of the same instance;
  derivability from a set of codewords is `DerivableFrom`, equal to `Cover.Derivable` on any list that
  enumerates the set (`derivableFrom_range`, `derivableFrom_list`), and monotone in the set
  (`DerivableFrom.mono`), so a history that is a sub-family of the tape is covered at most as much as the tape
  (`CoveredBy.of_comp`, `coverage_comp_le`, `price_comp_le`).

`mean_coverage_eq` is the modelling identity: the mean coverage over all tapes IS the binomial mixture
`expCov (cover child) (1/|κ|) |τ| (1/|ι|) |ρ|` (proved by counting in `Mix/Tape.lean`).

`price_le_of_model` is the numeric form for a proof that brings its own tape model: three hypotheses (law of the
load of an instance, independence across trees, law of the load of a child) and the same conclusion.
`Mix/InterfaceENNReal.lean` restates `mean_price_le` as an expected value in `ℝ≥0∞`.
-/
import Mathlib.Data.Set.List
import ShrincsGolfCandidate.BigRung.Mix.Tape
import ShrincsGolfCandidate.BigRung.Mix.Bound

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset Cover

/-! ### Derivability from a set of codewords -/

section Derivable

variable {P : Params}

/-- Derivability for one group from a set `A` of earlier codewords of the same child: `Cover.GroupDer` with
"some signature of the list" replaced by "some codeword of `A`". -/
def GroupDerFrom (A : Set (Codeword P)) (g : Fin P.k) : GroupWord P → Prop
  | .inl a' => (∃ w ∈ A, (w.1 g).isLeft) ∧
      ∀ i, ∃ w ∈ A, ∃ a, w.1 g = .inl a ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ)
  | .inr b' => (∃ w ∈ A, (w.1 g).isLeft) ∨ ∃ w ∈ A, ∃ b, w.1 g = .inr b ∧ (b' : ℕ) ≤ (b : ℕ)

/-- The target `c'` is derivable (forward hashing only) from the set `A` of codewords signed with the same
child. -/
def DerivableFrom (A : Set (Codeword P)) (c' : Codeword P) : Prop := ∀ g, GroupDerFrom A g (c'.1 g)

/-- On the set of values of a list of signatures this is the predicate of the cover certificate. -/
theorem derivableFrom_range {x : ℕ} (h : Fin x → Codeword P) (c' : Codeword P) :
    DerivableFrom (Set.range h) c' ↔ Derivable h c' := by
  rw [derivable_iff]
  refine forall_congr' fun g => ?_
  cases c'.1 g with
  | inl a' => simp only [GroupDerFrom, GroupDer, Set.exists_range_iff]
  | inr b' => simp only [GroupDerFrom, GroupDer, Set.exists_range_iff]

/-- The same for a history given as a list: derivable from the set of its entries iff derivable, in the sense of
the cover certificate, from the list itself. -/
theorem derivableFrom_list (l : List (Codeword P)) (c' : Codeword P) :
    DerivableFrom {w | w ∈ l} c' ↔ Derivable (fun i : Fin l.length => l.get i) c' := by
  rw [← derivableFrom_range, Set.range_list_get]

theorem GroupDerFrom.mono {A B : Set (Codeword P)} (hAB : A ⊆ B) {g : Fin P.k} {y : GroupWord P}
    (h : GroupDerFrom A g y) : GroupDerFrom B g y := by
  cases y with
  | inl a' =>
    exact ⟨h.1.imp fun w hw => ⟨hAB hw.1, hw.2⟩, fun i => (h.2 i).imp fun w hw => ⟨hAB hw.1, hw.2⟩⟩
  | inr b' =>
    exact h.imp (Exists.imp fun w hw => ⟨hAB hw.1, hw.2⟩) (Exists.imp fun w hw => ⟨hAB hw.1, hw.2⟩)

/-- More signatures derive more. -/
theorem DerivableFrom.mono {A B : Set (Codeword P)} (hAB : A ⊆ B) {c' : Codeword P}
    (h : DerivableFrom A c') : DerivableFrom B c' := fun g => (h g).mono hAB

/-- The pairs counted by the tape model are the pairs counted by the cover certificate. -/
theorem famCount_derivableFrom (P : Params) (x : ℕ) :
    famCount (DerivableFrom (P := P)) x = coverCount P x :=
  Nat.card_congr (Equiv.subtypeEquivRight fun p => derivableFrom_range p.1 p.2)

end Derivable

/-! ### The frozen forest -/

/-- What an admissible digest selects: a hypertree instance (`ι`) and, for each tree (`τ`) of the forest, a
child (`κ`) and a codeword of the frozen child. -/
abbrev Selection (ι κ τ : Type) : Type := ι × (τ → κ × Codeword C75.child)

section Frozen

variable {ι κ τ : Type}

/-- The codewords that rows of the tape `T` signed with child `c` of tree `t` of instance `i`. -/
def signedWith {ρ : Type} (T : ρ → Selection ι κ τ) (i : ι) (t : τ) (c : κ) : Set (Codeword C75.child) :=
  {w | ∃ r, (T r).1 = i ∧ ((T r).2 t).1 = c ∧ ((T r).2 t).2 = w}

/-- The selection `d` is covered by the tape `T`: in every tree its codeword is derivable from the codewords
signed with the child it selects. -/
def CoveredBy {ρ : Type} (T : ρ → Selection ι κ τ) (d : Selection ι κ τ) : Prop :=
  ∀ t, DerivableFrom (signedWith T d.1 t (d.2 t).1) (d.2 t).2

theorem coveredBy_iff {ρ : Type} (T : ρ → Selection ι κ τ) (d : Selection ι κ τ) :
    CoveredBy T d ↔ Covered DerivableFrom T d := by
  refine forall_congr' fun t => ?_
  have hs : signedWith T d.1 t (d.2 t).1
      = (fun r => ((T r).2 t).2) '' {r | (T r).1 = d.1 ∧ ((T r).2 t).1 = (d.2 t).1} := by
    ext w
    constructor
    · rintro ⟨r, h1, h2, rfl⟩
      exact ⟨r, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨r, h1, h2, rfl⟩
  rw [hs]

/-- Coverage is monotone in the tape: a selection covered by a sub-family (or any re-indexing) of the rows of
`T` is covered by `T`. -/
theorem CoveredBy.of_comp {ρ ρ' : Type} (f : ρ' → ρ) {T : ρ → Selection ι κ τ} {d : Selection ι κ τ}
    (h : CoveredBy (T ∘ f) d) : CoveredBy T d := by
  intro t
  refine (h t).mono ?_
  rintro w ⟨r, h1, h2, h3⟩
  exact ⟨f r, h1, h2, h3⟩

/-- Probability that a uniform selection is covered by the tape `T`. -/
noncomputable def coverage {ρ : Type} (T : ρ → Selection ι κ τ) : ℚ :=
  (Nat.card {d : Selection ι κ τ // CoveredBy T d} : ℚ) / (Nat.card (Selection ι κ τ) : ℚ)

/-- The price of the tape `T` in units of `2^-128` (`W_T` of `big/SECURITY.md` section 2): `2^128` times the
probability that a fresh digest is admissible (`gate tau`) and that its selection is covered by `T`. -/
noncomputable def price (tau : ℕ) {ρ : Type} (T : ρ → Selection ι κ τ) : ℚ :=
  2 ^ 128 * gate tau * coverage T

variable [Finite ι] [Finite κ] [Finite τ]

/-- A sub-family (or any re-indexing) of the rows of a tape has at most the coverage of the tape: the price of
the realised history is at most the price of the tape it was drawn from. -/
theorem coverage_comp_le {ρ ρ' : Type} (f : ρ' → ρ) (T : ρ → Selection ι κ τ) :
    coverage (T ∘ f) ≤ coverage T := by
  unfold coverage
  have h : Nat.card {d : Selection ι κ τ // CoveredBy (T ∘ f) d}
      ≤ Nat.card {d : Selection ι κ τ // CoveredBy T d} :=
    Nat.card_le_card_of_injective (fun d => ⟨d.1, CoveredBy.of_comp f d.2⟩) fun a b hab => by
      have hv := Subtype.ext_iff.mp hab
      exact Subtype.ext hv
  have h' : (Nat.card {d : Selection ι κ τ // CoveredBy (T ∘ f) d} : ℚ)
      ≤ (Nat.card {d : Selection ι κ τ // CoveredBy T d} : ℚ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)

theorem price_comp_le (tau : ℕ) {ρ ρ' : Type} (f : ρ' → ρ) (T : ρ → Selection ι κ τ) :
    price tau (T ∘ f) ≤ price tau T :=
  mul_le_mul_of_nonneg_left (coverage_comp_le f T) (mul_nonneg (by positivity) (gate_nonneg tau))

/-- **The modelling identity.**  The mean, over all tapes with rows indexed by `ρ`, of the coverage of the
tape is the binomial mixture of the cover law of the frozen child: the load of an instance is
Binomial(`|ρ|`, `1/|ι|`), the load of a child of an instance of load `L` is Binomial(`L`, `1/|κ|`),
independently in each of the `|τ|` trees. -/
theorem mean_coverage_eq {ρ : Type} [Finite ρ] [Nonempty ι] [Nonempty κ]
    [Fintype (ρ → Selection ι κ τ)] :
    (∑ T : ρ → Selection ι κ τ, coverage T) / (Fintype.card (ρ → Selection ι κ τ) : ℚ)
      = expCov (cover C75.child) (1 / (Nat.card κ : ℚ)) (Nat.card τ) (1 / (Nat.card ι : ℚ))
          (Nat.card ρ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have : Fintype τ := Fintype.ofFinite τ
  have : Fintype ρ := Fintype.ofFinite ρ
  have : Fintype (Codeword C75.child) := Fintype.ofFinite _
  have hK : 0 < Fintype.card (Codeword C75.child) := by
    rw [← Nat.card_eq_fintype_card, C75.card_C]
    norm_num
  have hsum : ∑ T : ρ → Selection ι κ τ, coverage T
      = (Nat.card {p : (ρ → Selection ι κ τ) × Selection ι κ τ //
            Covered DerivableFrom p.1 p.2} : ℚ) / (Nat.card (Selection ι κ τ) : ℚ) := by
    unfold coverage
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← card_subtype_prod_eq_sum fun (T : ρ → Selection ι κ τ) (d : Selection ι κ τ) => CoveredBy T d,
      Nat.card_congr (Equiv.subtypeEquivRight fun p : (ρ → Selection ι κ τ) × Selection ι κ τ =>
        coveredBy_iff p.1 p.2)]
  have hfrac := covered_fraction (DerivableFrom (P := C75.child)) (κ := κ) (τ := τ) (ι := ι) ρ
    Fintype.card_pos Fintype.card_pos hK
  rw [hsum, div_div, mul_comm (Nat.card (Selection ι κ τ) : ℚ),
    ← Nat.card_eq_fintype_card (α := ρ → Selection ι κ τ), hfrac]
  simp only [famCount_derivableFrom, ← Nat.card_eq_fintype_card]
  rfl

/-- The mean price of a tape is `2^128 · gate · (the mixture)`. -/
theorem mean_price_eq (tau : ℕ) {ρ : Type} [Finite ρ] [Nonempty ι] [Nonempty κ]
    [Fintype (ρ → Selection ι κ τ)] :
    (∑ T : ρ → Selection ι κ τ, price tau T) / (Fintype.card (ρ → Selection ι κ τ) : ℚ)
      = 2 ^ 128 * gate tau * expCov (cover C75.child) (1 / (Nat.card κ : ℚ)) (Nat.card τ)
          (1 / (Nat.card ι : ℚ)) (Nat.card ρ) := by
  unfold price
  rw [← Finset.mul_sum, mul_div_assoc, mean_coverage_eq]

/-- **Interface: the mean price of the signing tape.**

Hypotheses (the model): `2^39` hypertree instances, 128 children per tree, 4 trees, a tape of at most `2^40`
rows; the tape is uniform over all families of selections (the mean below is the plain average over all
tapes), and the gate threshold is at most the frozen `119,008`.

Conclusion: the mean of the price `2^128 · gate tau · coverage T` over the tape is at most `35/36`, i.e.
`E[W_T] ≤ 1 - 1/36` in units of `2^-128`. -/
theorem mean_price_le {ρ : Type} [Finite ρ] [Fintype (ρ → Selection ι κ τ)]
    (hι : Nat.card ι = 2 ^ 39) (hκ : Nat.card κ = 128) (hτ : Nat.card τ = 4)
    (hρ : Nat.card ρ ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauFrozen) :
    (∑ T : ρ → Selection ι κ τ, price tau T) / (Fintype.card (ρ → Selection ι κ τ) : ℚ)
      ≤ 35 / 36 := by
  have : Nonempty ι := (Nat.card_pos_iff.mp (by rw [hι]; positivity)).1
  have : Nonempty κ := (Nat.card_pos_iff.mp (by rw [hκ]; norm_num)).1
  rw [mean_price_eq, hι, hκ, hτ]
  have h := price_le_frozen (cover_nonneg C75.child) cover_le_cbar hρ
  have hg : 2 ^ 128 * gate tau ≤ 2 ^ 128 * gate tauFrozen :=
    mul_le_mul_of_nonneg_left (gate_mono htau) (by positivity)
  have hE := expCov_nonneg' (cover_nonneg C75.child) (Nat.card ρ)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right hg hE).trans h

/-- The same with `delta = 1/32`: for a gate threshold `tau ≤ 118,584` the mean price is at most `31/32`. -/
theorem mean_price_le_delta32 {ρ : Type} [Finite ρ] [Fintype (ρ → Selection ι κ τ)]
    (hι : Nat.card ι = 2 ^ 39) (hκ : Nat.card κ = 128) (hτ : Nat.card τ = 4)
    (hρ : Nat.card ρ ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauDelta32) :
    (∑ T : ρ → Selection ι κ τ, price tau T) / (Fintype.card (ρ → Selection ι κ τ) : ℚ)
      ≤ 31 / 32 := by
  have : Nonempty ι := (Nat.card_pos_iff.mp (by rw [hι]; positivity)).1
  have : Nonempty κ := (Nat.card_pos_iff.mp (by rw [hκ]; norm_num)).1
  rw [mean_price_eq, hι, hκ, hτ]
  have h := price_le_delta32 (cover_nonneg C75.child) cover_le_cbar hρ htau
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact h

end Frozen

/-! ### The numeric form of the interface -/

/-- **Interface, numeric form.**  For a proof that does not use the uniform tape model of this file: the
bound follows from three modelling facts about ONE instance under a tape of `n ≤ 2^40` rows,

* `h_load`: the instance receives `L` rows with probability `Bin(n, 2^-39; L)`;
* `h_indep`: given the load `L`, the coverage of the instance is at most the product over the 4 trees of the
  per-tree coverages (independence across trees);
* `h_tree`: given the load `L`, the coverage of one tree is at most `∑_x Bin(L, 1/128; x) cover(x)` (the child
  that a fresh digest selects was selected by Binomial(`L`, `1/128`) rows; `cover` is the cover law of the
  frozen child, `Cover.cover`);

and gives the mean price `2^128 · gate tau · ∑_L Pr[load = L] · E[coverage | load = L] ≤ 35/36`. -/
theorem price_le_of_model {n : ℕ} (hn : n ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauFrozen)
    (loadPr covGiven : ℕ → ℚ) (treeCov : Fin 4 → ℕ → ℚ)
    (h_load : ∀ L ≤ n, loadPr L = binomPMF (1 / 2 ^ 39) n L)
    (h_indep : ∀ L ≤ n, covGiven L ≤ ∏ t, treeCov t L)
    (h_tree : ∀ t, ∀ L ≤ n, 0 ≤ treeCov t L ∧
      treeCov t L ≤ ∑ x ∈ range (L + 1), binomPMF (1 / 128) L x * cover C75.child x) :
    2 ^ 128 * gate tau * ∑ L ∈ range (n + 1), loadPr L * covGiven L ≤ 35 / 36 := by
  have hp0 : (0 : ℚ) ≤ 1 / 2 ^ 39 := by positivity
  have hp1 : (1 : ℚ) / 2 ^ 39 ≤ 1 := by norm_num
  have hsum : ∑ L ∈ range (n + 1), loadPr L * covGiven L
      ≤ expCov (cover C75.child) (1 / 128) 4 (1 / 2 ^ 39) n := by
    unfold expCov binomExp
    refine Finset.sum_le_sum fun L hL => ?_
    have hLn : L ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
    rw [h_load L hLn]
    refine mul_le_mul_of_nonneg_left ((h_indep L hLn).trans ?_) (binomPMF_nonneg hp0 hp1 n L)
    calc ∏ t, treeCov t L
        ≤ ∏ _t : Fin 4, ∑ x ∈ range (L + 1), binomPMF (1 / 128) L x * cover C75.child x :=
          Finset.prod_le_prod (fun t _ => (h_tree t L hLn).1) fun t _ => (h_tree t L hLn).2
      _ = instCov (cover C75.child) (1 / 128) 4 L := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rfl
  have h := price_le_frozen (cover_nonneg C75.child) cover_le_cbar hn
  have hg : (0 : ℚ) ≤ 2 ^ 128 * gate tau := mul_nonneg (by positivity) (gate_nonneg tau)
  have hg2 : 2 ^ 128 * gate tau ≤ 2 ^ 128 * gate tauFrozen :=
    mul_le_mul_of_nonneg_left (gate_mono htau) (by positivity)
  have hE := expCov_nonneg' (cover_nonneg C75.child) n
  exact (mul_le_mul_of_nonneg_left hsum hg).trans ((mul_le_mul_of_nonneg_right hg2 hE).trans h)

end ShrincsGolfCandidate.BigRung.Mix
