/-
COVER stream: the mixture bound of `BigRung/Mix` on digests.

* `parse : AdmissibleDigest → Mix.Selection (Fin (2^39)) (Fin 128) (Fin FOREST_TREES)`: hypertree index, and per
  tree the child index and `UNRANK_CODEWORD` of the rank (SPEC-A's fields). Every fibre has
  `GATE_THRESHOLD * 2^9` elements (`parse_fiber_card`, from `Spec.select_fiber_card`).
* `Covered`, `price`, `AdmissibleDigest`, `meanPrice`: verbatim the definitions of `Skeleton/Coverage.lean`
  (this module does not import `Skeleton.Coverage`, so that the skeleton can import it).
* `covered_iff`: on a history of admissible digests, a digest is covered iff it is admissible and its parse is
  `Mix.CoveredBy` the parsed history; `price_eq`: the skeleton's price of the history is MIX's `price` of the
  parsed history at the gate `GATE_THRESHOLD`.
* **`meanPrice_le`**, **`price_mono`**: the skeleton's two statements, proved. The gate constant enters only through
  `GATE_THRESHOLD ≤ Mix.tauFrozen`.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.SecurityPlan
import ShrincsGolfCandidate.BigRung.Spec.Digest
import ShrincsGolfCandidate.BigRung.Mix.Audit

namespace ShrincsGolfCandidate.BigRung.Sec.Cover

open ShrincsGolf ENNReal Finset
open ShrincsGolfCandidate.BigRung (Cover.Params Cover.Codeword Cover.Derivable Cover.cover)
open ShrincsGolfCandidate.BigRung.Spec hiding unrankCodeword Selection
open ShrincsGolfCandidate.BigRung.Skeleton (priceSlack)

/-! ### The skeleton's definitions (verbatim `Skeleton/Coverage.lean`) -/

/-- `UNRANK_CODEWORD`, `none` at or above `|C|`. -/
def unrankCodeword (ρ : ℕ) : Option (Cover.Codeword child) :=
  if h : ρ < CODEWORDS then some (Spec.unrankCodeword ⟨ρ, h⟩) else none

/-- The codeword a digest selects for tree `t`. -/
noncomputable def digestCodeword (d : BitVec 256) (t : Fin FOREST_TREES) : Option (Cover.Codeword child) :=
  unrankCodeword (digestRank d t)

/-- The digests of a history that selected, in tree `t`, the same child of the same instance as `d`. -/
def sameChild (hist : List (BitVec 256)) (d : BitVec 256) (t : Fin FOREST_TREES) : List (BitVec 256) :=
  hist.filter fun e => digestIndex e = digestIndex d ∧ digestChild e t = digestChild d t

/-- `d` is covered by the history (the skeleton's `Covered`). -/
def Covered (hist : List (BitVec 256)) (d : BitVec 256) : Prop :=
  Admissible d ∧ ∀ t : Fin FOREST_TREES,
    ∃ (target : Cover.Codeword child) (signed : List (Cover.Codeword child)),
      digestCodeword d t = some target ∧
      (sameChild hist d t).map (fun e => digestCodeword e t) = signed.map some ∧
      Cover.Derivable (fun j : Fin signed.length => signed.get j) target

open Classical in
/-- `W(h)` (the skeleton's `price`). -/
noncomputable def price (hist : List (BitVec 256)) : ℝ≥0∞ :=
  2 ^ 128 * ((Finset.univ.filter fun d : BitVec 256 => Covered hist d).card : ℝ≥0∞) / 2 ^ 256

/-- The admissible digests. -/
abbrev AdmissibleDigest : Type := {d : BitVec 256 // Admissible d}

/-- The mean of the price over tapes of `n` independent uniform admissible digests. -/
noncomputable def meanPrice (n : ℕ) : ℝ≥0∞ :=
  (∑ rows : Fin n → AdmissibleDigest, price (List.ofFn fun i => (rows i).1)) /
    (Fintype.card AdmissibleDigest : ℝ≥0∞) ^ n

/-! ### Digests to selections -/

/-- The selections of MIX's model at the frozen forest. -/
abbrev Sel : Type := Mix.Selection (Fin (2 ^ 39)) (Fin 128) (Fin FOREST_TREES)

theorem digestChild_lt (d : BitVec 256) (t : Fin FOREST_TREES) : digestChild d t < 128 := by
  unfold digestChild
  exact lt_of_lt_of_eq (BitVec.isLt _) (by decide)

/-- The child index of tree `t` as an element of `Fin 128`. -/
def childFin (d : BitVec 256) (t : Fin FOREST_TREES) : Fin 128 := ⟨digestChild d t, digestChild_lt d t⟩

/-- **What an admissible digest selects**: the hypertree index, and per tree the child index and the codeword
`UNRANK_CODEWORD(rho_t)`. -/
noncomputable def parse (d : AdmissibleDigest) : Sel :=
  ((digestIndex d.1).toFin, fun t => (childFin d.1 t, Spec.unrankCodeword ⟨digestRank d.1 t, d.2.2 t⟩))

/-- `BitVec n ≃ Fin (2^n)`. -/
def bvFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun a := a.toFin
  invFun a := BitVec.ofFin a
  left_inv _ := rfl
  right_inv _ := rfl

/-- SPEC-A's selection type and MIX's are the same up to `BitVec n ≃ Fin (2^n)`. -/
def selConv : Spec.Selection ≃ Sel :=
  Equiv.prodCongr (bvFin 39)
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (bvFin 7) (Equiv.refl _)))

theorem parse_eq (d : AdmissibleDigest) : parse d = selConv (select d) := rfl

/-- **Uniform parse** (cardinal form). -/
theorem parse_fiber_natCard (s : Sel) : Nat.card {d // parse d = s} = GATE_THRESHOLD * 2 ^ 9 := by
  rw [← select_fiber_card (selConv.symm s)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => by rw [parse_eq, Equiv.eq_symm_apply])

open Classical in
/-- **Uniform parse.** Every selection is the parse of exactly `GATE_THRESHOLD * 2^9` admissible digests. -/
theorem parse_fiber_card (s : Sel) : #{d | parse d = s} = GATE_THRESHOLD * 2 ^ 9 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← select_fiber_card (selConv.symm s)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun d => by rw [parse_eq, Equiv.eq_symm_apply])

theorem card_sel : Nat.card Sel = 2 ^ 39 * (2 ^ 7 * CODEWORDS) ^ FOREST_TREES := by
  rw [← Nat.card_congr selConv, card_selection]

/-! ### Covered digests on an admissible history -/

/-- The codewords that the history signed with the child `d` selects in tree `t`. -/
def signedSet (hist : List (BitVec 256)) (d : BitVec 256) (t : Fin FOREST_TREES) :
    Set (Cover.Codeword child) :=
  {w | some w ∈ (sameChild hist d t).map (fun e => digestCodeword e t)}

theorem digestCodeword_adm {e : BitVec 256} (he : Admissible e) (t : Fin FOREST_TREES) :
    digestCodeword e t = some (Spec.unrankCodeword ⟨digestRank e t, he.2 t⟩) := by
  unfold digestCodeword unrankCodeword
  rw [dif_pos (he.2 t)]

theorem exists_map_some {α : Type} (L : List (Option α)) (h : ∀ o ∈ L, o.isSome) :
    ∃ s : List α, L = s.map some := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons o L ih =>
    obtain ⟨s, hs⟩ := ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp (h o List.mem_cons_self)
    exact ⟨a :: s, by simp [hs]⟩

/-- **Covered, on a history of admissible digests**: admissible, and in every tree the selected codeword is
derivable (MIX's `DerivableFrom`) from the set of codewords signed with the selected child. -/
theorem covered_iff {hist : List (BitVec 256)} {d : BitVec 256} (hadm : ∀ e ∈ hist, Admissible e) :
    Covered hist d ↔ ∃ hd : Admissible d, ∀ t,
      Mix.DerivableFrom (signedSet hist d t) (Spec.unrankCodeword ⟨digestRank d t, hd.2 t⟩) := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun t => ?_⟩
    obtain ⟨target, signed, h1, h2, h3⟩ := h t
    rw [digestCodeword_adm hd, Option.some_inj] at h1
    rw [h1]
    have hs : signedSet hist d t = {w | w ∈ signed} := by
      ext w
      simp only [signedSet, h2, List.mem_map, Option.some_inj, exists_eq_right]
    rw [hs]
    exact (Mix.derivableFrom_list signed target).mpr h3
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun t => ?_⟩
    obtain ⟨signed, hs⟩ := exists_map_some ((sameChild hist d t).map fun e => digestCodeword e t) (by
      intro o ho
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
      rw [digestCodeword_adm (hadm e (List.mem_of_mem_filter he))]
      rfl)
    refine ⟨_, signed, digestCodeword_adm hd t, hs, ?_⟩
    have hs' : signedSet hist d t = {w | w ∈ signed} := by
      ext w
      simp only [signedSet, hs, List.mem_map, Option.some_inj, exists_eq_right]
    exact (Mix.derivableFrom_list signed _).mp (hs' ▸ h t)

theorem signedSet_mono {hist hist' : List (BitVec 256)} (h : hist.Sublist hist') (d : BitVec 256)
    (t : Fin FOREST_TREES) : signedSet hist d t ⊆ signedSet hist' d t :=
  fun _ hw => ((h.filter _).map _).subset hw

open Classical in
/-- **Coverage is monotone in the history** (the skeleton's `price_mono`, with INT's hypothesis `hadm`). -/
theorem price_mono {hist hist' : List (BitVec 256)} (h : hist.Sublist hist')
    (hadm : ∀ e ∈ hist', Admissible e) : price hist ≤ price hist' := by
  have hadm0 : ∀ e ∈ hist, Admissible e := fun e he => hadm e (h.subset he)
  have hcard : (univ.filter fun d => Covered hist d).card
      ≤ (univ.filter fun d => Covered hist' d).card := by
    refine Finset.card_le_card fun d hd => ?_
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    obtain ⟨hd, hD⟩ := (covered_iff hadm0).mp hd
    exact (covered_iff hadm).mpr ⟨hd, fun t => (hD t).mono (signedSet_mono h d t)⟩
  unfold price
  gcongr

/-! ### The price of a parsed history is MIX's price -/

theorem signedSet_ofFn {n : ℕ} (rows : Fin n → AdmissibleDigest) (d : BitVec 256) (t : Fin FOREST_TREES) :
    signedSet (List.ofFn fun i => (rows i).1) d t
      = Mix.signedWith (fun i => parse (rows i)) (digestIndex d).toFin t (childFin d t) := by
  ext w
  simp only [signedSet, Mix.signedWith, sameChild, List.mem_map, List.mem_filter,
    List.mem_ofFn, parse, childFin]
  constructor
  · rintro ⟨e, ⟨⟨r, rfl⟩, hc⟩, hw⟩
    simp only [decide_eq_true_eq] at hc
    refine ⟨r, by rw [hc.1], Fin.ext hc.2, ?_⟩
    rw [digestCodeword_adm (rows r).2] at hw
    exact Option.some_inj.mp hw
  · rintro ⟨r, h1, h2, h3⟩
    refine ⟨(rows r).1, ⟨⟨r, rfl⟩, ?_⟩, ?_⟩
    · simp only [decide_eq_true_eq]
      exact ⟨BitVec.toFin_inj.mp h1, Fin.ext_iff.mp h2⟩
    · rw [digestCodeword_adm (rows r).2, h3]

theorem covered_ofFn_iff {n : ℕ} (rows : Fin n → AdmissibleDigest) (d : BitVec 256) :
    Covered (List.ofFn fun i => (rows i).1) d ↔
      ∃ hd : Admissible d, Mix.CoveredBy (fun i => parse (rows i)) (parse ⟨d, hd⟩) := by
  rw [covered_iff (fun e he => by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp he
    exact (rows r).2)]
  refine exists_congr fun hd => forall_congr' fun t => ?_
  rw [signedSet_ofFn]
  rfl

open Classical in
theorem card_pullback {D S : Type} [Fintype D] [Fintype S] (f : D → S) (m : ℕ)
    (hm : ∀ s, Nat.card {d // f d = s} = m) (P : S → Prop) :
    Nat.card {d // P (f d)} = m * Nat.card {s // P s} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := f) (t := univ.filter P) (fun d hd => by simpa using hd)]
  rw [Finset.sum_congr rfl fun s hs => ?_, sum_const, smul_eq_mul, mul_comm]
  rw [filter_filter, filter_congr (q := fun d => f d = s) fun d _ =>
    ⟨And.right, fun h => ⟨h ▸ (mem_filter.mp hs).2, h⟩⟩, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact hm s

open Classical in
/-- The number of digests covered by a parsed history: `GATE_THRESHOLD * 2^9` per covered selection. -/
theorem card_covered_ofFn {n : ℕ} (rows : Fin n → AdmissibleDigest) :
    (univ.filter fun d => Covered (List.ofFn fun i => (rows i).1) d).card
      = GATE_THRESHOLD * 2 ^ 9 * Nat.card {s : Sel // Mix.CoveredBy (fun i => parse (rows i)) s} := by
  have hp := card_pullback parse _ parse_fiber_natCard (Mix.CoveredBy (fun i => parse (rows i)))
  rw [← hp]
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, ((covered_ofFn_iff rows x.1).mp x.2).1⟩,
        ((covered_ofFn_iff rows x.1).mp x.2).2⟩
      invFun := fun y => ⟨y.1.1, (covered_ofFn_iff rows y.1.1).mpr ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The skeleton's price of a history of admissible digests is MIX's price of its parse**, at the gate
`GATE_THRESHOLD`. -/
theorem price_eq {n : ℕ} (rows : Fin n → AdmissibleDigest) :
    price (List.ofFn fun i => (rows i).1)
      = ENNReal.ofReal ((Mix.price GATE_THRESHOLD (fun i => parse (rows i)) : ℚ) : ℝ) := by
  classical
  have hc := card_covered_ofFn rows
  obtain ⟨C, hC⟩ : ∃ C, C = Nat.card {s : Sel // Mix.CoveredBy (fun i => parse (rows i)) s} := ⟨_, rfl⟩
  rw [← hC] at hc
  have hr : ((Mix.price GATE_THRESHOLD (fun i => parse (rows i)) : ℚ) : ℝ)
      = 2 ^ 128 * ((GATE_THRESHOLD * 2 ^ 9 * C : ℕ) : ℝ) / 2 ^ 256 := by
    unfold Mix.price Mix.coverage Mix.gate
    rw [card_sel, ← hC]
    simp only [Mix.cardC, CODEWORDS, FOREST_TREES]
    push_cast
    field_simp
    ring
  unfold price
  rw [hr, hc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-! ### The mean price of the tape -/

/-- The gate constant enters only here. -/
theorem gate_le_tauFrozen : GATE_THRESHOLD ≤ Mix.tauFrozen := by decide

/-- The mean over tapes of `n ≤ 2^40` uniform admissible digests of MIX's price of the parsed tape, in `ℚ`. -/
theorem mean_parsed_price_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    (∑ rows : Fin n → AdmissibleDigest, Mix.price GATE_THRESHOLD (fun i => parse (rows i)))
      / (Fintype.card (Fin n → AdmissibleDigest) : ℚ) ≤ 35 / 36 := by
  classical
  rw [Mix.mean_comp_of_card_fiber parse _ parse_fiber_card (by norm_num [GATE_THRESHOLD])
    (fun T => Mix.price GATE_THRESHOLD T)]
  exact Mix.mean_price_le (by simp) (by simp) (by simp [FOREST_TREES]) (by simpa using hn)
    gate_le_tauFrozen

theorem ofReal_le_one_sub_priceSlack {x : ℝ} (hx : x ≤ 35 / 36) : ENNReal.ofReal x ≤ 1 - priceSlack := by
  have h36 : ENNReal.ofReal (35 / 36) = 1 - (36 : ℝ≥0∞)⁻¹ := by
    rw [show (35 : ℝ) / 36 = 1 - 36⁻¹ by norm_num, ENNReal.ofReal_sub 1 (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [h36]
  exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr (by norm_num)) 1

/-- **Mean price of the tape**, for any tape length `n ≤ 2^40`. -/
theorem meanPrice_le_of_le {n : ℕ} (hn : n ≤ 2 ^ 40) : meanPrice n ≤ 1 - priceSlack := by
  have hq := mean_parsed_price_le hn
  have hR : (∑ rows : Fin n → AdmissibleDigest,
        ((Mix.price GATE_THRESHOLD (fun i => parse (rows i)) : ℚ) : ℝ))
      / (Fintype.card (Fin n → AdmissibleDigest) : ℝ) ≤ 35 / 36 := by
    have := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at this
    exact this
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → AdmissibleDigest) : ℝ) := by
    have hA : 0 < Fintype.card AdmissibleDigest := by
      rw [← Nat.card_eq_fintype_card, card_admissible]
      norm_num [CODEWORDS, GATE_THRESHOLD, FOREST_TREES]
    have : 0 < Fintype.card (Fin n → AdmissibleDigest) := by
      rw [Fintype.card_fun]
      exact pow_pos hA _
    exact_mod_cast this
  unfold meanPrice
  simp_rw [price_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun rows _ => by exact_mod_cast Mix.price_nonneg _ _,
    show (Fintype.card AdmissibleDigest : ℝ≥0∞) ^ n
        = ((Fintype.card (Fin n → AdmissibleDigest) : ℕ) : ℝ≥0∞)
      from by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow],
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hpos]
  exact ofReal_le_one_sub_priceSlack hR

/-- **The skeleton's `meanPrice_le`.** -/
theorem meanPrice_le : meanPrice (2 ^ 40) ≤ 1 - priceSlack :=
  meanPrice_le_of_le le_rfl

end ShrincsGolfCandidate.BigRung.Sec.Cover

#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.meanPrice_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.price_mono
#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.price_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.Cover.parse_fiber_card
