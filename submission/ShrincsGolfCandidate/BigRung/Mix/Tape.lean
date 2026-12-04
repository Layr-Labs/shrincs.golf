/-
MIX stream: the uniform tape model.  Why the expected coverage is the binomial mixture.

Setting (all types finite):
* `ι` hypertree instances, `τ` trees of a forest, `κ` children of a tree, `K` codewords of a child;
* a digest selects `(i, y)`: an instance `i : ι` and, for every tree `t`, a child and a codeword `y t : κ × K`;
* a tape is a family `T : ρ → ι × (τ → κ × K)` of digests, indexed by any finite type `ρ` of rows;
* `der A c` says that the codeword `c` is derivable from the SET `A` of codewords signed earlier with the same
  child (any predicate; for HG-WOTS it is `Cover.Derivable`, which depends on the earlier signatures only through
  maxima and existence, hence only through their set: `Mix/Interface.lean`);
* a digest `d` is covered by `T` iff for every tree `t` its codeword is derivable from the codewords of the rows
  of `T` that selected the same instance and, in tree `t`, the same child.

`card_covered` counts the pairs (tape, digest) with the digest covered, exactly, for every `der`:

    |ι| · ∑_L C(N,L) (|ι|-1)^(N-L) |Y|^(N-L) (|κ| ∑_x C(L,x) (|κ|-1)^(L-x) |K|^(L-x) famCount x)^|τ|

with `N = |ρ|`, `Y = τ → κ × K` and `famCount x` the number of pairs (family of `x` codewords, derivable
target).  `covered_fraction` divides by the number of pairs: the probability that a uniform digest is covered by
a uniform tape is `expCov c (1/|κ|) |τ| (1/|ι|) N` with `c x = famCount x / |K|^(x+1)`: the load of the digest's
instance is Binomial(N, 1/|ι|), and given the load `L` the number of rows that selected the digest's child is
Binomial(L, 1/|κ|) in each tree, independently across the trees.  Nothing here is numeric.

`mean_comp_of_card_fiber` (uniform pushforward) is the tool for a tape whose rows are richer objects than
selections (admissible 256-bit digests): if the parsing map has fibres of one positive size, the mean over
tapes of digests of a function of the parsed tape is the mean over tapes of selections.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Prod
import ShrincsGolfCandidate.BigRung.Mix.Mixture

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-! ### Counting tools -/

section Tools

/-- A condition on the first component leaves the second free. -/
theorem card_subtype_fst {A B : Type} (P : A → Prop) :
    Nat.card {p : A × B // P p.1} = Nat.card {a // P a} * Nat.card B := by
  rw [← Nat.card_prod]
  exact Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd

/-- Counting pairs by their first component. -/
theorem card_subtype_prod_eq_sum {A B : Type} [Fintype A] [Finite B] (Q : A → B → Prop) :
    Nat.card {p : A × B // Q p.1 p.2} = ∑ a : A, Nat.card {b : B // Q a b} := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype Q), Nat.card_sigma]

variable {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- Functions `σ → κ` whose fibre over `a` is exactly `S`: free outside `S`, among the other values. -/
theorem card_fiber_eq (a : κ) (S : Finset σ) :
    #{f : σ → κ | (univ.filter fun r => f r = a) = S}
      = (Fintype.card κ - 1) ^ (Fintype.card σ - #S) := by
  have h : ({f : σ → κ | (univ.filter fun r => f r = a) = S} : Finset (σ → κ))
      = Fintype.piFinset fun r => if r ∈ S then {a} else univ.erase a := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl r
      by_cases h : f r = a <;> simp [h]
    · intro h
      ext r
      have := h r
      by_cases hr : r ∈ S <;> simp [hr] at this <;> simp [hr, this]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_erase_of_mem (mem_univ a),
    Finset.card_univ]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_not,
    Finset.filter_univ_mem, Finset.card_univ_sdiff]

/-- **Marking lemma.**  Summing a function of the size of the fibre over `a` over all functions `σ → κ`:
the fibre has `x` elements for `C(|σ|, x) (|κ| - 1)^(|σ| - x)` functions. -/
theorem sum_marking (a : κ) (F : ℕ → ℕ) :
    ∑ f : σ → κ, F #(univ.filter fun r => f r = a)
      = ∑ x ∈ range (Fintype.card σ + 1),
          (Fintype.card σ).choose x * ((Fintype.card κ - 1) ^ (Fintype.card σ - x) * F x) := by
  rw [← Finset.sum_fiberwise (univ : Finset (σ → κ)) (fun f => univ.filter fun r => f r = a)
    (fun f => F #(univ.filter fun r => f r = a))]
  have h1 : ∀ S : Finset σ,
      ∑ f ∈ (univ : Finset (σ → κ)) with (univ.filter fun r => f r = a) = S,
          F #(univ.filter fun r => f r = a)
        = (Fintype.card κ - 1) ^ (Fintype.card σ - #S) * F #S := by
    intro S
    rw [Finset.sum_congr rfl (g := fun _ => F #S) fun f hf => by rw [(mem_filter.mp hf).2],
      Finset.sum_const, card_fiber_eq, nsmul_eq_mul, Nat.cast_id]
  rw [Finset.sum_congr rfl fun S _ => h1 S]
  have h2 := Finset.sum_powerset_apply_card (α := ℕ)
    (fun m => (Fintype.card κ - 1) ^ (Fintype.card σ - m) * F m) (x := (univ : Finset σ))
  rw [Finset.powerset_univ, Finset.card_univ] at h2
  rw [h2]
  simp only [nsmul_eq_mul, Nat.cast_id]

end Tools

/-! ### Uniform pushforward -/

section Pushforward

variable {D S ρ : Type} [Fintype D] [Fintype S] [DecidableEq S] [Fintype ρ] [DecidableEq ρ]

/-- If every fibre of `parse : D → S` has `m` elements, a sum over all families `ρ → D` of a function of the
parsed family counts every family `ρ → S` exactly `m^|ρ|` times. -/
theorem sum_comp_of_card_fiber (parse : D → S) (m : ℕ) (hm : ∀ s, #{d | parse d = s} = m)
    (F : (ρ → S) → ℚ) :
    ∑ rows : ρ → D, F (fun r => parse (rows r)) = (m : ℚ) ^ Fintype.card ρ * ∑ T : ρ → S, F T := by
  rw [← Finset.sum_fiberwise (univ : Finset (ρ → D)) (fun rows r => parse (rows r))
    (fun rows => F fun r => parse (rows r)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hfib : ({rows : ρ → D | (fun r => parse (rows r)) = T} : Finset (ρ → D))
      = Fintype.piFinset fun r => univ.filter fun d => parse d = T r := by
    ext rows
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact funext_iff
  rw [Finset.sum_congr rfl (g := fun _ => F T) fun rows hr => by rw [(mem_filter.mp hr).2],
    Finset.sum_const, hfib, Fintype.card_piFinset, Finset.prod_congr rfl fun r _ => hm (T r),
    Finset.prod_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]

/-- **Uniform pushforward.**  If every fibre of `parse : D → S` has the same positive size (a uniform element of
`D` parses to a uniform element of `S`), the mean over all families `ρ → D` of a function of the parsed family
is its mean over all families `ρ → S`.  With `D` the admissible digests, `S` the selections and `F` the price,
this turns the mean over tapes of digests into the mean over tapes of selections. -/
theorem mean_comp_of_card_fiber (parse : D → S) (m : ℕ) (hm : ∀ s, #{d | parse d = s} = m)
    (hpos : 0 < m) (F : (ρ → S) → ℚ) :
    (∑ rows : ρ → D, F (fun r => parse (rows r))) / (Fintype.card (ρ → D) : ℚ)
      = (∑ T : ρ → S, F T) / (Fintype.card (ρ → S) : ℚ) := by
  have hD : Fintype.card D = Fintype.card S * m := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := parse) (s := univ) (t := univ)
      fun _ _ => mem_coe.mpr (mem_univ _), Finset.sum_congr rfl fun s _ => hm s, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hm' : (m : ℚ) ^ Fintype.card ρ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos.ne')
  rw [sum_comp_of_card_fiber parse m hm F, Fintype.card_fun, Fintype.card_fun, hD]
  push_cast
  rw [mul_pow, mul_comm ((Fintype.card S : ℚ) ^ Fintype.card ρ), mul_div_mul_left _ _ hm']

end Pushforward

/-! ### Families of codewords -/

section Family

variable {K : Type} (der : Set K → K → Prop)

/-- Number of pairs (family of `x` codewords, target codeword) with the target derivable from the set of the
family.  For `der = ` HG-WOTS derivability this is `Cover.coverCount`. -/
noncomputable def famCount (x : ℕ) : ℕ := Nat.card {p : (Fin x → K) × K // der (Set.range p.1) p.2}

/-- The count does not depend on how the family is indexed. -/
theorem card_fam (σ : Type) [Fintype σ] :
    Nat.card {p : (σ → K) × K // der (Set.range p.1) p.2} = famCount der (Fintype.card σ) := by
  unfold famCount
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.prodCongr (Equiv.arrowCongr (Fintype.equivFin σ) (Equiv.refl K)) (Equiv.refl K)) ?_)
  rintro ⟨h, c⟩
  have e : Set.range (fun x => h ((Fintype.equivFin σ).symm x)) = Set.range h :=
    (Fintype.equivFin σ).symm.surjective.range_comp h
  show der (Set.range h) c ↔ der (Set.range (fun x => h ((Fintype.equivFin σ).symm x))) c
  rw [e]

/-- Families indexed by `ρ` of which only the rows satisfying `sel` count: the other rows are free. -/
theorem card_fam_image [Fintype K] {ρ : Type} [Fintype ρ] (sel : ρ → Prop) [DecidablePred sel] :
    Nat.card {p : (ρ → K) × K // der (p.1 '' {r | sel r}) p.2}
      = Fintype.card K ^ Fintype.card {r // ¬sel r} * famCount der (Fintype.card {r // sel r}) := by
  let e : (ρ → K) × K ≃ (({r // sel r} → K) × K) × ({r // ¬sel r} → K) :=
    ((Equiv.piEquivPiSubtypeProd sel fun _ => K).prodCongr (Equiv.refl K)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have hcongr : Nat.card {p : (ρ → K) × K // der (p.1 '' {r | sel r}) p.2}
      = Nat.card {q : (({r // sel r} → K) × K) × ({r // ¬sel r} → K) //
          der (Set.range q.1.1) q.1.2} := by
    refine Nat.card_congr (Equiv.subtypeEquiv e ?_)
    rintro ⟨h, c⟩
    have hs : h '' {r | sel r} = Set.range (fun r : {r // sel r} => h r.1) := by
      ext w
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r, hr⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r.1, r.2, rfl⟩
    show der (h '' {r | sel r}) c ↔ der (Set.range (fun r : {r // sel r} => h r.1)) c
    rw [hs]
  rw [hcongr, card_subtype_fst fun u : ({r // sel r} → K) × K => der (Set.range u.1) u.2, card_fam,
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]

/-! ### One tree, a forest, the instances -/

/-- Pairs (rows of one tree of one instance, digest part for that tree) with the digest's codeword covered,
as a function of the number `L` of rows: `nκ ∑_x C(L,x) (nκ-1)^(L-x) nK^(L-x) cnt x`. -/
def treeCount (nκ nK : ℕ) (cnt : ℕ → ℕ) (L : ℕ) : ℕ :=
  nκ * ∑ x ∈ range (L + 1), L.choose x * ((nκ - 1) ^ (L - x) * (nK ^ (L - x) * cnt x))

variable [Fintype K] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- One tree of one instance: the rows `σ` each select a child and a codeword, the digest too. -/
theorem card_tree (σ : Type) [Fintype σ] [DecidableEq σ] :
    Nat.card {p : (σ → κ × K) × (κ × K) //
        der ((fun r => (p.1 r).2) '' {r | (p.1 r).1 = p.2.1}) p.2.2}
      = treeCount (Fintype.card κ) (Fintype.card K) (famCount der) (Fintype.card σ) := by
  let e : (σ → κ × K) × (κ × K) ≃ ((σ → κ) × κ) × ((σ → K) × K) :=
    ((Equiv.arrowProdEquivProdArrow σ (fun _ => κ) fun _ => K).prodCongr (Equiv.refl _)).trans
      (Equiv.prodProdProdComm _ _ _ _)
  have hcongr : Nat.card {p : (σ → κ × K) × (κ × K) //
        der ((fun r => (p.1 r).2) '' {r | (p.1 r).1 = p.2.1}) p.2.2}
      = Nat.card {x : ((σ → κ) × κ) × ((σ → K) × K) //
          der (x.2.1 '' {r | x.1.1 r = x.1.2}) x.2.2} :=
    Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
  rw [hcongr, card_subtype_prod_eq_sum fun (a : (σ → κ) × κ) (b : (σ → K) × K) =>
    der (b.1 '' {r | a.1 r = a.2}) b.2]
  let G : ℕ → ℕ := fun x => Fintype.card K ^ (Fintype.card σ - x) * famCount der x
  have hterm : ∀ a : (σ → κ) × κ,
      Nat.card {b : (σ → K) × K // der (b.1 '' {r | a.1 r = a.2}) b.2}
        = G #(univ.filter fun r => a.1 r = a.2) := by
    intro a
    rw [card_fam_image der fun r => a.1 r = a.2, Fintype.card_subtype_compl, Fintype.card_subtype]
  have hsum : ∑ a : (σ → κ) × κ, G #(univ.filter fun r => a.1 r = a.2)
      = ∑ c : κ, ∑ f : σ → κ, G #(univ.filter fun r => f r = c) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => hterm a, hsum,
    Finset.sum_congr rfl fun c _ => sum_marking c G, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  rfl

variable {τ : Type} [Fintype τ]

/-- A forest of one instance: independent trees. -/
theorem card_forest (σ : Type) [Fintype σ] [DecidableEq σ] :
    Nat.card {p : (σ → τ → κ × K) × (τ → κ × K) //
        ∀ t, der ((fun r => (p.1 r t).2) '' {r | (p.1 r t).1 = (p.2 t).1}) (p.2 t).2}
      = treeCount (Fintype.card κ) (Fintype.card K) (famCount der) (Fintype.card σ)
          ^ Fintype.card τ := by
  let e : (σ → τ → κ × K) × (τ → κ × K) ≃ (τ → (σ → κ × K) × (κ × K)) :=
    ((Equiv.piComm fun (_ : σ) (_ : τ) => κ × K).prodCongr (Equiv.refl _)).trans
      (Equiv.arrowProdEquivProdArrow τ (fun _ => σ → κ × K) fun _ => κ × K).symm
  have hcongr : Nat.card {p : (σ → τ → κ × K) × (τ → κ × K) //
        ∀ t, der ((fun r => (p.1 r t).2) '' {r | (p.1 r t).1 = (p.2 t).1}) (p.2 t).2}
      = Nat.card {f : τ → (σ → κ × K) × (κ × K) //
          ∀ t, der ((fun r => ((f t).1 r).2) '' {r | ((f t).1 r).1 = (f t).2.1}) (f t).2.2} :=
    Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
  rw [hcongr, Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun (_ : τ) (u : (σ → κ × K) × (κ × K)) =>
      der ((fun r => (u.1 r).2) '' {r | (u.1 r).1 = u.2.1}) u.2.2)),
    Nat.card_pi, Finset.prod_congr rfl fun t _ => card_tree der σ, Finset.prod_const, Finset.card_univ]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Covered.**  The digest `d = (i, y)` is covered by the tape `T`: for every tree `t`, the codeword `(y t).2`
is derivable from the set of codewords that the rows of `T` landing in instance `i` signed with the child
`(y t).1` of tree `t`. -/
def Covered {ρ : Type} (T : ρ → ι × (τ → κ × K)) (d : ι × (τ → κ × K)) : Prop :=
  ∀ t, der ((fun r => ((T r).2 t).2) '' {r | (T r).1 = d.1 ∧ ((T r).2 t).1 = (d.2 t).1}) (d.2 t).2

/-- Number of pairs (tape of `N` rows, digest) with the digest covered. -/
def coveredCount (nι nκ nK nτ : ℕ) (cnt : ℕ → ℕ) (N : ℕ) : ℕ :=
  nι * ∑ L ∈ range (N + 1), N.choose L *
    ((nι - 1) ^ (N - L) * (((nκ * nK) ^ nτ) ^ (N - L) * treeCount nκ nK cnt L ^ nτ))

/-- **The count.**  Pairs (tape, digest) with the digest covered, for any finite row type and any rule `der`. -/
theorem card_covered (ρ : Type) [Fintype ρ] [DecidableEq ρ] :
    Nat.card {p : (ρ → ι × (τ → κ × K)) × (ι × (τ → κ × K)) // Covered der p.1 p.2}
      = coveredCount (Fintype.card ι) (Fintype.card κ) (Fintype.card K) (Fintype.card τ) (famCount der)
          (Fintype.card ρ) := by
  let e : (ρ → ι × (τ → κ × K)) × (ι × (τ → κ × K))
      ≃ ((ρ → ι) × ι) × ((ρ → τ → κ × K) × (τ → κ × K)) :=
    ((Equiv.arrowProdEquivProdArrow ρ (fun _ => ι) fun _ => τ → κ × K).prodCongr (Equiv.refl _)).trans
      (Equiv.prodProdProdComm _ _ _ _)
  have hcongr : Nat.card {p : (ρ → ι × (τ → κ × K)) × (ι × (τ → κ × K)) // Covered der p.1 p.2}
      = Nat.card {x : ((ρ → ι) × ι) × ((ρ → τ → κ × K) × (τ → κ × K)) //
          ∀ t, der ((fun r => (x.2.1 r t).2) '' {r | x.1.1 r = x.1.2 ∧ (x.2.1 r t).1 = (x.2.2 t).1})
            (x.2.2 t).2} :=
    Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
  rw [hcongr, card_subtype_prod_eq_sum fun (a : (ρ → ι) × ι) (b : (ρ → τ → κ × K) × (τ → κ × K)) =>
    ∀ t, der ((fun r => (b.1 r t).2) '' {r | a.1 r = a.2 ∧ (b.1 r t).1 = (b.2 t).1}) (b.2 t).2]
  let H : ℕ → ℕ := fun L =>
    ((Fintype.card κ * Fintype.card K) ^ Fintype.card τ) ^ (Fintype.card ρ - L)
      * treeCount (Fintype.card κ) (Fintype.card K) (famCount der) L ^ Fintype.card τ
  have hterm : ∀ a : (ρ → ι) × ι,
      Nat.card {b : (ρ → τ → κ × K) × (τ → κ × K) //
          ∀ t, der ((fun r => (b.1 r t).2) '' {r | a.1 r = a.2 ∧ (b.1 r t).1 = (b.2 t).1}) (b.2 t).2}
        = H #(univ.filter fun r => a.1 r = a.2) := by
    intro a
    let e2 : (ρ → τ → κ × K) × (τ → κ × K)
        ≃ (({r // a.1 r = a.2} → τ → κ × K) × (τ → κ × K)) × ({r // ¬a.1 r = a.2} → τ → κ × K) :=
      ((Equiv.piEquivPiSubtypeProd (fun r => a.1 r = a.2) fun _ => τ → κ × K).prodCongr
        (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
    have h2 : Nat.card {b : (ρ → τ → κ × K) × (τ → κ × K) //
          ∀ t, der ((fun r => (b.1 r t).2) '' {r | a.1 r = a.2 ∧ (b.1 r t).1 = (b.2 t).1}) (b.2 t).2}
        = Nat.card {q : (({r // a.1 r = a.2} → τ → κ × K) × (τ → κ × K))
              × ({r // ¬a.1 r = a.2} → τ → κ × K) //
            ∀ t, der ((fun r => (q.1.1 r t).2) '' {r | (q.1.1 r t).1 = (q.1.2 t).1}) (q.1.2 t).2} := by
      refine Nat.card_congr (Equiv.subtypeEquiv e2 ?_)
      rintro ⟨y, y'⟩
      refine forall_congr' fun t => ?_
      have hs : (fun r => (y r t).2) '' {r | a.1 r = a.2 ∧ (y r t).1 = (y' t).1}
          = (fun r : {r // a.1 r = a.2} => (y r.1 t).2) ''
              {r : {r // a.1 r = a.2} | (y r.1 t).1 = (y' t).1} := by
        ext w
        constructor
        · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨r, h1⟩, h2, rfl⟩
        · rintro ⟨r, h2, rfl⟩
          exact ⟨r.1, ⟨r.2, h2⟩, rfl⟩
      show der ((fun r => (y r t).2) '' {r | a.1 r = a.2 ∧ (y r t).1 = (y' t).1}) (y' t).2
        ↔ der ((fun r : {r // a.1 r = a.2} => (y r.1 t).2) ''
              {r : {r // a.1 r = a.2} | (y r.1 t).1 = (y' t).1}) (y' t).2
      rw [hs]
    rw [h2, card_subtype_fst fun u : ({r // a.1 r = a.2} → τ → κ × K) × (τ → κ × K) =>
        ∀ t, der ((fun r => (u.1 r t).2) '' {r | (u.1 r t).1 = (u.2 t).1}) (u.2 t).2,
      card_forest der {r // a.1 r = a.2}, Nat.card_fun, Nat.card_fun, Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype, mul_comm]
  have hsum : ∑ a : (ρ → ι) × ι, H #(univ.filter fun r => a.1 r = a.2)
      = ∑ i : ι, ∑ f : ρ → ι, H #(univ.filter fun r => f r = i) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => hterm a, hsum,
    Finset.sum_congr rfl fun i _ => sum_marking i H, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  rfl

end Family

/-! ### From the count to the mixture -/

/-- One tree: the count divided by the number of pairs is the binomial expectation of the cover law. -/
theorem treeCount_div (nκ nK : ℕ) (cnt : ℕ → ℕ) (hκ : 0 < nκ) (hK : 0 < nK) (L : ℕ) :
    (treeCount nκ nK cnt L : ℚ) / ((nκ : ℚ) * nK) ^ (L + 1)
      = binomExp (1 / (nκ : ℚ)) L fun x => (cnt x : ℚ) / (nK : ℚ) ^ (x + 1) := by
  have hκ' : (nκ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hK' : (nK : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  unfold treeCount binomExp
  rw [Nat.cast_mul, Nat.cast_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxL : x ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have e1 : ((nκ : ℚ) * nK) ^ (L + 1)
      = (nκ : ℚ) * (nκ : ℚ) ^ L * ((nK : ℚ) ^ (L - x) * (nK : ℚ) ^ (x + 1)) := by
    rw [← pow_add, show L - x + (x + 1) = L + 1 by omega, mul_pow, pow_succ (nκ : ℚ) L]
    ring
  rw [binomPMF_one_div nκ hκ L x, e1]
  push_cast
  field_simp

/-- The count of covered pairs divided by the number of pairs is the coverage mixture. -/
theorem coveredCount_div (nι nκ nK nτ : ℕ) (cnt : ℕ → ℕ) (hι : 0 < nι) (hκ : 0 < nκ) (hK : 0 < nK)
    (N : ℕ) :
    (coveredCount nι nκ nK nτ cnt N : ℚ)
        / (((nι : ℚ) * ((nκ : ℚ) * nK) ^ nτ) ^ N * ((nι : ℚ) * ((nκ : ℚ) * nK) ^ nτ))
      = expCov (fun x => (cnt x : ℚ) / (nK : ℚ) ^ (x + 1)) (1 / (nκ : ℚ)) nτ (1 / (nι : ℚ)) N := by
  have hι' : (nι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hκ' : (nκ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hK' : (nK : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hB : ((nκ : ℚ) * nK) ≠ 0 := mul_ne_zero hκ' hK'
  unfold coveredCount expCov binomExp
  rw [Nat.cast_mul, Nat.cast_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLN : L ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
  have e1 : (((nκ : ℚ) * nK) ^ nτ) ^ N * ((nκ : ℚ) * nK) ^ nτ
      = (((nκ : ℚ) * nK) ^ nτ) ^ (N - L) * (((nκ : ℚ) * nK) ^ (L + 1)) ^ nτ := by
    rw [pow_right_comm ((nκ : ℚ) * nK) (L + 1) nτ, ← pow_add, ← pow_succ]
    congr 1
    omega
  have e2 : ((nι : ℚ) * ((nκ : ℚ) * nK) ^ nτ) ^ N * ((nι : ℚ) * ((nκ : ℚ) * nK) ^ nτ)
      = (nι : ℚ) * (nι : ℚ) ^ N
        * ((((nκ : ℚ) * nK) ^ nτ) ^ (N - L) * (((nκ : ℚ) * nK) ^ (L + 1)) ^ nτ) := by
    rw [← e1, mul_pow]
    ring
  have e3 : instCov (fun x => (cnt x : ℚ) / (nK : ℚ) ^ (x + 1)) (1 / (nκ : ℚ)) nτ L
      = (treeCount nκ nK cnt L : ℚ) ^ nτ / (((nκ : ℚ) * nK) ^ (L + 1)) ^ nτ := by
    unfold instCov
    rw [← treeCount_div nκ nK cnt hκ hK L, div_pow]
  rw [binomPMF_one_div nι hι N L, e2, e3]
  have hU : (((nκ : ℚ) * nK) ^ nτ) ^ (N - L) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hB)
  have hW : (((nκ : ℚ) * nK) ^ (L + 1)) ^ nτ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hB)
  push_cast
  field_simp

section Fraction

variable {K : Type} (der : Set K → K → Prop) [Fintype K] {κ : Type} [Fintype κ] [DecidableEq κ]
  {τ : Type} [Fintype τ] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A uniform digest against a uniform tape.**  The fraction of the pairs (tape of `|ρ|` rows, digest) in
which the digest is covered is the coverage mixture: instance loads Binomial(`|ρ|`, `1/|ι|`), child loads
Binomial(load, `1/|κ|`) independently in each of the `|τ|` trees, cover law `famCount x / |K|^(x+1)`. -/
theorem covered_fraction (ρ : Type) [Fintype ρ] [DecidableEq ρ] (hι : 0 < Fintype.card ι)
    (hκ : 0 < Fintype.card κ) (hK : 0 < Fintype.card K) :
    (Nat.card {p : (ρ → ι × (τ → κ × K)) × (ι × (τ → κ × K)) // Covered der p.1 p.2} : ℚ)
        / ((Nat.card (ρ → ι × (τ → κ × K)) : ℚ) * (Nat.card (ι × (τ → κ × K)) : ℚ))
      = expCov (fun x => (famCount der x : ℚ) / (Fintype.card K : ℚ) ^ (x + 1))
          (1 / (Fintype.card κ : ℚ)) (Fintype.card τ) (1 / (Fintype.card ι : ℚ)) (Fintype.card ρ) := by
  rw [card_covered, ← coveredCount_div _ _ _ _ _ hι hκ hK]
  congr 1
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fun, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card]
  push_cast
  rfl

end Fraction

end ShrincsGolfCandidate.BigRung.Mix
