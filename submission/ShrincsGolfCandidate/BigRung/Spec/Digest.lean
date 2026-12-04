/-
Big rung, `big/SPEC.md` section 6: the message digest.

* fields `digestIndex`, `digestGate`, `digestChild`, `digestRank` and `Admissible` (verbatim the skeleton's);
* `fieldsEquiv`: a digest is exactly its fields `(idx, G, (c_t, rho_t)_t, rest)` (bits 0-38, 39-70, the four
  `(7 + 37)`-bit pairs from bit 71 on, bits 247-255);
* `selectEquiv`: the admissible digests are in bijection with
  `(index, (child, codeword)_t) × (gate value below tau, the 9 free bits)`, the first component being
  `select` (the instance index, the child index and `UNRANK_CODEWORD(rho_t)` of each tree);
* `select_fiber_card`: every selection has exactly `tau * 2^9` admissible digests, so a uniform admissible
  digest gives a uniform index, uniform independent child indices and uniform independent codewords;
* `card_admissible`, `admissible_density`: `|admissible| * 2^180 = tau * |C|^4 * 2^256`, i.e. the
  admissible probability is `ADMISSIBLE_NUM / ADMISSIBLE_DEN` exactly.
-/
import ShrincsGolfCandidate.BigRung.Spec.Bits
import ShrincsGolfCandidate.BigRung.Spec.ChildCodec

namespace ShrincsGolfCandidate.BigRung.Spec

open Finset Cover

/-! ### Fields (verbatim the skeleton's) -/

/-- Instance index `idx`: bits 0-38. -/
def digestIndex (d : BitVec 256) : BitVec 39 := d.extractLsb' 0 39

/-- Gate field: bits 39-70. -/
def digestGate (d : BitVec 256) : ℕ := (d.extractLsb' HYPERTREE_BITS GATE_BITS).toNat

/-- Child index `c_t` of tree `t`. -/
def digestChild (d : BitVec 256) (t : Fin FOREST_TREES) : ℕ :=
  (d.extractLsb' (childIndexOffset t) FOREST_HEIGHT).toNat

/-- Codeword rank `rho_t` of tree `t`. -/
def digestRank (d : BitVec 256) (t : Fin FOREST_TREES) : ℕ :=
  (d.extractLsb' (rankOffset t) RANK_BITS).toNat

/-- `D` is admissible: gate below the threshold and every rank below `|C|`. Bits 247-255 are free. -/
def Admissible (d : BitVec 256) : Prop :=
  digestGate d < GATE_THRESHOLD ∧ ∀ t : Fin FOREST_TREES, digestRank d t < CODEWORDS

instance : DecidablePred Admissible := fun d => by unfold Admissible; infer_instance

/-! ### A digest is its fields -/

/-- The fields of a digest, every bit accounted for. -/
abbrev DigestFields : Type :=
  BitVec 39 × BitVec 32 × (Fin FOREST_TREES → BitVec 7 × BitVec 37) × BitVec 9

/-- The fields of `d`. -/
def fieldsOf (d : BitVec 256) : DigestFields :=
  (d.extractLsb' 0 39, d.extractLsb' 39 32,
    fun t => (d.extractLsb' (childIndexOffset t) 7, d.extractLsb' (rankOffset t) 37), d.extractLsb' 247 9)

theorem childIndexOffset_val (t : Fin FOREST_TREES) : childIndexOffset t = 71 + 44 * t.val := by
  simp only [childIndexOffset, HYPERTREE_BITS, GATE_BITS, FOREST_HEIGHT, RANK_BITS]; omega

theorem rankOffset_val (t : Fin FOREST_TREES) : rankOffset t = 78 + 44 * t.val := by
  simp only [rankOffset, childIndexOffset_val, FOREST_HEIGHT]; omega

private theorem bit_of {d d' : BitVec 256} {o w : ℕ} (h : d.extractLsb' o w = d'.extractLsb' o w) (j : ℕ)
    (h1 : o ≤ j) (h2 : j < o + w) : d.getLsbD j = d'.getLsbD j := by
  have := congr_arg (fun x => x.getLsbD (j - o)) h
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true (show j - o < w by omega), Bool.true_and,
    show o + (j - o) = j by omega] at this
  exact this

theorem fieldsOf_injective : Function.Injective fieldsOf := by
  intro d d' h
  simp only [fieldsOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases a1 : j < 39
  · exact bit_of h1 j (by omega) (by omega)
  by_cases a2 : j < 71
  · exact bit_of h2 j (by omega) (by omega)
  by_cases a3 : j < 247
  · let t : Fin FOREST_TREES := ⟨(j - 71) / 44, by simp only [FOREST_TREES]; omega⟩
    have ht := congr_fun h3 t
    simp only [Prod.mk.injEq] at ht
    by_cases a4 : (j - 71) % 44 < 7
    · refine bit_of ht.1 j ?_ ?_ <;> rw [childIndexOffset_val] <;> simp only [t] <;> omega
    · refine bit_of ht.2 j ?_ ?_ <;> rw [rankOffset_val] <;> simp only [t] <;> omega
  · exact bit_of h4 j (by omega) (by omega)

theorem natCard_bitVec (n : ℕ) : Nat.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) :=
    { toFun := BitVec.toFin, invFun := BitVec.ofFin, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem natCard_digestFields : Nat.card DigestFields = 2 ^ 256 := by
  simp only [Nat.card_prod, Nat.card_fun, natCard_bitVec]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [FOREST_TREES, ← pow_add, ← pow_mul]

theorem fieldsOf_bijective : Function.Bijective fieldsOf :=
  fieldsOf_injective.bijective_of_nat_card_le (by rw [natCard_digestFields, natCard_bitVec])

/-- `fieldsOf` as an equivalence. -/
noncomputable def fieldsEquiv : BitVec 256 ≃ DigestFields := Equiv.ofBijective _ fieldsOf_bijective

/-- Admissibility on the fields. -/
def FieldsAdmissible (x : DigestFields) : Prop :=
  x.2.1.toNat < GATE_THRESHOLD ∧ ∀ t, (x.2.2.1 t).2.toNat < CODEWORDS

theorem admissible_iff_fields (d : BitVec 256) : Admissible d ↔ FieldsAdmissible (fieldsOf d) := Iff.rfl

/-! ### Product structure of the admissible set -/

/-- What an admissible digest selects: the instance index and, for each tree, the child index and the
codeword `UNRANK_CODEWORD(rho_t)`. -/
abbrev Selection : Type := BitVec 39 × (Fin FOREST_TREES → BitVec 7 × Codeword child)

/-- What an admissible digest carries besides its selection: the gate value and the 9 free bits. -/
abbrev Residue : Type := {g : BitVec 32 // g.toNat < GATE_THRESHOLD} × BitVec 9

/-- The selection of an admissible digest. -/
def select (d : {d : BitVec 256 // Admissible d}) : Selection :=
  (digestIndex d.1, fun t => (d.1.extractLsb' (childIndexOffset t) 7,
    unrankCodeword ⟨digestRank d.1 t, d.2.2 t⟩))

/-- Admissible fields split into the (rank-level) selection and the residue. -/
def splitFields : {x : DigestFields // FieldsAdmissible x} ≃
    (BitVec 39 × (Fin FOREST_TREES → BitVec 7 × Fin CODEWORDS)) × Residue where
  toFun x := ((x.1.1, fun t => ((x.1.2.2.1 t).1, ⟨(x.1.2.2.1 t).2.toNat, x.2.2 t⟩)),
    (⟨x.1.2.1, x.2.1⟩, x.1.2.2.2))
  invFun y := ⟨(y.1.1, y.2.1.1, fun t => ((y.1.2 t).1, BitVec.ofNat 37 (y.1.2 t).2), y.2.2), by
    refine ⟨y.2.1.2, fun t => ?_⟩
    simp only
    rw [toNat_ofNat_of_lt (lt_of_lt_of_le (y.1.2 t).2.isLt (by decide))]
    exact (y.1.2 t).2.isLt⟩
  left_inv x := by
    apply Subtype.ext
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  right_inv y := by
    obtain ⟨⟨i, f⟩, ⟨g, hg⟩, r⟩ := y
    simp only [Prod.mk.injEq, true_and]
    refine ⟨funext fun t => ?_, trivial⟩
    congr 1
    apply Fin.ext
    simp only
    exact toNat_ofNat_of_lt (lt_of_lt_of_le (f t).2.isLt (by decide))

/-- `UNRANK_CODEWORD` as an equivalence. -/
noncomputable def unrankEquiv : Fin CODEWORDS ≃ Codeword child :=
  Equiv.ofBijective _ unrankCodeword_bijective

/-- The admissible digests are (selection) × (residue), the first component being `select`. -/
noncomputable def selectEquiv : {d : BitVec 256 // Admissible d} ≃ Selection × Residue :=
  ((fieldsEquiv.subtypeEquiv fun d => admissible_iff_fields d).trans splitFields).trans
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) unrankEquiv))) (Equiv.refl _))

theorem selectEquiv_fst (d : {d : BitVec 256 // Admissible d}) : (selectEquiv d).1 = select d := rfl

theorem card_residue : Nat.card Residue = GATE_THRESHOLD * 2 ^ 9 := by
  have : Nat.card {g : BitVec 32 // g.toNat < GATE_THRESHOLD} = GATE_THRESHOLD := by
    let e : {g : BitVec 32 // g.toNat < GATE_THRESHOLD} ≃ Fin GATE_THRESHOLD :=
      { toFun := fun g => ⟨g.1.toNat, g.2⟩
        invFun := fun n => ⟨BitVec.ofNat 32 n, by
          rw [toNat_ofNat_of_lt (lt_of_lt_of_le n.isLt (by decide))]; exact n.isLt⟩
        left_inv := fun g => Subtype.ext (by simp)
        right_inv := fun n => Fin.ext (toNat_ofNat_of_lt (lt_of_lt_of_le n.isLt (by decide))) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_prod, this, natCard_bitVec]

/-- Every selection `(idx, (c_t, codeword_t)_t)` is made by exactly `tau * 2^9` admissible digests: a
uniform admissible digest gives a uniform selection (uniform index, uniform independent child indices,
uniform independent codewords). -/
theorem select_fiber_card (y : Selection) :
    Nat.card {d : {d : BitVec 256 // Admissible d} // select d = y} = GATE_THRESHOLD * 2 ^ 9 := by
  let e : {d : {d : BitVec 256 // Admissible d} // select d = y} ≃ Residue :=
    { toFun := fun d => (selectEquiv d.1).2
      invFun := fun r => ⟨selectEquiv.symm (y, r), by
        rw [← selectEquiv_fst, Equiv.apply_symm_apply]⟩
      left_inv := fun d => by
        apply Subtype.ext
        apply selectEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (by rw [selectEquiv_fst]; exact d.2.symm) rfl
      right_inv := fun r => by simp only [Equiv.apply_symm_apply] }
  rw [Nat.card_congr e, card_residue]

theorem card_selection : Nat.card Selection = 2 ^ 39 * (2 ^ 7 * CODEWORDS) ^ FOREST_TREES := by
  rw [Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_prod, natCard_bitVec, card_codeword, prod_const, card_univ, Fintype.card_fin]

/-- The number of admissible digests. -/
theorem card_admissible :
    Nat.card {d : BitVec 256 // Admissible d} =
      2 ^ 39 * (2 ^ 7 * CODEWORDS) ^ FOREST_TREES * (GATE_THRESHOLD * 2 ^ 9) := by
  rw [Nat.card_congr selectEquiv, Nat.card_prod, card_selection, card_residue]

/-- Exact admissible probability: `|admissible| / 2^256 = tau |C|^4 / 2^(32 + 4 * 37)`. -/
theorem admissible_density :
    Nat.card {d : BitVec 256 // Admissible d} * ADMISSIBLE_DEN = ADMISSIBLE_NUM * 2 ^ 256 := by
  rw [card_admissible]
  simp only [ADMISSIBLE_DEN, ADMISSIBLE_NUM, GATE_BITS, FOREST_TREES, RANK_BITS]
  ring

/-! ### Behaviour check against the reference: vector 0 of `big/ref/vectors.json` (frozen set)

`D0` is the accepted digest `SHA-256(seed || MDIG input)` of vector 0, computed with `big/ref`; the vector's
`hypertree_index`, `child_indices`, `codeword_ranks` are its fields. -/

section Vectors

set_option exponentiation.threshold 1024

private def D0 : BitVec 256 :=
  11902967599683310088892227982711223837995308247567961919634646117414089555997

example : (digestIndex D0).toNat = 305429774365 := by decide
example : (List.finRange FOREST_TREES).map (digestChild D0) = [76, 54, 66, 14] := by decide
example : (List.finRange FOREST_TREES).map (digestRank D0) =
    [44301815183, 49299089085, 70238136508, 86802273432] := by decide
example : Admissible D0 := by decide

end Vectors

end ShrincsGolfCandidate.BigRung.Spec
