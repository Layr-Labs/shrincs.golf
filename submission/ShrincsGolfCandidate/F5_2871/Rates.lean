import ShrincsGolf
import ShrincsGolfCandidate.F5_2871.Requests
import ShrincsGolfCandidate.F5_2871.Top39

/-!
# F5_2871 Per-Query Rates for Fermat-5 Nodes (`M = 5`, Pure-Additive `rHi + rLo = 2^-127`)

Hash-derived tree/chain nodes use a radix-155 top symbol `t = w2 % 155` (`w2` = answer bits `128..191`):
- `loNodeC v = (w0, (w1 mod 2^57) + 2^57 * (t / 5), t % 5)` (`NodeC`, 155 of the 160 top symbols),
- `loNodeM v = (w0, (w1 mod 2^56) + 2^56 * (t / 5), t % 5)` (`NodeM`),
- the WOTS digest parse `digestNodeM v` / `merkleWords v` keeps the radix-5 map
  `(w0, w1 mod 2^61, ((w2 % 5) + (w3 % 5)) % 5)`,
- `loNode v` reads the raw low 128 bits.

Because `2^64 = 155 * q155 + 16`, each residue of `w2 mod 155` has at most `q155 + 1` preimages, so a
chain node value has at most `2^71 * (q155 + 1)` preimages and a Merkle node value at most
`2^72 * (q155 + 1)`; `155 * (q155 + 1) = 2^64 + 139`.

In exact integer multiples of `baseUnit = (155 * 2^256)⁻¹`:
- `chainMass = 2^71 * (q155 + 1) * unitRisk = (2^135 + 139 * 2^71) * baseUnit`,
- `merkleMass = 2^72 * (q155 + 1) * unitRisk = (2^136 + 139 * 2^72) * baseUnit`
  (the radix-5 digest mass `8 * (q128 + 1) * unitRisk` is below it),
- `rHi = (2^136 + 139 * 2^72 + 423) * baseUnit` (`merkleMass ≤ rHi`, `2 * chainMass ≤ rHi`; `+423` is the
  blind-game pair-probe weight `⌈(2^136 + 139 * 2^72)^2 / (155 * 2^256)⌉`),
- `rLo = (54 * 2^128 - 139 * 2^72 - 423) * baseUnit` (FTS coverage share matching
  `OccComplete.f5_coverage_gate_le`),
- `rHi + rLo = 310 * 2^128 * baseUnit = 2^-127` exact,
- `pairRisk = 3 * unitRisk` (`(256/155)^2 ≈ 2.73 < 3`).
-/

namespace ShrincsGolfCandidate.F5_2871.Rates

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871.Requests
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- `2^-128` (key and full-width 128-bit events). -/
noncomputable abbrev risk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹
/-- `2^-256` (one 256-bit oracle answer). -/
noncomputable abbrev unitRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹
/-- `(155 * 2^256)⁻¹` (exact common denominator for `rHi` and `rLo`). -/
noncomputable abbrev baseUnit : ℝ≥0∞ := ((155 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 256)⁻¹

/-- `2^64 = 5 * q5 + 1`. -/
def q5 : Nat := (2 ^ 64 - 1) / 5
/-- `2^128 = 5 * q128 + 1`. -/
def q128 : Nat := (2 ^ 128 - 1) / 5

theorem q5_spec : 2 ^ 64 = 5 * q5 + 1 := by decide
theorem q128_spec : 2 ^ 128 = 5 * q128 + 1 := by decide
theorem q128_from_q5 : q128 = 5 * q5 ^ 2 + 2 * q5 := by decide

theorem unitRisk_eq_base : unitRisk = (155 : ℝ≥0∞) * baseUnit := by
  unfold unitRisk baseUnit
  have h50 : (155 : ℝ≥0∞) ≠ 0 := by norm_num
  have h5t : (155 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [ENNReal.mul_inv (Or.inl h50) (Or.inl h5t), ← mul_assoc, ENNReal.mul_inv_cancel h50 h5t, one_mul]

theorem nat_mul_base_le {a b : Nat} (h : a ≤ b) :
    (a : ℝ≥0∞) * baseUnit ≤ (b : ℝ≥0∞) * baseUnit :=
  mul_le_mul' (by exact_mod_cast h) le_rfl

theorem nat_mul_base_add (a b : Nat) :
    (a : ℝ≥0∞) * baseUnit + (b : ℝ≥0∞) * baseUnit = ((a + b : Nat) : ℝ≥0∞) * baseUnit := by
  rw [← add_mul, Nat.cast_add]

theorem nat_mul_unit_le {a b : Nat} (h : a ≤ b) :
    (a : ℝ≥0∞) * unitRisk ≤ (b : ℝ≥0∞) * unitRisk :=
  mul_le_mul' (by exact_mod_cast h) le_rfl

theorem nat_mul_unit_add (a b : Nat) :
    (a : ℝ≥0∞) * unitRisk + (b : ℝ≥0∞) * unitRisk = ((a + b : Nat) : ℝ≥0∞) * unitRisk := by
  rw [← add_mul, Nat.cast_add]

theorem nat_mul_unit_eq_base (a : Nat) :
    (a : ℝ≥0∞) * unitRisk = ((155 * a : Nat) : ℝ≥0∞) * baseUnit := by
  rw [unitRisk_eq_base, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_comm (a : ℝ≥0∞) 155]

/-! ### Exact counting of `(w2, w3)` pairs with `((w2 % 5) + (w3 % 5)) % 5 = d` -/

private theorem card_word_mod5 (r : Fin 5) :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = r.val)).card =
      if r.val = 0 then q5 + 1 else q5 := by
  classical
  have hcard (n : Nat) :
      (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = r.val)).card =
      ((Finset.range (2 ^ 64)).filter (fun x => x % 5 = r.val)).card := by
    refine Finset.card_bij (fun w _ => w.toNat) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw ⊢
      exact ⟨w.isLt, hw⟩
    · intro a _ b _ h; exact BitVec.eq_of_toNat_eq h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hmod : (BitVec.ofNat 64 x).toNat = x := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1]
      exact ⟨BitVec.ofNat 64 x, by simp [hmod, hx.2], hmod⟩
  rw [hcard 0]
  have hrange : ∀ k : Nat, ((Finset.range (5 * k + 1)).filter (fun x => x % 5 = r.val)).card =
      if r.val = 0 then k + 1 else k := by
    intro k
    induction k with
    | zero =>
      have hr : r.val < 5 := r.isLt
      simp only [mul_zero, zero_add, Finset.range_one, Finset.filter_singleton]
      by_cases h0 : r.val = 0
      · simp [h0]
      · simp [h0, Ne.symm h0]
    | succ k ih =>
      have hstep (m : Nat) : Finset.range (m + 1) = insert m (Finset.range m) :=
        Finset.range_add_one
      have h5 : 5 * (k + 1) + 1 = (5 * k + 1) + 5 := by omega
      rw [h5]
      have hsplit : Finset.range (5 * k + 1 + 5) =
          Finset.range (5 * k + 1) ∪
          {5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.range (5 * k + 1))
          ({5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset Nat) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range] at hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
      have hblock : (({5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset Nat).filter
          (fun x => x % 5 = r.val)).card = 1 := by
        have h1 : (5 * k + 1) % 5 = 1 := by omega
        have h2 : (5 * k + 2) % 5 = 2 := by omega
        have h3 : (5 * k + 3) % 5 = 3 := by omega
        have h4 : (5 * k + 4) % 5 = 4 := by omega
        have h5' : (5 * k + 5) % 5 = 0 := by omega
        have hr : r.val < 5 := r.isLt
        have hsingleton :
            ({5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset Nat).filter
              (fun x => x % 5 = r.val) =
            {if r.val = 0 then 5 * k + 5 else 5 * k + r.val} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl, hm⟩ <;> split_ifs <;> omega
          · rintro rfl; split_ifs with h0
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega⟩
            · have : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
              rcases this with h | h | h | h <;> simp [h] <;> omega
        rw [hsingleton, Finset.card_singleton]
      rw [hblock]
      split_ifs <;> omega
  rw [q5_spec]
  exact hrange q5

theorem card_pair_quintOf (d : Fin 5) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
        (p.1.toNat % 5 + p.2.toNat % 5) % 5 = d.val)).card =
      if d.val = 0 then q128 + 1 else q128 := by
  classical
  have hfib :
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
          (p.1.toNat % 5 + p.2.toNat % 5) % 5 = d.val)).card =
      ∑ r : Fin 5,
        (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
          p.1.toNat % 5 = r.val ∧ p.2.toNat % 5 = (5 + d.val - r.val) % 5)).card := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card; ext ⟨w2, w3⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        refine ⟨⟨w2.toNat % 5, Nat.mod_lt _ (by decide)⟩, rfl, ?_⟩
        dsimp only
        have hd := d.isLt
        have hw2 : w2.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
        have hw3 : w3.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
        omega
      · rintro ⟨r, hr1, hr2⟩
        have hd := d.isLt; have hr := r.isLt
        omega
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hne (Fin.ext (hp1.1.symm.trans hp2.1))
  rw [hfib]
  have hterm (r : Fin 5) :
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
          p.1.toNat % 5 = r.val ∧ p.2.toNat % 5 = (5 + d.val - r.val) % 5)).card =
      (if r.val = 0 then q5 + 1 else q5) *
      (if (5 + d.val - r.val) % 5 = 0 then q5 + 1 else q5) := by
    have hprod :
        (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
            p.1.toNat % 5 = r.val ∧ p.2.toNat % 5 = (5 + d.val - r.val) % 5)) =
        (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = r.val)) ×ˢ
        (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 5 = (5 + d.val - r.val) % 5)) := by
      ext ⟨a, b⟩; simp
    rw [hprod, Finset.card_product, card_word_mod5 r,
      card_word_mod5 ⟨(5 + d.val - r.val) % 5, Nat.mod_lt _ (by decide)⟩]
  simp_rw [hterm]
  rw [q128_from_q5]
  fin_cases d <;> simp [Fin.sum_univ_five] <;> ring

/-! ### Exact counting of radix-5 points in `BitVec 256` -/

/-- Answers whose low `b` bits equal `X` and whose `quintOf` digit equals `d`. -/
def NatPoint (b X : Nat) (d : Fin 5) (v : BitVec 256) : Prop :=
  v.toNat % 2 ^ b = X ∧ quintOf v = d

instance (b X : Nat) (d : Fin 5) (v : BitVec 256) : Decidable (NatPoint b X d v) := by
  unfold NatPoint; infer_instance

private def bitvec256_split_equiv (b : Nat) (hb : b ≤ 128) :
    BitVec 256 ≃ (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) :=
  { toFun := fun v =>
      ((v.extractLsb' 0 b, v.extractLsb' b (128 - b)),
       (v.extractLsb' 128 64, v.extractLsb' 192 64))
    invFun := fun p =>
      BitVec.ofNat 256 (p.1.1.toNat + 2 ^ b * (p.1.2.toNat + 2 ^ (128 - b) *
        (p.2.1.toNat + 2 ^ 64 * p.2.2.toNat)))
    left_inv := fun v => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        pow_zero, Nat.div_one]
      have h1 := Nat.mod_add_div v.toNat (2 ^ b)
      have h2 := Nat.mod_add_div (v.toNat / 2 ^ b) (2 ^ (128 - b))
      have h3 := Nat.mod_add_div (v.toNat / 2 ^ 128) (2 ^ 64)
      have e1 : v.toNat / 2 ^ b / 2 ^ (128 - b) = v.toNat / 2 ^ 128 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show b + (128 - b) = 128 by omega]
      have e2 : v.toNat / 2 ^ 128 / 2 ^ 64 = v.toNat / 2 ^ 192 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hlt64 : v.toNat / 2 ^ 192 < 2 ^ 64 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact v.isLt
      have hsum_eq : v.toNat % 2 ^ b + 2 ^ b * (v.toNat / 2 ^ b % 2 ^ (128 - b) +
          2 ^ (128 - b) * (v.toNat / 2 ^ 128 % 2 ^ 64 + 2 ^ 64 * (v.toNat / 2 ^ 192 % 2 ^ 64))) = v.toNat := by
        rw [Nat.mod_eq_of_lt hlt64, ← e2, h3, ← e1, h2, h1]
      rw [hsum_eq, Nat.mod_eq_of_lt v.isLt]
    right_inv := fun ⟨⟨x, y⟩, ⟨w2, w3⟩⟩ => by
      have hx := x.isLt; have hy := y.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
      have hsum : x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)) < 2 ^ 256 := by
        have h1 : w2.toNat + 2 ^ 64 * w3.toNat < 2 ^ 128 := by
          have : w3.toNat + 1 ≤ 2 ^ 64 := hw3
          calc w2.toNat + 2 ^ 64 * w3.toNat < 2 ^ 64 + 2 ^ 64 * w3.toNat := by omega
            _ = 2 ^ 64 * (w3.toNat + 1) := by ring
            _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ this
            _ = 2 ^ 128 := by norm_num
        have h2 : y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) < 2 ^ (256 - b) := by
          have : w2.toNat + 2 ^ 64 * w3.toNat + 1 ≤ 2 ^ 128 := h1
          calc y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)
              < 2 ^ (128 - b) + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) := by omega
            _ = 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat + 1) := by ring
            _ ≤ 2 ^ (128 - b) * 2 ^ 128 := Nat.mul_le_mul_left _ this
            _ = 2 ^ (256 - b) := by rw [← pow_add]; congr 1; omega
        have h3 : y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) + 1 ≤ 2 ^ (256 - b) := h2
        calc x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat))
            < 2 ^ b + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat)) := by omega
          _ = 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) + 1) := by ring
          _ ≤ 2 ^ b * 2 ^ (256 - b) := Nat.mul_le_mul_left _ h3
          _ = 2 ^ 256 := by rw [← pow_add, show b + (256 - b) = 256 by omega]
      set N := x.toNat + 2 ^ b * (y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat))
      have hNmod : N % 2 ^ 256 = N := Nat.mod_eq_of_lt hsum
      have hdiv_b : N / 2 ^ b = y.toNat + 2 ^ (128 - b) * (w2.toNat + 2 ^ 64 * w3.toNat) := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
      have hdiv_128 : N / 2 ^ 128 = w2.toNat + 2 ^ 64 * w3.toNat := by
        rw [show (128 : Nat) = b + (128 - b) by omega, pow_add, ← Nat.div_div_eq_div_mul, hdiv_b,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy, Nat.zero_add]
      have hdiv_192 : N / 2 ^ 192 = w3.toNat := by
        rw [show (192 : Nat) = 128 + 64 by decide, pow_add, ← Nat.div_div_eq_div_mul, hdiv_128,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw2, Nat.zero_add]
      apply Prod.ext
      · apply Prod.ext
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
          change N % 2 ^ 256 % 2 ^ b = x.toNat
          rw [hNmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          change N % 2 ^ 256 / 2 ^ b % 2 ^ (128 - b) = y.toNat
          rw [hNmod, hdiv_b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      · apply Prod.ext
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          change N % 2 ^ 256 / 2 ^ 128 % 2 ^ 64 = w2.toNat
          rw [hNmod, hdiv_128, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw2]
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          change N % 2 ^ 256 / 2 ^ 192 % 2 ^ 64 = w3.toNat
          rw [hNmod, hdiv_192, Nat.mod_eq_of_lt hw3] }

private theorem card_bitvec_eq (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  simpa using Fintype.card_congr (BitVec.equivFin n)

/-- Exact count of 256-bit answers landing on one Fermat-5 point `(b, X, d)` (`X < 2^b`, `b ≤ 128`). -/
theorem card_natPoint_exact (b X : Nat) (d : Fin 5) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card =
      2 ^ (128 - b) * (if d.val = 0 then q128 + 1 else q128) := by
  classical
  let e := bitvec256_split_equiv b hb
  have hbij :
      (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card =
      (Finset.univ.filter (fun p : (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) =>
        p.1.1 = BitVec.ofNat b X ∧ (p.2.1.toNat % 5 + p.2.2.toNat % 5) % 5 = d.val)).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        simp only [e, bitvec256_split_equiv, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
          Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX, hv.1]
      · have hq := congrArg Fin.val hv.2
        simpa only [quintOf, e, bitvec256_split_equiv, Equiv.coe_fn_mk] using hq
    · intro a _ b _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      have hre := e.apply_symm_apply p
      have h1 : (e.symm p).extractLsb' 0 b = p.1.1 := congrArg (fun z => z.1.1) hre
      have h2 : (e.symm p).extractLsb' 128 64 = p.2.1 := congrArg (fun z => z.2.1) hre
      have h3 : (e.symm p).extractLsb' 192 64 = p.2.2 := congrArg (fun z => z.2.2) hre
      refine ⟨?_, ?_⟩
      · have := congrArg BitVec.toNat h1
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hp.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hX] using this
      · apply Fin.ext
        simpa only [quintOf, h2, h3] using hp.2
  rw [hbij]
  have hprod :
      (Finset.univ.filter (fun p : (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) =>
        p.1.1 = BitVec.ofNat b X ∧ (p.2.1.toNat % 5 + p.2.2.toNat % 5) % 5 = d.val)) =
      (({BitVec.ofNat b X} : Finset (BitVec b)) ×ˢ (Finset.univ : Finset (BitVec (128 - b)))) ×ˢ
      (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
        (q.1.toNat % 5 + q.2.toNat % 5) % 5 = d.val)) := by
    ext ⟨⟨x, y⟩, ⟨w2, w3⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hprod, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_univ, card_bitvec_eq, card_pair_quintOf]

theorem card_natPoint_le (b X : Nat) (d : Fin 5) (hb : b ≤ 128) :
    (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card ≤
      2 ^ (128 - b) * (q128 + 1) := by
  by_cases hX : X < 2 ^ b
  · rw [card_natPoint_exact b X d hb hX]
    split_ifs <;> gcongr <;> omega
  · have hemp : Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hv, _⟩
      have := Nat.mod_lt v.toNat (Nat.pow_pos (by decide : 0 < 2) (n := b))
      omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

theorem card_natPoint_ge (b X : Nat) (d : Fin 5) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    2 ^ (128 - b) * q128 ≤
      (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card := by
  rw [card_natPoint_exact b X d hb hX]
  split_ifs <;> gcongr <;> omega

/-! ### WOTS digest parse `digestNodeM` / `merkleWords` (radix-5, unchanged) -/

theorem digestNodeM_iff_natPoint (v : BitVec 256) (x : NodeM) :
    digestNodeM v = x ↔ NatPoint 125 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v := by
  rcases x with ⟨x0, x1, xq⟩
  constructor
  · intro h
    have h0 : v.extractLsb' 0 64 = x0 := congrArg Prod.fst h
    have h1 : v.extractLsb' 64 61 = x1 := congrArg (fun z : NodeM => z.2.1) h
    have hq : quintOf v = xq := congrArg (fun z : NodeM => z.2.2) h
    refine ⟨?_, hq⟩
    have hn0 := congrArg BitVec.toNat h0
    have hn1 := congrArg BitVec.toNat h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at hn0 hn1
    rw [← hn0, ← hn1, show (125 : Nat) = 64 + 61 by decide, pow_add, Nat.mod_mul]
  · rintro ⟨hlo, hq⟩
    have hx0 := x0.isLt
    have h0 : v.extractLsb' 0 64 = x0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      have hdvd : 2 ^ 64 ∣ 2 ^ 125 := Nat.pow_dvd_pow 2 (by decide)
      rw [← Nat.mod_mod_of_dvd v.toNat hdvd, hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
    have h1 : v.extractLsb' 64 61 = x1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hmod := hlo
      rw [show (125 : Nat) = 64 + 61 by decide, pow_add, Nat.mod_mul] at hmod
      have h0n : v.toNat % 2 ^ 64 = x0.toNat := by
        have := congrArg BitVec.toNat h0
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      rw [h0n] at hmod
      exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel hmod)
    exact Prod.ext h0 (Prod.ext h1 hq)

/-! ### Radix-155 top symbol counting (`t = w2 % 155`, `2^64 = 155 * q155 + 16`) -/

/-- `2^64 = 155 * q155 + 16`. -/
def q155 : Nat := (2 ^ 64 - 1) / 155

theorem q155_spec : 2 ^ 64 = 155 * q155 + 16 := by decide

/-- At most `q155 + 1` 64-bit words have a given residue mod `155`. -/
theorem card_word_mod155_le (s : Nat) :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 155 = s)).card ≤ q155 + 1 := by
  classical
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : BitVec 64 => w.toNat % 155 = s),
      w.toNat / 155 ∈ Finset.range (q155 + 1) := by
    intro w _
    simp only [Finset.mem_range]
    have := w.isLt
    unfold q155
    omega
  have hinj : Set.InjOn (fun w : BitVec 64 => w.toNat / 155)
      (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 155 = s) : Set (BitVec 64)) := by
    intro v hv w hw he
    rw [Finset.mem_coe, Finset.mem_filter] at hv hw
    apply BitVec.eq_of_toNat_eq
    have h1 := Nat.mod_add_div v.toNat 155
    have h2 := Nat.mod_add_div w.toNat 155
    simp only at he
    omega
  calc (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 155 = s)).card
      ≤ (Finset.range (q155 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = q155 + 1 := Finset.card_range _

/-- Answers whose low `b` bits equal `X` and whose `w2 % 155` equals `s`: at most
    `2^(128-b) * 2^64 * (q155 + 1)`. -/
theorem card_point155_le (b X s : Nat) (hb : b ≤ 128) :
    (Finset.univ.filter (fun v : BitVec 256 =>
        v.toNat % 2 ^ b = X ∧ (v.extractLsb' 128 64).toNat % 155 = s)).card ≤
      2 ^ (128 - b) * (2 ^ 64 * (q155 + 1)) := by
  classical
  let e := bitvec256_split_equiv b hb
  let T : Finset ((BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64)) :=
    (({BitVec.ofNat b X} : Finset (BitVec b)) ×ˢ (Finset.univ : Finset (BitVec (128 - b)))) ×ˢ
    ((Finset.univ.filter (fun w : BitVec 64 => w.toNat % 155 = s)) ×ˢ (Finset.univ : Finset (BitVec 64)))
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitVec 256 =>
      v.toNat % 2 ^ b = X ∧ (v.extractLsb' 128 64).toNat % 155 = s), e v ∈ T := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [T, e, bitvec256_split_equiv, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    refine ⟨?_, hv.2⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, ← hv.1, Nat.mod_mod]
  calc _ ≤ T.card := Finset.card_le_card_of_injOn (fun v => e v) hmaps (e.injective.injOn)
    _ ≤ 2 ^ (128 - b) * (2 ^ 64 * (q155 + 1)) := by
      simp only [T, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, card_bitvec_eq]
      rw [mul_comm _ (2 ^ 64)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_word_mod155_le s))

/-- Fiber of the radix-155 chain-node map: at most `2^71 * (q155 + 1)` answers. -/
theorem card_loNodeC_le (x : NodeC) :
    (Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x)).card ≤ 2 ^ 71 * (q155 + 1) := by
  classical
  have hsub : Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x) ⊆
      Finset.univ.filter (fun v : BitVec 256 =>
        v.toNat % 2 ^ 121 = x.1.toNat + 2 ^ 64 * (x.2.1.toNat % 2 ^ 57) ∧
          (v.extractLsb' 128 64).toNat % 155 = Top39.topC x) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    subst hv
    exact ⟨Top39.loNodeC_low v, (Top39.topC_loNodeC v).symm⟩
  have hc : 2 ^ (128 - 121) * (2 ^ 64 * (q155 + 1)) = 2 ^ 71 * (q155 + 1) := by
    rw [← mul_assoc]; norm_num
  exact (Finset.card_le_card hsub).trans ((card_point155_le 121 _ _ (by decide)).trans_eq hc)

/-- Fiber of the radix-155 Merkle-node map: at most `2^72 * (q155 + 1)` answers. -/
theorem card_loNodeM_le (x : NodeM) :
    (Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x)).card ≤ 2 ^ 72 * (q155 + 1) := by
  classical
  have hsub : Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) ⊆
      Finset.univ.filter (fun v : BitVec 256 =>
        v.toNat % 2 ^ 120 = x.1.toNat + 2 ^ 64 * (x.2.1.toNat % 2 ^ 56) ∧
          (v.extractLsb' 128 64).toNat % 155 = Top39.topM x) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    subst hv
    exact ⟨Top39.loNodeM_low v, (Top39.topM_loNodeM v).symm⟩
  have hc : 2 ^ (128 - 120) * (2 ^ 64 * (q155 + 1)) = 2 ^ 72 * (q155 + 1) := by
    rw [← mul_assoc]; norm_num
  exact (Finset.card_le_card hsub).trans ((card_point155_le 120 _ _ (by decide)).trans_eq hc)

/-! ### Exact Pure-Additive Rates (`rHi + rLo = 2^-127`) -/

theorem inv_pow_eq (k : Nat) (hk : k ≤ 256) :
    ((2 : ℝ≥0∞) ^ k)⁻¹ = ((2 ^ (256 - k) : Nat) : ℝ≥0∞) * unitRisk := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hsplit : (2 : ℝ≥0∞) ^ 256 = 2 ^ (256 - k) * 2 ^ k := by
    rw [← pow_add, show 256 - k + k = 256 by omega]
  change _ = ((2 ^ (256 - k) : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹
  rw [Nat.cast_pow, Nat.cast_ofNat, hsplit,
    ENNReal.mul_inv (Or.inl (pow_ne_zero _ h2)) (Or.inl (ENNReal.pow_ne_top ht)), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ h2) (ENNReal.pow_ne_top ht), one_mul]

theorem risk_eq : risk = ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := inv_pow_eq 128 (by decide)

/-- Per-value mass of a radix-155 chain node: `2^71 * (q155 + 1) / 2^256 = (2^135 + 139 * 2^71) / (155 * 2^256)`. -/
noncomputable def chainMass : ℝ≥0∞ := ((2 ^ 71 * (q155 + 1) : Nat) : ℝ≥0∞) * unitRisk
/-- Per-value mass of a radix-155 Merkle node: `2^72 * (q155 + 1) / 2^256 = (2^136 + 139 * 2^72) / (155 * 2^256)`. -/
noncomputable def merkleMass : ℝ≥0∞ := ((2 ^ 72 * (q155 + 1) : Nat) : ℝ≥0∞) * unitRisk
/-- Binding share: Merkle mass `2^136 + 139 * 2^72` plus pair slack `423` (in `baseUnit`). -/
noncomputable def rHi : ℝ≥0∞ := ((2 ^ 136 + 139 * 2 ^ 72 + 423 : Nat) : ℝ≥0∞) * baseUnit
/-- Coverage share: `155 * 2^129 - (2^136 + 139 * 2^72 + 423) = 54 * 2^128 - 139 * 2^72 - 423`. -/
noncomputable def rLo : ℝ≥0∞ := ((54 * 2 ^ 128 - 139 * 2 ^ 72 - 423 : Nat) : ℝ≥0∞) * baseUnit
noncomputable def pairRisk : ℝ≥0∞ := ((3 : Nat) : ℝ≥0∞) * unitRisk

theorem chainMass_add : chainMass + chainMass = merkleMass := by
  unfold chainMass merkleMass
  rw [nat_mul_unit_add]
  congr 2

theorem merkleMass_le_rHi : merkleMass ≤ rHi := by
  unfold merkleMass rHi
  rw [nat_mul_unit_eq_base]
  exact nat_mul_base_le (by unfold q155; decide)

theorem chainMass_add_le_rHi : chainMass + chainMass ≤ rHi := by
  rw [chainMass_add]; exact merkleMass_le_rHi

theorem chainMass_le_rHi : chainMass ≤ rHi :=
  (le_add_self.trans_eq chainMass_add).trans merkleMass_le_rHi

/-- Exact Pure-Additive split: `rHi + rLo = 2^-127`. -/
theorem rHi_add_rLo : rHi + rLo = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
  unfold rHi rLo
  rw [nat_mul_base_add, inv_pow_eq 127 (by decide), nat_mul_unit_eq_base]
  congr 2

theorem risk_le_rHi : risk ≤ rHi := by
  rw [risk_eq, nat_mul_unit_eq_base]; unfold rHi
  exact nat_mul_base_le (by decide)

theorem unitRisk_le_rHi : unitRisk ≤ rHi := by
  calc unitRisk = ((1 : Nat) : ℝ≥0∞) * unitRisk := by simp
    _ = ((155 : Nat) : ℝ≥0∞) * baseUnit := nat_mul_unit_eq_base 1
    _ ≤ rHi := nat_mul_base_le (by decide)

/-! ### Uniform-answer probability bounds -/

private theorem card_bitvec256 : (Fintype.card (BitVec 256) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
  rw [card_bitvec_eq, Nat.cast_pow, Nat.cast_ofNat]

theorem prob_le_card (P : BitVec 256 → Prop) [DecidablePred P] (n : Nat)
    (hc : (Finset.univ.filter P).card ≤ n) :
    Pr[P | ($ᵗ BitVec 256)] ≤ (n : ℝ≥0∞) * unitRisk := by
  rw [probEvent_uniformSample, card_bitvec256, div_eq_mul_inv]
  have h1 : ((Finset.univ.filter P).card : ℝ≥0∞) ≤ n := by exact_mod_cast hc
  exact mul_le_mul' h1 le_rfl

theorem uniform_loNodeC (x : NodeC) :
    Pr[fun v : BitVec 256 => loNodeC v = x | ($ᵗ BitVec 256)] ≤ chainMass :=
  prob_le_card _ _ (card_loNodeC_le x)

theorem uniform_loNodeM (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ merkleMass :=
  prob_le_card _ _ (card_loNodeM_le x)

theorem uniform_loNodeM_le_rHi (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ rHi :=
  (uniform_loNodeM x).trans merkleMass_le_rHi

/-- The (radix-5) WOTS digest parse has per-value mass `8 * (q128 + 1) / 2^256 ≤ merkleMass`. -/
theorem uniform_digestNodeM (x : NodeM) :
    Pr[fun v : BitVec 256 => digestNodeM v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => digestNodeM v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 125 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) :=
    Finset.filter_congr fun v _ => digestNodeM_iff_natPoint v x
  have hc : (Finset.univ.filter (fun v : BitVec 256 => digestNodeM v = x)).card ≤ 8 * (q128 + 1) := by
    rw [heq]
    exact (card_natPoint_le 125 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide)).trans_eq
      (by show 2 ^ (128 - 125) * (q128 + 1) = 8 * (q128 + 1); ring)
  refine (prob_le_card _ _ hc).trans ?_
  unfold merkleMass
  exact nat_mul_unit_le (by unfold q128 q155; decide)

theorem uniform_merkleWords (x : Node) :
    Pr[fun v : BitVec 256 => merkleWords v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  by_cases h : ∃ y : NodeM, packNodeM y = x
  · obtain ⟨y, rfl⟩ := h
    have heq : (fun v : BitVec 256 => merkleWords v = packNodeM y) = (fun v => digestNodeM v = y) := by
      funext v; exact propext ⟨fun h => packNodeM_injective h, fun h => congrArg packNodeM h⟩
    rw [heq]; exact uniform_digestNodeM y
  · have hemp : (Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x)).card ≤ 0 := by
      have : Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hv; exact h ⟨digestNodeM v, hv⟩
      rw [this, Finset.card_empty]
    exact (prob_le_card _ 0 hemp).trans (by simp)

/-! ### Pair guesses and pure-additive budget combination -/

private theorem nat_base_mul_le (a b c : Nat) (h : a * b ≤ 24025 * c * 2 ^ 256) :
    ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) ≤ (c : ℝ≥0∞) * unitRisk := by
  have h50 : (155 : ℝ≥0∞) ≠ 0 := by norm_num
  have h5t : (155 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hb0 : (155 : ℝ≥0∞) * 2 ^ 256 ≠ 0 := mul_ne_zero h50 (pow_ne_zero _ h20)
  have hbt : (155 : ℝ≥0∞) * 2 ^ 256 ≠ ⊤ := ENNReal.mul_ne_top h5t (ENNReal.pow_ne_top h2t)
  have hle : ((a * b : Nat) : ℝ≥0∞) ≤ ((24025 * c * 2 ^ 256 : Nat) : ℝ≥0∞) := by exact_mod_cast h
  have hstep :
      ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) =
      ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by
    rw [Nat.cast_mul]; ring
  rw [hstep, unitRisk_eq_base]
  calc ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit
      ≤ ((24025 * c * 2 ^ 256 : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by gcongr
    _ = (c : ℝ≥0∞) * (155 : ℝ≥0∞) * ((155 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 256 * baseUnit) * baseUnit := by
        push_cast; ring
    _ = (c : ℝ≥0∞) * ((155 : ℝ≥0∞) * baseUnit) := by
        unfold baseUnit
        rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one, mul_assoc]

theorem rHi_mul_rHi : rHi * rHi ≤ pairRisk := by
  unfold rHi pairRisk
  exact nat_base_mul_le _ _ 3 (by decide)

theorem merkleMass_mul_merkleMass : merkleMass * merkleMass ≤ pairRisk :=
  (mul_le_mul' merkleMass_le_rHi merkleMass_le_rHi).trans rHi_mul_rHi

theorem chainMass_mul_rHi : chainMass * rHi ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi le_rfl).trans rHi_mul_rHi

theorem chainMass_mul_chainMass : chainMass * chainMass ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi chainMass_le_rHi).trans rHi_mul_rHi

/-- Per-call charge of every non-keygen call fits in `Q * rHi` once keygen calls pay for pair guesses. -/
theorem precise_budget_f5 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K) :
    ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) ≤ (Q : ℝ≥0∞) * rHi := by
  have steps : ((Q - K : Nat) : ℝ≥0∞) ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) := by
    exact_mod_cast (show Q - K ≤ 2 ^ 128 by omega)
  have allowance : ((Q - K : Nat) : ℝ≥0∞) * pairRisk ≤ (K : ℝ≥0∞) * rHi := by
    calc ((Q - K : Nat) : ℝ≥0∞) * pairRisk
        ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) * pairRisk := mul_le_mul' steps le_rfl
      _ = ((2 ^ 128 * 3 : Nat) : ℝ≥0∞) * unitRisk := by
          unfold pairRisk; rw [← mul_assoc, ← Nat.cast_mul]
      _ = ((155 * (2 ^ 128 * 3) : Nat) : ℝ≥0∞) * baseUnit := nat_mul_unit_eq_base _
      _ ≤ ((2 * (2 ^ 136 + 139 * 2 ^ 72 + 423) : Nat) : ℝ≥0∞) * baseUnit := nat_mul_base_le (by decide)
      _ = (2 : ℝ≥0∞) * rHi := by unfold rHi; rw [Nat.cast_mul, mul_assoc]; rfl
      _ ≤ (K : ℝ≥0∞) * rHi := mul_le_mul' (by exact_mod_cast charged) le_rfl
  calc ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk)
      = ((Q - K : Nat) : ℝ≥0∞) * rHi + ((Q - K : Nat) : ℝ≥0∞) * pairRisk := mul_add _ _ _
    _ ≤ ((Q - K : Nat) : ℝ≥0∞) * rHi + (K : ℝ≥0∞) * rHi := add_le_add le_rfl allowance
    _ = (Q : ℝ≥0∞) * rHi := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

/-- Main pure-additive security combination (`rHi + rLo = 2^-127`). -/
theorem combine_f5 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K)
    {perCall coverage : ℝ≥0∞}
    (first : perCall ≤ ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk))
    (second : coverage ≤ (Q : ℝ≥0∞) * rLo) :
    perCall + coverage ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  calc perCall + coverage
      ≤ (Q : ℝ≥0∞) * rHi + (Q : ℝ≥0∞) * rLo :=
        add_le_add (first.trans (precise_budget_f5 Q K enough small charged)) second
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := by
        rw [← mul_add, rHi_add_rLo, div_eq_mul_inv]

/-! ### Raw low 128 bits (public key comparison) -/

theorem card_low_le (X : Nat) :
    (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X)).card ≤ 2 ^ 128 := by
  classical
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X),
      v.toNat / 2 ^ 128 ∈ Finset.range (2 ^ 128) := by
    intro v _
    simp only [Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
    exact v.isLt
  have hinj : Set.InjOn (fun v : BitVec 256 => v.toNat / 2 ^ 128)
      (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X) : Set (BitVec 256)) := by
    intro v hv w hw he
    rw [Finset.mem_coe, Finset.mem_filter] at hv hw
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.mod_add_div v.toNat (2 ^ 128), ← Nat.mod_add_div w.toNat (2 ^ 128), hv.2, hw.2]
    exact congrArg (fun t => X + 2 ^ 128 * t) he
  calc (Finset.univ.filter (fun v : BitVec 256 => v.toNat % 2 ^ 128 = X)).card
      ≤ (Finset.range (2 ^ 128)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 ^ 128 := Finset.card_range _

theorem loNode_point (v : BitVec 256) (x : Node) (hv : loNode v = x) :
    v.toNat % 2 ^ 128 = x.1.toNat + 2 ^ 64 * x.2.toNat := by
  subst hv
  simp only [loNode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  rw [show (128 : Nat) = 64 + 64 by decide, pow_add, Nat.mod_mul]

/-- The raw low 128 bits of a uniform answer (the public key compare): `2^-128`. -/
theorem uniform_loNode (x : Node) :
    Pr[fun v : BitVec 256 => loNode v = x | ($ᵗ BitVec 256)] ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := by
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNode v = x)).card ≤ 2 ^ 128 := by
    refine (Finset.card_le_card (fun v hv => ?_)).trans (card_low_le (x.1.toNat + 2 ^ 64 * x.2.toNat))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact loNode_point v x hv
  exact prob_le_card _ _ hc

end ShrincsGolfCandidate.F5_2871.Rates
