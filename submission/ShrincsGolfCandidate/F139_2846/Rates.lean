import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Requests

/-! Exact radix-139 oracle fiber counts and per-query security rates. -/

namespace ShrincsGolfCandidate.F139_2846.Rates

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F139_2846.Requests
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

/-- `2^-128` (key and full-width 128-bit events). -/
noncomputable abbrev risk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 128)⁻¹
/-- `2^-256` (one 256-bit oracle answer). -/
noncomputable abbrev unitRisk : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹
/-- `(139 * 2^256)⁻¹` (exact common denominator for `rHi` and `rLo`). -/
noncomputable abbrev baseUnit : ℝ≥0∞ := ((139 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 256)⁻¹

/-- The quotient of `2^64` by `139`. -/
def q64 : Nat := 132710389019493177
/-- The quotient of `2^128` by `139`. -/
def q128 : Nat := 2448074582165024917002695017494735334

theorem q64_spec : 2 ^ 64 = 139 * q64 + 13 := by decide
theorem q128_spec : 2 ^ 128 = 139 * q128 + 30 := by decide

theorem unitRisk_eq_radix_baseUnit : unitRisk = (139 : ℝ≥0∞) * baseUnit := by
  unfold unitRisk baseUnit
  have h50 : (139 : ℝ≥0∞) ≠ 0 := by norm_num
  have h5t : (139 : ℝ≥0∞) ≠ ⊤ := by norm_num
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
    (a : ℝ≥0∞) * unitRisk = ((139 * a : Nat) : ℝ≥0∞) * baseUnit := by
  rw [unitRisk_eq_radix_baseUnit, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_comm (a : ℝ≥0∞) 139]

theorem digit139_mod (w2 w3 : Nat) :
    (w2 + 2 ^ 64 * w3) % 139 = (w2 % 139 + 13 * (w3 % 139)) % 139 := by
  omega

theorem card_pair_digit139 (d : Fin 139) :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
      (p.1.toNat % 139 + 13 * (p.2.toNat % 139)) % 139 = d.val)).card =
      if d.val < 30 then q128 + 1 else q128 := by
  let k := if d.val < 30 then q128 + 1 else q128
  change _ = k
  rw [← Finset.card_range k]
  have hd := d.isLt
  have hn := q128_spec
  refine Finset.card_bij (fun p _ => (p.1.toNat + 2 ^ 64 * p.2.toNat) / 139) ?_ ?_ ?_
  · rintro ⟨lo, hi⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← digit139_mod] at hp
    have hlo := lo.isLt
    have hhi := hi.isLt
    rw [Finset.mem_range]
    dsimp [k]; split_ifs <;> omega
  · rintro ⟨a, b⟩ ha ⟨c, e⟩ hb h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← digit139_mod] at ha hb
    have h₁ := a.isLt
    have h₂ := c.isLt
    dsimp only at h ha hb
    have hlo : a.toNat = c.toNat := by omega
    have hhi : b.toNat = e.toNat := by omega
    exact Prod.ext (BitVec.eq_of_toNat_eq hlo) (BitVec.eq_of_toNat_eq hhi)
  · intro j hj
    rw [Finset.mem_range] at hj
    let x := d.val + 139 * j
    have hx : x < 2 ^ 128 := by
      dsimp [k] at hj
      split_ifs at hj <;> dsimp [x] <;> omega
    have hdiv : x / 2 ^ 64 < 2 ^ 64 := by omega
    have hsplit : x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64) = x := Nat.mod_add_div _ _
    refine ⟨(BitVec.ofNat 64 x, BitVec.ofNat 64 (x / 2 ^ 64)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdiv, ← digit139_mod, hsplit]
      dsimp [x]; omega
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv, hsplit]
      dsimp [x]; omega

/-! ### Exact counting of radix-139 points in `BitVec 256` -/

/-- Answers whose low `b` bits equal `X` and whose `digit139` digit equals `d`. -/
def NatPoint (b X : Nat) (d : Fin 139) (v : BitVec 256) : Prop :=
  v.toNat % 2 ^ b = X ∧ digit139 v = d

instance (b X : Nat) (d : Fin 139) (v : BitVec 256) : Decidable (NatPoint b X d v) := by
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

/-- Exact count of 256-bit answers landing on one radix-139 point `(b, X, d)` (`X < 2^b`, `b ≤ 128`). -/
theorem card_natPoint_exact (b X : Nat) (d : Fin 139) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card =
      2 ^ (128 - b) * (if d.val < 30 then q128 + 1 else q128) := by
  classical
  let e := bitvec256_split_equiv b hb
  have hbij :
      (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card =
      (Finset.univ.filter (fun p : (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) =>
        p.1.1 = BitVec.ofNat b X ∧ (p.2.1.toNat % 139 + 13 * (p.2.2.toNat % 139)) % 139 = d.val)).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        simp only [e, bitvec256_split_equiv, Equiv.coe_fn_mk, BitVec.extractLsb'_toNat,
          Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX, hv.1]
      · have hq := congrArg Fin.val hv.2
        simpa only [digit139, e, bitvec256_split_equiv, Equiv.coe_fn_mk] using hq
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
        simpa only [digit139, h2, h3] using hp.2
  rw [hbij]
  have hprod :
      (Finset.univ.filter (fun p : (BitVec b × BitVec (128 - b)) × (BitVec 64 × BitVec 64) =>
        p.1.1 = BitVec.ofNat b X ∧ (p.2.1.toNat % 139 + 13 * (p.2.2.toNat % 139)) % 139 = d.val)) =
      (({BitVec.ofNat b X} : Finset (BitVec b)) ×ˢ (Finset.univ : Finset (BitVec (128 - b)))) ×ˢ
      (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
        (q.1.toNat % 139 + 13 * (q.2.toNat % 139)) % 139 = d.val)) := by
    ext ⟨⟨x, y⟩, ⟨w2, w3⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hprod, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_univ, card_bitvec_eq, card_pair_digit139]

theorem card_natPoint_le (b X : Nat) (d : Fin 139) (hb : b ≤ 128) :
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

theorem card_natPoint_ge (b X : Nat) (d : Fin 139) (hb : b ≤ 128) (hX : X < 2 ^ b) :
    2 ^ (128 - b) * q128 ≤
      (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card := by
  rw [card_natPoint_exact b X d hb hX]
  split_ifs <;> gcongr <;> omega

/-! ### Mapping `loNodeC`, `loNodeM`, `merkleWords`, and `loNode` to `NatPoint` -/

theorem loNodeC_iff_natPoint (v : BitVec 256) (x : NodeC) :
    loNodeC v = x ↔ NatPoint 121 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v := by
  rcases x with ⟨x0, x1, xq⟩
  constructor
  · intro h
    have h0 : v.extractLsb' 0 64 = x0 := congrArg Prod.fst h
    have h1 : v.extractLsb' 64 57 = x1 := congrArg (fun z : NodeC => z.2.1) h
    have hq : digit139 v = xq := congrArg (fun z : NodeC => z.2.2) h
    refine ⟨?_, hq⟩
    have hn0 := congrArg BitVec.toNat h0
    have hn1 := congrArg BitVec.toNat h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at hn0 hn1
    rw [← hn0, ← hn1, show (121 : Nat) = 64 + 57 by decide, pow_add, Nat.mod_mul]
  · rintro ⟨hlo, hq⟩
    have hx0 := x0.isLt
    have h0 : v.extractLsb' 0 64 = x0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      have hdvd : 2 ^ 64 ∣ 2 ^ 121 := Nat.pow_dvd_pow 2 (by decide)
      rw [← Nat.mod_mod_of_dvd v.toNat hdvd, hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
    have h1 : v.extractLsb' 64 57 = x1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hmod := hlo
      rw [show (121 : Nat) = 64 + 57 by decide, pow_add, Nat.mod_mul] at hmod
      have h0n : v.toNat % 2 ^ 64 = x0.toNat := by
        have := congrArg BitVec.toNat h0
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      rw [h0n] at hmod
      exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel hmod)
    exact Prod.ext h0 (Prod.ext h1 hq)

theorem loNodeM_iff_natPoint (v : BitVec 256) (x : NodeM) :
    loNodeM v = x ↔ NatPoint 120 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v := by
  rcases x with ⟨x0, x1, xq⟩
  constructor
  · intro h
    have h0 : v.extractLsb' 0 64 = x0 := congrArg Prod.fst h
    have h1 : v.extractLsb' 64 56 = x1 := congrArg (fun z : NodeM => z.2.1) h
    have hq : digit139 v = xq := congrArg (fun z : NodeM => z.2.2) h
    refine ⟨?_, hq⟩
    have hn0 := congrArg BitVec.toNat h0
    have hn1 := congrArg BitVec.toNat h1
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at hn0 hn1
    rw [← hn0, ← hn1, show (120 : Nat) = 64 + 56 by decide, pow_add, Nat.mod_mul]
  · rintro ⟨hlo, hq⟩
    have hx0 := x0.isLt
    have h0 : v.extractLsb' 0 64 = x0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      have hdvd : 2 ^ 64 ∣ 2 ^ 120 := Nat.pow_dvd_pow 2 (by decide)
      rw [← Nat.mod_mod_of_dvd v.toNat hdvd, hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
    have h1 : v.extractLsb' 64 56 = x1 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hmod := hlo
      rw [show (120 : Nat) = 64 + 56 by decide, pow_add, Nat.mod_mul] at hmod
      have h0n : v.toNat % 2 ^ 64 = x0.toNat := by
        have := congrArg BitVec.toNat h0
        simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] using this
      rw [h0n] at hmod
      exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel hmod)
    exact Prod.ext h0 (Prod.ext h1 hq)

theorem card_loNodeM_ge (x : NodeM) :
    256 * q128 ≤ (Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x)).card := by
  have hx : x.1.toNat + 2 ^ 64 * x.2.1.toNat < 2 ^ 120 := by
    have h1 := x.1.isLt; have h2 := x.2.1.isLt; omega
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 120 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) := by
    ext v; simp [loNodeM_iff_natPoint]
  rw [heq]
  simpa using card_natPoint_ge 120 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide) hx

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

def seedWeight : Nat := 943 * 139 * 2 ^ 118

noncomputable def seedMass : ℝ≥0∞ := (seedWeight : ℝ≥0∞) * baseUnit

noncomputable def chainMass : ℝ≥0∞ := ((128 * (q128 + 1) : Nat) : ℝ≥0∞) * unitRisk
noncomputable def merkleMass : ℝ≥0∞ := ((256 * (q128 + 1) : Nat) : ℝ≥0∞) * unitRisk
noncomputable def rHi : ℝ≥0∞ := ((256 * 2 ^ 128 + 2 * 10 ^ 36 : Nat) : ℝ≥0∞) * baseUnit
noncomputable def rLo : ℝ≥0∞ := ((22 * 2 ^ 128 - 2 * 10 ^ 36 : Nat) : ℝ≥0∞) * baseUnit
noncomputable def pairRisk : ℝ≥0∞ := ((4 : Nat) : ℝ≥0∞) * unitRisk

theorem chainMass_eq_base : chainMass = ((128 * 2 ^ 128 + 13952 : Nat) : ℝ≥0∞) * baseUnit := by
  unfold chainMass
  rw [nat_mul_unit_eq_base]
  rfl

theorem seedMass_add_chainMass_le_rHi : seedMass + chainMass ≤ rHi := by
  rw [chainMass_eq_base]
  unfold seedMass rHi
  rw [nat_mul_base_add]
  exact nat_mul_base_le (by decide)

theorem merkleMass_eq_base : merkleMass = ((256 * 2 ^ 128 + 27904 : Nat) : ℝ≥0∞) * baseUnit := by
  unfold merkleMass
  rw [nat_mul_unit_eq_base]
  rfl

theorem chainMass_le_risk : chainMass ≤ risk := by
  rw [risk_eq]
  exact nat_mul_unit_le (by decide)

theorem chainMass_add : chainMass + chainMass = merkleMass := by
  unfold chainMass merkleMass
  rw [nat_mul_unit_add]
  congr 2

theorem merkleMass_le_rHi : merkleMass ≤ rHi := by
  unfold merkleMass rHi
  rw [nat_mul_unit_eq_base]
  exact nat_mul_base_le (by unfold q128; decide)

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
    _ = ((139 : Nat) : ℝ≥0∞) * baseUnit := nat_mul_unit_eq_base 1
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

theorem seedNodeC_eq_iff (h : BitVec 128) (x : NodeC) :
    seedNodeC h = x ↔ h.toNat = nodeCToNat x := by
  have hh : nodeCToNat (seedNodeC h) = h.toNat := by
    have := h.isLt
    simp only [nodeCToNat, seedNodeC, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    omega
  constructor
  · intro hx
    rw [← hh, hx]
  · intro hx
    rw [← hh] at hx
    simpa only [nodeCOfNat_toNat] using congrArg nodeCOfNat hx

theorem uniform_seedNodeC_exact (x : NodeC) :
    Pr[fun h : BitVec 128 => seedNodeC h = x | ($ᵗ BitVec 128)] =
      if x.2.2.val < 128 then risk else 0 := by
  have hlo := x.1.isLt
  have hhi := x.2.1.isLt
  have hfit : nodeCToNat x < 2 ^ 128 ↔ x.2.2.val < 128 := by unfold nodeCToNat; omega
  rw [probEvent_uniformSample, card_bitvec_eq, Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with hs
  · have hlt := hfit.mpr hs
    have hsingle : Finset.univ.filter (fun h : BitVec 128 => seedNodeC h = x) =
        {BitVec.ofNat 128 (nodeCToNat x)} := by
      ext h
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, seedNodeC_eq_iff]
      constructor
      · intro he
        exact BitVec.eq_of_toNat_eq (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using he)
      · intro he
        simpa only [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hsingle, Finset.card_singleton, Nat.cast_one, one_div]
  · have hempty : Finset.univ.filter (fun h : BitVec 128 => seedNodeC h = x) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, seedNodeC_eq_iff, Finset.notMem_empty,
        iff_false]
      exact fun he => hs (hfit.mp (he ▸ h.isLt))
    simp [hempty]

theorem uniform_seedNodeC_le (x : NodeC) :
    Pr[fun h : BitVec 128 => seedNodeC h = x | ($ᵗ BitVec 128)] ≤ risk := by
  rw [uniform_seedNodeC_exact]
  split_ifs <;> simp

theorem uniform_seedNodeC_le_rHi (x : NodeC) :
    Pr[fun h : BitVec 128 => seedNodeC h = x | ($ᵗ BitVec 128)] ≤ rHi :=
  (uniform_seedNodeC_le x).trans risk_le_rHi

/-- The quotient of the 17-bit radix input identifies a preimage of a fixed node. -/
theorem uniform_seedNodeCExt_le (x : NodeC) :
    Pr[fun p : BitVec 128 × BitVec 10 => seedNodeCExt p.1 p.2 = x |
      ($ᵗ (BitVec 128 × BitVec 10))] ≤ seedMass := by
  let upper := fun p : BitVec 128 × BitVec 10 =>
    (p.1.extractLsb' 121 7).toNat + 128 * p.2.toNat
  let hit := fun p : BitVec 128 × BitVec 10 => seedNodeCExt p.1 p.2 = x
  have hc : (Finset.univ.filter hit).card ≤ (Finset.range 943).card := by
    refine Finset.card_le_card_of_injOn (fun p => upper p / 139) ?_ ?_
    · intro p _
      change upper p / 139 ∈ Finset.range 943
      rw [Finset.mem_range]
      have h := (p.1.extractLsb' 121 7).isLt
      have e := p.2.isLt
      dsimp [upper]
      omega
    · intro a ha b hb eq
      change a ∈ Finset.univ.filter hit at ha
      change b ∈ Finset.univ.filter hit at hb
      rw [Finset.mem_filter] at ha hb
      have ha' : hit a := ha.2
      have hb' : hit b := hb.2
      have h₀ := congrArg (fun z : NodeC => z.1.toNat) (ha'.trans hb'.symm)
      have h₁ := congrArg (fun z : NodeC => z.2.1.toNat) (ha'.trans hb'.symm)
      have hd : upper a % 139 = upper b % 139 :=
        congrArg (fun z : NodeC => z.2.2.val) (ha'.trans hb'.symm)
      change upper a / 139 = upper b / 139 at eq
      have hu : upper a = upper b := by omega
      have al := a.1.isLt
      have bl := b.1.isLt
      have au := (a.1.extractLsb' 121 7).isLt
      have bu := (b.1.extractLsb' 121 7).isLt
      dsimp only [seedNodeCExt] at h₀ h₁
      simp only [upper, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        pow_zero, Nat.div_one] at h₀ h₁ hu au bu
      exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  rw [Finset.card_range] at hc
  change Pr[hit | ($ᵗ (BitVec 128 × BitVec 10))] ≤ seedMass
  rw [probEvent_uniformSample, Fintype.card_prod, card_bitvec_eq, card_bitvec_eq,
    ← pow_add, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
    inv_pow_eq 138 (by decide), ← mul_assoc, ← Nat.cast_mul, nat_mul_unit_eq_base]
  exact nat_mul_base_le (by
    unfold seedWeight
    calc 139 * ((Finset.univ.filter hit).card * 2 ^ (256 - 138))
        ≤ 139 * (943 * 2 ^ (256 - 138)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
      _ = 943 * 139 * 2 ^ 118 := by decide)

theorem uniform_loNodeC (x : NodeC) :
    Pr[fun v : BitVec 256 => loNodeC v = x | ($ᵗ BitVec 256)] ≤ chainMass := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 121 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) :=
    Finset.filter_congr fun v _ => loNodeC_iff_natPoint v x
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNodeC v = x)).card ≤ 128 * (q128 + 1) := by
    rw [heq]
    exact (card_natPoint_le 121 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide)).trans_eq
      (by show 2 ^ (128 - 121) * (q128 + 1) = 128 * (q128 + 1); ring)
  exact prob_le_card _ _ hc

theorem uniform_loNodeM (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  have heq : Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x) =
      Finset.univ.filter (fun v : BitVec 256 => NatPoint 120 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 v) :=
    Finset.filter_congr fun v _ => loNodeM_iff_natPoint v x
  have hc : (Finset.univ.filter (fun v : BitVec 256 => loNodeM v = x)).card ≤ 256 * (q128 + 1) := by
    rw [heq]
    exact (card_natPoint_le 120 (x.1.toNat + 2 ^ 64 * x.2.1.toNat) x.2.2 (by decide)).trans_eq
      (by show 2 ^ (128 - 120) * (q128 + 1) = 256 * (q128 + 1); ring)
  exact prob_le_card _ _ hc

theorem uniform_loNodeM_le_rHi (x : NodeM) :
    Pr[fun v : BitVec 256 => loNodeM v = x | ($ᵗ BitVec 256)] ≤ rHi :=
  (uniform_loNodeM x).trans merkleMass_le_rHi

theorem uniform_merkleWords (x : Node) :
    Pr[fun v : BitVec 256 => merkleWords v = x | ($ᵗ BitVec 256)] ≤ merkleMass := by
  by_cases h : ∃ y : NodeM, packNodeM y = x
  · obtain ⟨y, rfl⟩ := h
    have heq : (fun v : BitVec 256 => merkleWords v = packNodeM y) = (fun v => loNodeM v = y) := by
      funext v; exact propext ⟨fun h => packNodeM_injective h, fun h => congrArg packNodeM h⟩
    rw [heq]; exact uniform_loNodeM y
  · have hemp : (Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x)).card ≤ 0 := by
      have : Finset.univ.filter (fun v : BitVec 256 => merkleWords v = x) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hv; exact h ⟨loNodeM v, hv⟩
      rw [this, Finset.card_empty]
    exact (prob_le_card _ 0 hemp).trans (by simp)

/-! ### Pair guesses and pure-additive budget combination -/

private theorem nat_base_mul_le (a b c : Nat) (h : a * b ≤ 139 ^ 2 * c * 2 ^ 256) :
    ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) ≤ (c : ℝ≥0∞) * unitRisk := by
  have h50 : (139 : ℝ≥0∞) ≠ 0 := by norm_num
  have h5t : (139 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hb0 : (139 : ℝ≥0∞) * 2 ^ 256 ≠ 0 := mul_ne_zero h50 (pow_ne_zero _ h20)
  have hbt : (139 : ℝ≥0∞) * 2 ^ 256 ≠ ⊤ := ENNReal.mul_ne_top h5t (ENNReal.pow_ne_top h2t)
  have hle : ((a * b : Nat) : ℝ≥0∞) ≤ ((139 ^ 2 * c * 2 ^ 256 : Nat) : ℝ≥0∞) := by exact_mod_cast h
  have hstep :
      ((a : ℝ≥0∞) * baseUnit) * ((b : ℝ≥0∞) * baseUnit) =
      ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by
    rw [Nat.cast_mul]; ring
  rw [hstep, unitRisk_eq_radix_baseUnit]
  calc ((a * b : Nat) : ℝ≥0∞) * baseUnit * baseUnit
      ≤ ((139 ^ 2 * c * 2 ^ 256 : Nat) : ℝ≥0∞) * baseUnit * baseUnit := by gcongr
    _ = (c : ℝ≥0∞) * (139 : ℝ≥0∞) * ((139 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 256 * baseUnit) * baseUnit := by
        push_cast; ring
    _ = (c : ℝ≥0∞) * ((139 : ℝ≥0∞) * baseUnit) := by
        unfold baseUnit
        rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one, mul_assoc]

theorem rHi_mul_rHi : rHi * rHi ≤ pairRisk := by
  unfold rHi pairRisk
  exact nat_base_mul_le _ _ 4 (by decide)

theorem merkleMass_mul_merkleMass : merkleMass * merkleMass ≤ pairRisk :=
  (mul_le_mul' merkleMass_le_rHi merkleMass_le_rHi).trans rHi_mul_rHi

theorem chainMass_mul_rHi : chainMass * rHi ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi le_rfl).trans rHi_mul_rHi

theorem chainMass_mul_chainMass : chainMass * chainMass ≤ pairRisk :=
  (mul_le_mul' chainMass_le_rHi chainMass_le_rHi).trans rHi_mul_rHi

/-- Per-call charge of every non-keygen call fits in `Q * rHi` once keygen calls pay for pair guesses. -/
theorem precise_budget_f139 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K) :
    ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) ≤ (Q : ℝ≥0∞) * rHi := by
  have steps : ((Q - K : Nat) : ℝ≥0∞) ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) := by
    exact_mod_cast (show Q - K ≤ 2 ^ 127 by omega)
  have allowance : ((Q - K : Nat) : ℝ≥0∞) * pairRisk ≤ (K : ℝ≥0∞) * rHi := by
    calc ((Q - K : Nat) : ℝ≥0∞) * pairRisk
        ≤ ((2 ^ 127 : Nat) : ℝ≥0∞) * pairRisk := mul_le_mul' steps le_rfl
      _ = ((2 ^ 127 * 4 : Nat) : ℝ≥0∞) * unitRisk := by
          unfold pairRisk; rw [← mul_assoc, ← Nat.cast_mul]
      _ = ((139 * (2 ^ 127 * 4) : Nat) : ℝ≥0∞) * baseUnit := nat_mul_unit_eq_base _
      _ ≤ ((2 * (256 * 2 ^ 128 + 2 * 10 ^ 36) : Nat) : ℝ≥0∞) * baseUnit := nat_mul_base_le (by decide)
      _ = (2 : ℝ≥0∞) * rHi := by unfold rHi; rw [Nat.cast_mul, mul_assoc]; rfl
      _ ≤ (K : ℝ≥0∞) * rHi := mul_le_mul' (by exact_mod_cast charged) le_rfl
  calc ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk)
      = ((Q - K : Nat) : ℝ≥0∞) * rHi + ((Q - K : Nat) : ℝ≥0∞) * pairRisk := mul_add _ _ _
    _ ≤ ((Q - K : Nat) : ℝ≥0∞) * rHi + (K : ℝ≥0∞) * rHi := add_le_add le_rfl allowance
    _ = (Q : ℝ≥0∞) * rHi := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

/-- Main pure-additive security combination (`rHi + rLo = 2^-127`). -/
theorem combine_f139 (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K)
    {perCall coverage : ℝ≥0∞}
    (first : perCall ≤ ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk))
    (second : coverage ≤ (Q : ℝ≥0∞) * rLo) :
    perCall + coverage ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  calc perCall + coverage
      ≤ (Q : ℝ≥0∞) * rHi + (Q : ℝ≥0∞) * rLo :=
        add_le_add (first.trans (precise_budget_f139 Q K enough small charged)) second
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

end ShrincsGolfCandidate.F139_2846.Rates
