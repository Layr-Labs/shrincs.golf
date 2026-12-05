import ShrincsGolfCandidate.V3.BlindCore

/-!
# R2a per-query rates for radix-5 nodes

R2a reads every node from a full 256-bit answer `v`: the low `b` bits (`b = 126` for chain
nodes, `b = 125` for Merkle nodes and the WOTS digest) and the radix-5 digit
`d5 v = (bits 192..255 of v) mod 5`. Because `2^64 = 5 q5 + 1`, the digit `0` has one extra
preimage, so a single value is hit with probability at most `(q5 + 1) / 2^(64 + b)`.

All rates are exact integer multiples of `unitRisk = 2^-256`:

* `chainMass = (q5 + 1) 2^66 u`: one chain node (126 bits + digit);
* `rHi = (q5 + 1) 2^67 u = (8/5)(1 + 2^-62) 2^-128`: one Merkle node or WOTS digest point,
  and also a chain frame (guess + hit = 2 chainMass);
* `rLo = (2^62 - q5 - 1) 2^67 u`: what is left of `2^-127` for coverage;
* `pairRisk = 3 u`: any pair guess of two radix-5 nodes (at most `2.56 u`).

`combine_r2a` is V3's `combine_precise_budget` with `risk` replaced by `rHi` on the per-call side
and by `rLo` on the coverage side.
-/

namespace ShrincsGolfCandidate.V3.R2aRates

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BlindCore (risk unitRisk)
open scoped ENNReal

/-! ### The radix-5 digit -/

/-- `2^64 = 5 * q5 + 1`. -/
def q5 : Nat := (2 ^ 64 - 1) / 5

theorem q5_spec : 2 ^ 64 = 5 * q5 + 1 := by decide

/-- The radix-5 digit of an answer: bits `192..255` modulo `5`. -/
def digit5 (v : BitVec 256) : Nat := (v.extractLsb' 192 64).toNat % 5

/-- A radix-5 node point: the low `b` bits and the digit. -/
def Point (b : Nat) (v : BitVec 256) (x : BitVec b) (d : Nat) : Prop :=
  v.extractLsb' 0 b = x ∧ digit5 v = d

instance (b : Nat) (v : BitVec 256) (x : BitVec b) (d : Nat) : Decidable (Point b v x d) := by
  unfold Point; infer_instance

theorem toNat_split (n b : Nat) (hb : b ≤ 192) :
    n = n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ (192 - b) + 2 ^ (192 - b) * (n / 2 ^ 192)) := by
  have h1 := Nat.mod_add_div n (2 ^ b)
  have h2 := Nat.mod_add_div (n / 2 ^ b) (2 ^ (192 - b))
  have h3 : n / 2 ^ b / 2 ^ (192 - b) = n / 2 ^ 192 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show b + (192 - b) = 192 by omega]
  rw [h3] at h2
  calc n = n % 2 ^ b + 2 ^ b * (n / 2 ^ b) := h1.symm
    _ = n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ (192 - b) + 2 ^ (192 - b) * (n / 2 ^ 192)) := by
        rw [h2]

/-- At most `2^(192 - b) (q5 + 1)` answers land on one radix-5 point. -/
theorem card_point_le (b : Nat) (hb : b ≤ 192) (x : BitVec b) (d : Nat) :
    (Finset.univ.filter (fun v : BitVec 256 => Point b v x d)).card ≤ 2 ^ (192 - b) * (q5 + 1) := by
  classical
  let f : BitVec 256 → Nat × Nat := fun v => (v.toNat / 2 ^ b % 2 ^ (192 - b), v.toNat / 2 ^ 192 / 5)
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitVec 256 => Point b v x d),
      f v ∈ Finset.range (2 ^ (192 - b)) ×ˢ Finset.range (q5 + 1) := by
    intro v _
    simp only [Finset.mem_product, Finset.mem_range, f]
    refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ?_⟩
    have hv : v.toNat / 2 ^ 192 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
      exact v.isLt
    have := Nat.div_le_div_right (c := 5) (Nat.le_sub_one_of_lt hv)
    unfold q5; omega
  have hinj : Set.InjOn f (Finset.univ.filter (fun v : BitVec 256 => Point b v x d) : Set (BitVec 256)) := by
    intro v hv w hw hfw
    rw [Finset.mem_coe, Finset.mem_filter] at hv hw
    obtain ⟨-, hvx, hvd⟩ := hv
    obtain ⟨-, hwx, hwd⟩ := hw
    unfold digit5 at hvd hwd
    simp only [f, Prod.mk.injEq] at hfw
    obtain ⟨hmid, htopq⟩ := hfw
    have hlow : v.toNat % 2 ^ b = w.toNat % 2 ^ b := by
      have e1 := congrArg BitVec.toNat hvx
      have e2 := congrArg BitVec.toNat hwx
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at e1 e2
      rw [e1, e2]
    have htopv : (v.extractLsb' 192 64).toNat = v.toNat / 2 ^ 192 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
      exact v.isLt
    have htopw : (w.extractLsb' 192 64).toNat = w.toNat / 2 ^ 192 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
      exact w.isLt
    rw [htopv] at hvd
    rw [htopw] at hwd
    have htop : v.toNat / 2 ^ 192 = w.toNat / 2 ^ 192 := by
      rw [← Nat.mod_add_div (v.toNat / 2 ^ 192) 5, ← Nat.mod_add_div (w.toNat / 2 ^ 192) 5,
        hvd, hwd, htopq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_split v.toNat b hb, toNat_split w.toNat b hb, hlow, hmid, htop]
  calc (Finset.univ.filter (fun v : BitVec 256 => Point b v x d)).card
      ≤ (Finset.range (2 ^ (192 - b)) ×ˢ Finset.range (q5 + 1)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 ^ (192 - b) * (q5 + 1) := by simp

/-! ### Rates as integer multiples of `unitRisk = 2^-256` -/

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

noncomputable def chainMass : ℝ≥0∞ := (((q5 + 1) * 2 ^ 66 : Nat) : ℝ≥0∞) * unitRisk
noncomputable def rHi : ℝ≥0∞ := (((q5 + 1) * 2 ^ 67 : Nat) : ℝ≥0∞) * unitRisk
noncomputable def rLo : ℝ≥0∞ := (((2 ^ 62 - (q5 + 1)) * 2 ^ 67 : Nat) : ℝ≥0∞) * unitRisk
noncomputable def pairRisk : ℝ≥0∞ := ((3 : Nat) : ℝ≥0∞) * unitRisk

theorem nat_mul_unit_le {a b : Nat} (h : a ≤ b) :
    (a : ℝ≥0∞) * unitRisk ≤ (b : ℝ≥0∞) * unitRisk :=
  mul_le_mul' (by exact_mod_cast h) le_rfl

theorem nat_mul_unit_add (a b : Nat) :
    (a : ℝ≥0∞) * unitRisk + (b : ℝ≥0∞) * unitRisk = ((a + b : Nat) : ℝ≥0∞) * unitRisk := by
  rw [← add_mul, Nat.cast_add]

theorem chainMass_add : chainMass + chainMass = rHi := by
  unfold chainMass rHi
  rw [nat_mul_unit_add]
  congr 2

/-- The two sides of the linear split fill `2^-127` exactly. -/
theorem rHi_add_rLo : rHi + rLo = ((2 : ℝ≥0∞) ^ 127)⁻¹ := by
  unfold rHi rLo
  rw [nat_mul_unit_add, inv_pow_eq 127 (by decide)]
  congr 2

theorem risk_le_rHi : risk ≤ rHi := by
  rw [risk_eq]; unfold rHi
  exact nat_mul_unit_le (by unfold q5; decide)

theorem unitRisk_le_rHi : unitRisk ≤ rHi := by
  unfold rHi
  calc unitRisk = ((1 : Nat) : ℝ≥0∞) * unitRisk := by simp
    _ ≤ _ := nat_mul_unit_le (by unfold q5; decide)

theorem chainMass_le_rHi : chainMass ≤ rHi := by
  rw [← chainMass_add]; exact le_add_self

/-- `rLo` is `(2/5) 2^-128 - (8/5) 2^-190`: the coverage target for the BGS certificate. -/
theorem rLo_numerator : (2 ^ 62 - (q5 + 1)) * 2 ^ 67 = 922337203685477580 * 2 ^ 67 := by
  unfold q5; decide

/-! ### Single points -/

private theorem card_bitvec256 : (Fintype.card (BitVec 256) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
  rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]

theorem prob_le_card (p : BitVec 256 → Prop) [DecidablePred p] (n : Nat)
    (hcard : (Finset.univ.filter p).card ≤ n) :
    Pr[p | ($ᵗ BitVec 256)] ≤ (n : ℝ≥0∞) * unitRisk := by
  rw [probEvent_uniformSample, card_bitvec256, div_eq_mul_inv]
  exact mul_le_mul' (by exact_mod_cast hcard) le_rfl

/-- One radix-5 point with `b` low bits. -/
theorem point_mass (b : Nat) (hb : b ≤ 192) (x : BitVec b) (d : Nat) :
    Pr[fun v : BitVec 256 => Point b v x d | ($ᵗ BitVec 256)] ≤
      ((2 ^ (192 - b) * (q5 + 1) : Nat) : ℝ≥0∞) * unitRisk :=
  prob_le_card _ _ (card_point_le b hb x d)

/-- One chain node (126 bits + digit). -/
theorem chain_point (x : BitVec 126) (d : Nat) :
    Pr[fun v : BitVec 256 => Point 126 v x d | ($ᵗ BitVec 256)] ≤ chainMass := by
  refine (point_mass 126 (by decide) x d).trans (le_of_eq ?_)
  unfold chainMass; congr 2

/-- One Merkle node or WOTS digest point (125 bits + digit). -/
theorem merkle_point (x : BitVec 125) (d : Nat) :
    Pr[fun v : BitVec 256 => Point 125 v x d | ($ᵗ BitVec 256)] ≤ rHi := by
  refine (point_mass 125 (by decide) x d).trans (le_of_eq ?_)
  unfold rHi; congr 2

/-- Guessing a full 256-bit internal root. -/
theorem root_guess (x : BitVec 256) :
    Pr[fun v : BitVec 256 => v = x | ($ᵗ BitVec 256)] ≤ unitRisk := by
  refine (prob_le_card _ 1 ?_).trans (by simp)
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rw [ha, hb]

/-! ### Pair guesses -/

theorem unit_mul_unit : unitRisk * unitRisk = ((2 : ℝ≥0∞) ^ 256)⁻¹ * unitRisk := rfl

theorem nat_unit_mul_le (a b : Nat) (c : Nat) (h : a * b ≤ c * 2 ^ 256) :
    ((a : ℝ≥0∞) * unitRisk) * ((b : ℝ≥0∞) * unitRisk) ≤ (c : ℝ≥0∞) * unitRisk := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc ((a : ℝ≥0∞) * unitRisk) * ((b : ℝ≥0∞) * unitRisk)
      = ((a * b : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ * unitRisk := by
        rw [Nat.cast_mul]; change _ = _ * ((2 : ℝ≥0∞) ^ 256)⁻¹ * ((2 : ℝ≥0∞) ^ 256)⁻¹; ring
    _ ≤ ((c * 2 ^ 256 : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ * unitRisk := by
        gcongr
    _ = (c : ℝ≥0∞) * unitRisk := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc (c : ℝ≥0∞),
          ENNReal.mul_inv_cancel (pow_ne_zero _ h2) (ENNReal.pow_ne_top ht), mul_one]

theorem rHi_mul_rHi : rHi * rHi ≤ pairRisk := by
  unfold rHi pairRisk
  exact nat_unit_mul_le _ _ _ (by unfold q5; decide)

theorem chainMass_mul_rHi : chainMass * rHi ≤ pairRisk := by
  unfold chainMass rHi pairRisk
  exact nat_unit_mul_le _ _ _ (by unfold q5; decide)

theorem chainMass_mul_chainMass : chainMass * chainMass ≤ pairRisk := by
  unfold chainMass pairRisk
  exact nat_unit_mul_le _ _ _ (by unfold q5; decide)

/-! ### The R2a budget combination -/

/-- V3's `precise_budget` with `rHi` and `pairRisk`: the per-call charge of every non-keygen call
fits in `Q * rHi` once the keygen calls pay for the pair-guess allowance. -/
theorem precise_budget_r2a (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K) :
    ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk) ≤ (Q : ℝ≥0∞) * rHi := by
  have steps : ((Q - K : Nat) : ℝ≥0∞) ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) := by
    exact_mod_cast (show Q - K ≤ 2 ^ 128 by omega)
  have allowance : ((Q - K : Nat) : ℝ≥0∞) * pairRisk ≤ (K : ℝ≥0∞) * rHi := by
    calc ((Q - K : Nat) : ℝ≥0∞) * pairRisk ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) * pairRisk :=
          mul_le_mul' steps le_rfl
      _ = ((2 ^ 128 * 3 : Nat) : ℝ≥0∞) * unitRisk := by
          unfold pairRisk; rw [← mul_assoc, ← Nat.cast_mul]
      _ ≤ ((2 * ((q5 + 1) * 2 ^ 67) : Nat) : ℝ≥0∞) * unitRisk := nat_mul_unit_le (by unfold q5; decide)
      _ = (2 : ℝ≥0∞) * rHi := by unfold rHi; rw [Nat.cast_mul, mul_assoc]; rfl
      _ ≤ (K : ℝ≥0∞) * rHi := mul_le_mul' (by exact_mod_cast charged) le_rfl
  calc ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk)
      = ((Q - K : Nat) : ℝ≥0∞) * rHi + ((Q - K : Nat) : ℝ≥0∞) * pairRisk := mul_add _ _ _
    _ ≤ ((Q - K : Nat) : ℝ≥0∞) * rHi + (K : ℝ≥0∞) * rHi := add_le_add le_rfl allowance
    _ = (Q : ℝ≥0∞) * rHi := by
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel enough]

/-- The R2a security combination: per-call charges at `rHi` (+ pair guesses) and the coverage
expectation at `rLo` give `Q / 2^127`. -/
theorem combine_r2a (Q K : Nat) (enough : K ≤ Q) (small : Q < 2 ^ 127) (charged : 2 ≤ K)
    {perCall coverage : ℝ≥0∞}
    (first : perCall ≤ ((Q - K : Nat) : ℝ≥0∞) * (rHi + pairRisk))
    (second : coverage ≤ (Q : ℝ≥0∞) * rLo) :
    perCall + coverage ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  calc perCall + coverage ≤ (Q : ℝ≥0∞) * rHi + (Q : ℝ≥0∞) * rLo :=
        add_le_add (first.trans (precise_budget_r2a Q K enough small charged)) second
    _ = (Q : ℝ≥0∞) / 2 ^ 127 := by
        rw [← mul_add, rHi_add_rLo, div_eq_mul_inv]

end ShrincsGolfCandidate.V3.R2aRates
