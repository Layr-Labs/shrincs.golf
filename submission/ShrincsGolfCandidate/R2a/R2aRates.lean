import ShrincsGolf
import ShrincsGolfCandidate.R2a.Requests

/-!
# R2a per-query rates for radix-5 nodes

R2a reads every node from a full 256-bit answer `v` with words `a0..a3`: the radix-5 digit is
`digit5 v = a2 mod 5` and the node maps of `Requests` are

* `loNode v = (a0, (a1 mod 2^61) + 2^61 d5)`: Merkle nodes and the WOTS digest (125 bits + digit);
* `loNode129 v = (a0, (a1 mod 2^62) + 2^62 (d5 mod 4), d5 / 4)`: chain nodes (126 bits + digit);
* `node129To128 (loNode129 v)`: the projected chain node that V3 uses as a BGS u-tree leaf.

Because `2^64 = 5 q5 + 1`, a digit value has at most `q5 + 1` preimages, so one value of these maps
is hit with probability at most `rHi` (Merkle, projected chain) or `chainMass` (chain). All rates
are exact integer multiples of `unitRisk = 2^-256`:

* `chainMass = (q5 + 1) 2^66 u`;
* `rHi = (q5 + 1) 2^67 u = (8/5)(1 + 2^-62) 2^-128` (also a chain frame: guess + hit);
* `rLo = (2^62 - q5 - 1) 2^67 u = 922337203685477580 / 2^189`, the coverage share; `rHi + rLo = 2^-127`;
* `pairRisk = 3 u`, enough for any pair guess of two radix-5 nodes (at most `2.56 u`).

`combine_r2a` is V3's `combine_precise_budget` with `risk` replaced by `rHi` on the per-call side
and by `rLo` on the coverage side.
-/

namespace ShrincsGolfCandidate.R2a.R2aRates

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests
open scoped ENNReal

/-- `2^-128` (key and advance events at full width). -/
noncomputable abbrev risk : ℝ≥0∞ := ((2 : ℝ≥0∞)^128)⁻¹
/-- `2^-256`, the unit of every R2a rate. -/
noncomputable abbrev unitRisk : ℝ≥0∞ := ((2 : ℝ≥0∞)^256)⁻¹

/-! ### Counting radix-5 points -/

/-- `2^64 = 5 * q5 + 1`. -/
def q5 : Nat := (2 ^ 64 - 1) / 5

theorem q5_spec : 2 ^ 64 = 5 * q5 + 1 := by decide

/-- Answers whose low `b` bits are `X` and whose radix-5 digit (word 2 mod 5) is `d`. -/
def NatPoint (b X d : Nat) (v : BitVec 256) : Prop :=
  v.toNat % 2 ^ b = X ∧ v.toNat / 2 ^ 128 % 2 ^ 64 % 5 = d

instance (b X d : Nat) (v : BitVec 256) : Decidable (NatPoint b X d v) := by
  unfold NatPoint; infer_instance

theorem toNat_split2 (n b : Nat) (hb : b ≤ 128) :
    n = n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ (128 - b) +
      2 ^ (128 - b) * (n / 2 ^ 128 % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 192))) := by
  have h1 := Nat.mod_add_div n (2 ^ b)
  have h2 := Nat.mod_add_div (n / 2 ^ b) (2 ^ (128 - b))
  have h3 := Nat.mod_add_div (n / 2 ^ 128) (2 ^ 64)
  have e1 : n / 2 ^ b / 2 ^ (128 - b) = n / 2 ^ 128 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show b + (128 - b) = 128 by omega]
  have e2 : n / 2 ^ 128 / 2 ^ 64 = n / 2 ^ 192 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [e1] at h2
  rw [e2] at h3
  calc n = n % 2 ^ b + 2 ^ b * (n / 2 ^ b) := h1.symm
    _ = n % 2 ^ b + 2 ^ b * (n / 2 ^ b % 2 ^ (128 - b) + 2 ^ (128 - b) * (n / 2 ^ 128)) := by
        rw [h2]
    _ = _ := by rw [h3]

/-- At most `2^(128 - b) (q5 + 1) 2^64` answers land on one radix-5 point. -/
theorem card_natPoint_le (b X d : Nat) (hb : b ≤ 128) :
    (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card ≤
      2 ^ (128 - b) * (q5 + 1) * 2 ^ 64 := by
  classical
  let f : BitVec 256 → Nat × Nat × Nat := fun v =>
    (v.toNat / 2 ^ b % 2 ^ (128 - b), v.toNat / 2 ^ 128 % 2 ^ 64 / 5, v.toNat / 2 ^ 192)
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v),
      f v ∈ Finset.range (2 ^ (128 - b)) ×ˢ Finset.range (q5 + 1) ×ˢ Finset.range (2 ^ 64) := by
    intro v _
    simp only [Finset.mem_product, Finset.mem_range, f]
    refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ?_, ?_⟩
    · have hw : v.toNat / 2 ^ 128 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
      have := Nat.div_le_div_right (c := 5) (Nat.le_sub_one_of_lt hw)
      unfold q5; omega
    · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← pow_add]
      exact v.isLt
  have hinj : Set.InjOn f
      (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v) : Set (BitVec 256)) := by
    intro v hv w hw hfw
    rw [Finset.mem_coe, Finset.mem_filter] at hv hw
    obtain ⟨-, hvx, hvd⟩ := hv
    obtain ⟨-, hwx, hwd⟩ := hw
    simp only [f, Prod.mk.injEq] at hfw
    obtain ⟨hmid, hq, htop⟩ := hfw
    have hword : v.toNat / 2 ^ 128 % 2 ^ 64 = w.toNat / 2 ^ 128 % 2 ^ 64 := by
      rw [← Nat.mod_add_div (v.toNat / 2 ^ 128 % 2 ^ 64) 5,
        ← Nat.mod_add_div (w.toNat / 2 ^ 128 % 2 ^ 64) 5, hvd, hwd, hq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_split2 v.toNat b hb, toNat_split2 w.toNat b hb, hvx, hwx, hmid, hword, htop]
  calc (Finset.univ.filter (fun v : BitVec 256 => NatPoint b X d v)).card
      ≤ (Finset.range (2 ^ (128 - b)) ×ˢ Finset.range (q5 + 1) ×ˢ Finset.range (2 ^ 64)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 ^ (128 - b) * (q5 + 1) * 2 ^ 64 := by simp [Nat.mul_assoc]

/-! ### The node maps land on single points -/

theorem word_toNat (v : BitVec 256) (s : Nat) (m : Nat) :
    (v.extractLsb' s m).toNat = v.toNat / 2 ^ s % 2 ^ m := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem digit5_eq (v : BitVec 256) : digit5 v = v.toNat / 2 ^ 128 % 2 ^ 64 % 5 := by
  unfold digit5; rw [word_toNat]

private theorem digit5_lt (v : BitVec 256) : digit5 v < 5 := Nat.mod_lt _ (by decide)

/-- A Merkle-form value is one radix-5 point with 125 low bits. -/
theorem loNode_point (v : BitVec 256) (x : Node) (hx : loNode v = x) :
    NatPoint 125 (x.1.toNat + 2 ^ 64 * (x.2.toNat % 2 ^ 61)) (x.2.toNat / 2 ^ 61) v := by
  subst hx
  have hd := digit5_lt v
  have hlo : (v.extractLsb' 64 61).toNat < 2 ^ 61 := (v.extractLsb' 64 61).isLt
  have hsum : (v.extractLsb' 64 61).toNat + 2 ^ 61 * digit5 v < 2 ^ 64 := by omega
  simp only [loNode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, word_toNat, word_toNat]
    rw [show (125 : Nat) = 64 + 61 from rfl, pow_add, Nat.mod_mul]
    simp
  · rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlo, Nat.zero_add, digit5_eq]

/-- A chain-form value is one radix-5 point with 126 low bits. -/
theorem loNode129_point (v : BitVec 256) (x : Node129) (hx : loNode129 v = x) :
    NatPoint 126 (x.1.toNat + 2 ^ 64 * (x.2.1.toNat % 2 ^ 62))
      (x.2.1.toNat / 2 ^ 62 + 4 * x.2.2.toNat) v := by
  subst hx
  have hd := digit5_lt v
  have hlo : (v.extractLsb' 64 62).toNat < 2 ^ 62 := (v.extractLsb' 64 62).isLt
  have hm : digit5 v % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsum : (v.extractLsb' 64 62).toNat + 2 ^ 62 * (digit5 v % 4) < 2 ^ 64 := by omega
  have htop : digit5 v / 4 < 2 := by omega
  simp only [loNode129, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt htop]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, word_toNat, word_toNat]
    rw [show (126 : Nat) = 64 + 62 from rfl, pow_add, Nat.mod_mul]
    simp
  · rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlo, Nat.zero_add, ← digit5_eq]
    omega

/-- A projected chain value (V3's BGS u-tree leaf) is one of two radix-5 points. -/
theorem proj129_point (v : BitVec 256) (x : Node) (hx : node129To128 (loNode129 v) = x) :
    NatPoint 126 (x.1.toNat + 2 ^ 64 * (x.2.toNat % 2 ^ 62)) (x.2.toNat / 2 ^ 62) v ∨
      NatPoint 126 (x.1.toNat + 2 ^ 64 * (x.2.toNat % 2 ^ 62)) (x.2.toNat / 2 ^ 62 + 4) v := by
  have hp := loNode129_point v (loNode129 v) rfl
  have he : (loNode129 v).1 = x.1 ∧ (loNode129 v).2.1 = x.2 := by
    subst hx; exact ⟨rfl, rfl⟩
  rw [he.1, he.2] at hp
  have ht : (loNode129 v).2.2.toNat < 2 := (loNode129 v).2.2.isLt
  rcases (show (loNode129 v).2.2.toNat = 0 ∨ (loNode129 v).2.2.toNat = 1 by omega) with h0 | h1
  · left; rw [h0] at hp; simpa using hp
  · right; rw [h1] at hp; simpa using hp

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

theorem card_mono_le {p q : BitVec 256 → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ v, p v → q v) : (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact h v hv

/-- One Merkle node or WOTS digest value (radix-5 Merkle form). -/
theorem uniform_loNode (x : Node) :
    Pr[fun v : BitVec 256 => loNode v = x | ($ᵗ BitVec 256)] ≤ rHi := by
  refine (prob_le_card _ _ ((card_mono_le (fun v hv => loNode_point v x hv)).trans
    (card_natPoint_le 125 _ _ (by decide)))).trans (le_of_eq ?_)
  unfold rHi; congr 2

/-- One chain node (radix-5 chain form). -/
theorem uniform_loNode129 (x : Node129) :
    Pr[fun v : BitVec 256 => loNode129 v = x | ($ᵗ BitVec 256)] ≤ chainMass := by
  refine (prob_le_card _ _ ((card_mono_le (fun v hv => loNode129_point v x hv)).trans
    (card_natPoint_le 126 _ _ (by decide)))).trans (le_of_eq ?_)
  unfold chainMass; congr 2

/-- One projected chain value (the BGS u-tree leaf form). -/
theorem uniform_proj129 (x : Node) :
    Pr[fun v : BitVec 256 => node129To128 (loNode129 v) = x | ($ᵗ BitVec 256)] ≤ rHi := by
  classical
  let X := x.1.toNat + 2 ^ 64 * (x.2.toNat % 2 ^ 62)
  let r := x.2.toNat / 2 ^ 62
  have hcard : (Finset.univ.filter fun v : BitVec 256 => node129To128 (loNode129 v) = x).card ≤
      (q5 + 1) * 2 ^ 67 := by
    calc (Finset.univ.filter fun v : BitVec 256 => node129To128 (loNode129 v) = x).card
        ≤ (Finset.univ.filter fun v : BitVec 256 => NatPoint 126 X r v ∨ NatPoint 126 X (r + 4) v).card :=
          card_mono_le (fun v hv => proj129_point v x hv)
      _ ≤ (Finset.univ.filter fun v : BitVec 256 => NatPoint 126 X r v).card +
          (Finset.univ.filter fun v : BitVec 256 => NatPoint 126 X (r + 4) v).card := by
          rw [Finset.filter_or]; exact Finset.card_union_le _ _
      _ ≤ 2 ^ (128 - 126) * (q5 + 1) * 2 ^ 64 + 2 ^ (128 - 126) * (q5 + 1) * 2 ^ 64 :=
          Nat.add_le_add (card_natPoint_le 126 X r (by decide)) (card_natPoint_le 126 X (r + 4) (by decide))
      _ = (q5 + 1) * 2 ^ 67 := by ring
  exact (prob_le_card _ _ hcard).trans le_rfl

/-- Guessing a full 256-bit internal root. -/
theorem root_guess (x : BitVec 256) :
    Pr[fun v : BitVec 256 => v = x | ($ᵗ BitVec 256)] ≤ unitRisk := by
  refine (prob_le_card _ 1 ?_).trans (by simp)
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rw [ha, hb]

/-! ### Pair guesses -/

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


/-! ### Raw low 128 bits (public key compare) -/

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

theorem rawNode_point (v : BitVec 256) (x : Node) (hv : rawNode v = x) :
    v.toNat % 2 ^ 128 = x.1.toNat + 2 ^ 64 * x.2.toNat := by
  subst hv
  simp only [rawNode]
  rw [word_toNat, word_toNat, show (128 : Nat) = 64 + 64 from rfl, pow_add, Nat.mod_mul]
  simp

/-- The raw low 128 bits of a uniform answer (the public key compare): `2^-128`. -/
theorem uniform_rawNode (x : Node) :
    Pr[fun v : BitVec 256 => rawNode v = x | ($ᵗ BitVec 256)] ≤ ((2 ^ 128 : Nat) : ℝ≥0∞) * unitRisk := by
  have hc : (Finset.univ.filter (fun v : BitVec 256 => rawNode v = x)).card ≤ 2 ^ 128 :=
    (card_mono_le (fun v hv => rawNode_point v x hv)).trans (card_low_le _)
  exact prob_le_card _ _ hc

end ShrincsGolfCandidate.R2a.R2aRates
