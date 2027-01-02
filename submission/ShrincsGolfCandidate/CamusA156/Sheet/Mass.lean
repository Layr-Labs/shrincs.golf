import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuessResample
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import ShrincsGolfCandidate.CamusText.MathBlocks
-- SPDX-License-Identifier: Apache-2.0

-- SPDX-License-Identifier: Apache-2.0
-- Self-contained probability mass bounds, strike arithmetic rooms, and Proth primality
-- for A156.Flow.prime = 467888254516290384495128474162248548353 = 176 * 2^121 - 150 * 2^64 + 1.

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

noncomputable section

namespace A156.Hazard

open A156.Flow A156.Window A156.R97Bridge
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal NNReal

def fr (a b : ℕ) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)

theorem fr_eq_coe (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    fr a b = (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [fr, ENNReal.coe_div (by exact_mod_cast hb), ENNReal.coe_natCast, ENNReal.coe_natCast]

theorem fr_le_fr {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) : fr a b ≤ fr c d := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, ENNReal.coe_le_coe,
    div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb) (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast h

theorem fr_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    fr a b + fr c d = fr (a * d + b * c) (b * d) := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, fr_eq_coe _ (Nat.mul_ne_zero hb hd), ← ENNReal.coe_add,
    div_add_div _ _ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  push_cast; rfl

theorem card_fiber_mod_le (N M y : ℕ) :
    ((Finset.range N).filter (fun x => x % M = y)).card ≤ N / M + 1 := by
  refine (Finset.card_le_card_of_injOn (fun x => x / M) (t := Finset.range (N / M + 1))
    ?_ ?_).trans (Finset.card_range _).le
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
  · intro x hx z hz hxz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hz hxz
    have hx' := Nat.mod_add_div x M
    have hz' := Nat.mod_add_div z M
    rw [hx.2] at hx'
    rw [hz.2, ← hxz] at hz'
    omega

theorem card_mod_window {k W1 N b : ℕ} (hb : b < W1) (hN : k * W1 ≤ N) :
    ((Finset.range N).filter (fun w => w < k * W1 ∧ w % W1 = b)).card = k := by
  have hW : 0 < W1 := by omega
  have hinj : Function.Injective (fun j : ℕ => b + W1 * j) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hW (by simpa using h)
  have hset : (Finset.range N).filter (fun w => w < k * W1 ∧ w % W1 = b) =
      (Finset.range k).map ⟨fun j => b + W1 * j, hinj⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨-, hwk, hmod⟩
      refine ⟨w / W1, (Nat.div_lt_iff_lt_mul hW).mpr hwk, ?_⟩
      have := Nat.mod_add_div w W1
      rw [hmod] at this
      exact this
    · rintro ⟨j, hj, rfl⟩
      have hlt : b + W1 * j < k * W1 := by
        have : W1 * (j + 1) ≤ W1 * k := Nat.mul_le_mul_left W1 hj
        nlinarith
      refine ⟨by omega, hlt, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [hset, Finset.card_map, Finset.card_range]

theorem card_range_mul_filter (A : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ B : Nat, ((Finset.range (A * B)).filter (fun n => P (n % A) ∧ Q (n / A))).card =
      ((Finset.range A).filter P).card * ((Finset.range B).filter Q).card := by
  intro B
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show A * (B + 1) = A * B + A by ring, Finset.range_add, Finset.filter_union,
      Finset.card_union_of_disjoint]
    · rw [ih, Finset.range_add_one, Finset.filter_insert]
      have himg : (Finset.map (addLeftEmbedding (A * B)) (Finset.range A)).filter
          (fun n => P (n % A) ∧ Q (n / A)) =
          if Q B then (Finset.map (addLeftEmbedding (A * B)) ((Finset.range A).filter P)) else ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hP, hQ⟩
          have hmod : (A * B + a) % A = a := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha
          have hdiv : (A * B + a) / A = B := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
          rw [hmod] at hP; rw [hdiv] at hQ
          rw [if_pos hQ]; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range,
            addLeftEmbedding_apply]
          exact ⟨a, ⟨ha, hP⟩, rfl⟩
        · intro h
          by_cases hQ : Q B
          · rw [if_pos hQ] at h
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, addLeftEmbedding_apply] at h
            obtain ⟨a, ⟨ha, hP⟩, rfl⟩ := h
            have hmod : (A * B + a) % A = a := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha
            have hdiv : (A * B + a) / A = B := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
            exact ⟨⟨a, ha, rfl⟩, by rw [hmod]; exact hP, by rw [hdiv]; exact hQ⟩
          · rw [if_neg hQ] at h; simp at h
      rw [himg]
      by_cases hQ : Q B
      · rw [if_pos hQ, if_pos hQ, Finset.card_map, Finset.card_insert_of_notMem (by simp)]; ring
      · rw [if_neg hQ, if_neg hQ]; simp
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at h1 h2
      obtain ⟨a, _, rfl⟩ := h2.1
      omega

private def bvEmb (n : Nat) : BitVec n ↪ Nat :=
  ⟨BitVec.toNat, fun _ _ h => BitVec.eq_of_toNat_eq h⟩

private theorem map_bvEmb_univ (n : Nat) :
    (Finset.univ : Finset (BitVec n)).map (bvEmb n) = Finset.range (2 ^ n) := by
  ext m
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact x.isLt
  · intro hm
    refine ⟨BitVec.ofNat n m, ?_⟩
    change (BitVec.ofNat n m).toNat = m
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

theorem probEvent_uniform_toNat (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    Pr[fun x : BitVec n => P x.toNat | ($ᵗ BitVec n : ProbComp (BitVec n))] =
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [probEvent_eq_tsum_ite]
  have hcard : Fintype.card (BitVec n) = 2 ^ n := by simp
  simp_rw [probOutput_uniformSample, hcard]
  rw [tsum_fintype]
  have h1 : ∀ x : BitVec n, (if P x.toNat then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (if P x.toNat then 1 else 0) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_mul, fr, div_eq_mul_inv]
  congr 1
  rw [← map_bvEmb_univ, Finset.filter_map, Finset.card_map, Finset.card_filter]
  push_cast; rfl

theorem probEvent_uniform_toNat_le (n : Nat) (P : Nat → Prop) [DecidablePred P] (Q : BitVec n → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → P x.toNat) :
    Pr[Q | ($ᵗ BitVec n : ProbComp (BitVec n))] ≤
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [← probEvent_uniform_toNat n P]
  exact probEvent_mono fun x _ hx => hQ x hx

theorem card_filter_eq_le (A a : Nat) : ((Finset.range A).filter (fun x => x = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy; simp only [Finset.mem_filter] at hx hy; rw [hx.2, hy.2]

theorem card_true (B : Nat) : ((Finset.range B).filter (fun _ : Nat => True)).card = B := by simp

theorem toNat_extract (x : BitVec 256) (s w : Nat) : (x.extractLsb' s w).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem card_low_eq_le (k m a : Nat) :
    ((Finset.range (2 ^ (k + m))).filter (fun n => n % 2 ^ k = a ∧ True)).card ≤ 2 ^ m := by
  rw [pow_add, card_range_mul_filter (2 ^ k) (fun x => x = a) (fun _ => True), card_true]
  calc _ ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (card_filter_eq_le _ _)
    _ = _ := one_mul _

theorem probEvent_uniform_lowBits_le (k m : Nat) (hkm : k + m = 256) (g : Nat) (Q : BitVec 256 → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → x.toNat % 2 ^ k = g) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ k) := by
  refine (probEvent_uniform_toNat_le 256 (fun n => n % 2 ^ k = g ∧ True) Q
    (fun x hx => ⟨hQ x hx, trivial⟩)).trans ?_
  have hc := card_low_eq_le k m g; rw [hkm] at hc
  refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)).trans ?_
  apply fr_le_fr (by positivity) (by positivity)
  rw [← hkm, pow_add, one_mul, Nat.mul_comm]

theorem frac_mass_le (A : Nat) (hA0 : 0 < A) (_hA : A ≤ 2 ^ 64) (k j : Nat) (hkj : k + j = 128)
    (a b : Nat) (Q : BitVec 256 → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q x → x.toNat % 2 ^ k = a ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = b) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (A * 2 ^ k) + fr 1 (2 ^ (k + 64)) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b) Q ?_).trans ?_
  · intro x hx; obtain ⟨h1, h2⟩ := hQ x hx
    exact ⟨by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ 128))]; exact h1, h2⟩
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun a' => a' % 2 ^ k = a)
      (fun m => m % 2 ^ 64 % A = b) (2 ^ 128)
    have hP : ((Finset.range (2 ^ 128)).filter (fun a' => a' % 2 ^ k = a)).card ≤ 2 ^ j := by
      have h := card_low_eq_le k j a; rw [hkj] at h; simpa only [and_true] using h
    have hQc : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card ≤
        (2 ^ 64 / A + 1) * 2 ^ 64 := by
      have h := card_range_mul_filter (2 ^ 64) (fun y => y % A = b) (fun _ => True) (2 ^ 64)
      rw [← pow_add, card_true] at h
      have h' : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card =
          ((Finset.range (2 ^ 64)).filter (fun y => y % A = b)).card * 2 ^ 64 := by
        simpa only [and_true] using h
      rw [h']; exact Nat.mul_le_mul_right _ (card_fiber_mod_le (2 ^ 64) A b)
    have hcard : ((Finset.range (2 ^ 256)).filter
        (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b)).card ≤
        2 ^ j * ((2 ^ 64 / A + 1) * 2 ^ 64) := by
      rw [h256, hc]; exact Nat.mul_le_mul hP hQc
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2 ^ 256) hcard)).trans ?_
    rw [fr_add (by positivity) (by positivity)]
    apply fr_le_fr (by positivity) (by positivity)
    have hq : A * (2 ^ 64 / A) ≤ 2 ^ 64 := Nat.mul_div_le _ _
    have h256' : (2 : Nat) ^ 256 = 2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64 := by
      rw [← pow_add, ← pow_add, ← pow_add, show j + k + 64 + 64 = 256 by omega]
    rw [h256']
    have e : 2 ^ j * ((2 ^ 64 / A + 1) * 2 ^ 64) * (A * 2 ^ k * 2 ^ (k + 64)) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (A * (2 ^ 64 / A) + A) := by rw [pow_add]; ring
    have e2 : (1 * 2 ^ (k + 64) + A * 2 ^ k * 1) * (2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (2 ^ 64 + A) := by rw [pow_add]; ring
    rw [e, e2]; exact Nat.mul_le_mul_left _ (by omega)

theorem frac_red_fields (A k : Nat) (x : BitVec 256) (g : Node)
    (hg : g.toNat = (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k) :
    x.toNat % 2 ^ k = g.toNat % 2 ^ k ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = g.toNat / 2 ^ k := by
  rw [hg, toNat_extract, toNat_extract]
  have hlo : x.toNat / 2 ^ 0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  simp only [pow_zero, Nat.div_one] at hlo ⊢
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

def nodeMass (k : Nat) : ℝ≥0∞ := fr 1 (170 * 2^k) + fr 1 (2^(k+64))
def wotsMass : ℝ≥0∞ := fr 98689 (2^144)
def rootMass : ℝ≥0∞ := fr 1 (2^128)

theorem project_fields (k : Nat) (hk : k ≤ 121) (x : BitVec 256) :
    (project k x).toNat =
      (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % 170) * 2^k := by
  simp only [project, BitVec.toNat_ofNat, toNat_extract, pow_zero, Nat.div_one]
  apply Nat.mod_eq_of_lt
  let q := x.toNat / 2^128 % 2^64 % 170
  calc
    _ < 2^k + q * 2^k := Nat.add_lt_add_right (Nat.mod_lt _ (by positivity)) _
    _ = (1 + q) * 2^k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 170 * 2^121 := Nat.mul_le_mul (by unfold q; omega) (Nat.pow_le_pow_right (by decide) hk)
    _ < _ := by decide

theorem project_mass {k : Nat} (hk : k ≤ 121) (v : Node) :
    Pr[fun x : BitVec 256 => project k x = v | ($ᵗ BitVec 256)] ≤ nodeMass k := by
  apply frac_mass_le 170 (by decide) (by decide) k (128 - k) (by omega)
    (v.toNat % 2^k) (v.toNat / 2^k)
  rintro x rfl
  exact frac_red_fields 170 k x _ (project_fields _ hk x)

theorem root_mass (v : Key) :
    Pr[fun x : BitVec 256 => pkOf x = v | ($ᵗ BitVec 256)] ≤ rootMass := by
  apply probEvent_uniform_lowBits_le 128 128 rfl v.toNat
  rintro x rfl
  simp [pkOf]

def reach (l : Layer) (r c : Nat) (x : BitVec 256) : Prop :=
  below l x ∧ rank l x = r ∧ grant l x = c

private theorem win_size (l : Layer) :
    0 < Codec.carryRad (layerSlot l) * nRanks l ∧
    98689 * (Codec.carryRad (layerSlot l) * nRanks l) ≤ 2^144 := by
  have h : ∀ l : Layer, 0 < Codec.carryRad (layerSlot l) * nRanks l ∧
      98689 * (Codec.carryRad (layerSlot l) * nRanks l) ≤ 2^144 := by decide +kernel
  exact h l

theorem reach_mass (l : Layer) (r c : Nat) :
    Pr[reach l r c | ($ᵗ BitVec 256)] ≤ wotsMass := by
  obtain ⟨hm, cap⟩ := win_size l
  let t := Codec.carryRad (layerSlot l)
  let M := t * nRanks l
  let v := r + c * nRanks l
  let P (i : Nat) := i < 98689 * M ∧ i % M = v
  refine (probEvent_uniform_toNat_le 256 (fun i => P (i % 2^144) ∧ True) _ ?_).trans ?_
  · intro x hx
    obtain ⟨below', hr, hc⟩ := hx
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · unfold below at below'
      rwa [Nat.mul_assoc] at below'
    · change low144 x % (t * nRanks l) = r + c * nRanks l
      unfold rank at hr
      unfold grant at hc
      unfold t
      rw [Nat.mul_comm _ (nRanks l), Nat.mod_mul, hr, hc, Nat.mul_comm (nRanks l)]
  · have eq := card_range_mul_filter (2^144) P (fun _ => True) (2^112)
    rw [← pow_add, card_true] at eq
    have h : ((Finset.range (2^144)).filter P).card ≤ 98689 := by
      by_cases b : v < M
      · exact (card_mod_window b cap).le
      · rw [Finset.filter_false_of_mem fun y _ (a : P y) => b (a.2 ▸ Nat.mod_lt _ hm)]
        exact Nat.zero_le _
    have bound := eq.trans_le (Nat.mul_le_mul_right _ h)
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right (2^256) bound)).trans ?_
    unfold wotsMass
    exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem word_mass (l : Layer) (r c : Nat) (hr : r < nRanks l) :
    Pr[fun x : BitVec 256 => below l x ∧ unrank l (rank l x) = unrank l r ∧ grant l x = c
        | ($ᵗ BitVec 256)] ≤ wotsMass := by
  apply le_trans _ (reach_mass l r c)
  apply probEvent_mono
  intro x _ hx
  exact ⟨hx.1, Usable.unrank_inj l (Nat.mod_lt _ (wots_limits l).1) hr hx.2.1, hx.2.2⟩

def attempts : Nat := 2^21
def pairMass : ℝ≥0∞ := (attempts * nodeMass 120) * (attempts * nodeMass 120)

theorem strike_exact : a156Strike = fr (2^58 + 85) (85 * 2^179) := by
  have h : a156StrikeQ = ((2^58 + 85 : Nat) : ℚ) / ((85 * 2^179 : Nat) : ℚ) := by decide +kernel
  unfold a156Strike ofQ fr
  rw [h, Rat.cast_div, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem nat_price (n a b : Nat) : (n : ℝ≥0∞) * fr a b = fr (n * a) b := by
  unfold fr
  rw [Nat.cast_mul, mul_div_assoc]

theorem half_price (a b : Nat) : fr a b / 2 = fr a (b * 2) := by
  unfold fr
  rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← ENNReal.mul_inv (.inr (by norm_num)) (.inr (by positivity))]

theorem many_price : (attempts : ℝ≥0∞) * nodeMass 120 ≤ fr 1 (2^106) := by
  rw [nodeMass, fr_add (by positivity) (by positivity), nat_price]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem pair_price : pairMass ≤ fr 1 (2^212) := by
  refine (mul_le_mul' many_price many_price).trans (le_of_eq ?_)
  unfold fr
  rw [← ENNReal.mul_div_mul_comm (.inl (by positivity)) (.inl (by finiteness))]
  norm_num

theorem two_price : 2 * pairMass ≤ fr 2 (2^212) := by
  refine (mul_le_mul_right pair_price 2).trans ?_
  unfold fr
  rw [← mul_div_assoc]
  norm_num

theorem dead_room : (2 : ℝ≥0∞)^60 * pairMass ≤ a156Strike := by
  refine (mul_le_mul_right pair_price _).trans ?_
  rw [strike_exact, show ((2 : ℝ≥0∞)^60) = ((2^60 : Nat) : ℝ≥0∞) by rw [Nat.cast_pow, Nat.cast_ofNat], nat_price]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem merkle_room : nodeMass 120 + 2 * pairMass ≤ a156Strike := by
  refine (add_le_add le_rfl two_price).trans ?_
  rw [strike_exact, nodeMass, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem wots_room : wotsMass + 2 * pairMass ≤ a156Strike := by
  refine (add_le_add le_rfl two_price).trans ?_
  rw [strike_exact, wotsMass, fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem half_room : nodeMass 121 + nodeMass 120 ≤ a156Strike + a156Strike / 2 := by
  rw [strike_exact, nodeMass, nodeMass, half_price, fr_add (by positivity) (by positivity),
    fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity),
    fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem root_room : rootMass ≤ a156Strike := by
  rw [strike_exact, rootMass]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem chain_room : nodeMass 121 + nodeMass 121 ≤ a156Strike := by
  rw [strike_exact, nodeMass, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

theorem node120_le_strike : nodeMass 120 ≤ a156Strike :=
  le_self_add.trans merkle_room

theorem wotsMass_le_strike : wotsMass ≤ a156Strike :=
  le_self_add.trans wots_room

theorem input_room (l : Layer) : limit l ≤ attempts := by
  have e : ∀ j : Layer, limit j ≤ attempts := by decide +kernel
  exact e l

def startFiberM : Nat := 2 ^ 1280 / Flow.prime ^ 9
def startFiberMass : ℝ≥0∞ := fr (startFiberM + 1) (startFiberM * Flow.prime)

theorem startFiberMass_le : startFiberMass ≤ fr 1 Flow.prime + fr 1 (2 ^ 248) := by
  have hp_pos : 0 < Flow.prime := by decide
  have hp3 : Flow.prime ^ 3 ≤ 2 ^ 386 := by decide +kernel
  have hp9 : Flow.prime ^ 9 ≤ 2 ^ 1158 := by
    calc Flow.prime ^ 9 = (Flow.prime ^ 3) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (2 ^ 386) ^ 3 := Nat.pow_le_pow_left hp3 3
      _ = 2 ^ 1158 := by rw [← Nat.pow_mul]
  have hM_ge : 2 ^ 122 ≤ startFiberM := by
    unfold startFiberM
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp_pos)]
    calc 2 ^ 122 * Flow.prime ^ 9 ≤ 2 ^ 122 * 2 ^ 1158 := Nat.mul_le_mul_left _ hp9
      _ = 2 ^ 1280 := by rw [← Nat.pow_add]
  have hMpos : 0 < startFiberM := lt_of_lt_of_le (by positivity) hM_ge
  have hMp_pos : startFiberM * Flow.prime ≠ 0 := Nat.mul_ne_zero hMpos.ne' hp_pos.ne'
  have hp128 : 2 ^ 128 ≤ Flow.prime := by decide +kernel
  have h248 : 2 ^ 248 ≤ startFiberM * Flow.prime := calc
    2 ^ 248 ≤ 2 ^ 250 := Nat.pow_le_pow_right (by decide) (by decide)
    _ = 2 ^ 122 * 2 ^ 128 := by rw [← Nat.pow_add]
    _ ≤ startFiberM * Flow.prime := Nat.mul_le_mul hM_ge hp128
  unfold startFiberMass
  have hsplit : fr (startFiberM + 1) (startFiberM * Flow.prime) =
      fr startFiberM (startFiberM * Flow.prime) + fr 1 (startFiberM * Flow.prime) := by
    unfold fr; rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · exact fr_le_fr hMp_pos hp_pos.ne' (by rw [Nat.one_mul])
  · exact fr_le_fr hMp_pos (by positivity) (by rw [Nat.one_mul, Nat.one_mul]; exact h248)

theorem startFiber_room : startFiberMass + nodeMass 121 ≤ a156Strike := by
  have hp_pos : 0 < Flow.prime := by decide
  have hp_bound : fr 1 Flow.prime ≤ fr 1 (170 * 2 ^ 121) + fr 1 (2 ^ 183) := by
    rw [fr_add (by positivity) (by positivity)]
    exact fr_le_fr hp_pos.ne' (by positivity) (by decide +kernel)
  have h248_le : fr 1 (2 ^ 248) ≤ fr 1 (2 ^ 185) :=
    fr_le_fr (by positivity) (by positivity) (by
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 185 ≤ 248))
  have hsum_le : startFiberMass + nodeMass 121 ≤
      (fr 1 (170 * 2 ^ 121) + fr 1 (170 * 2 ^ 121)) +
      (fr 1 (2 ^ 183) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185))) := by
    calc startFiberMass + nodeMass 121
        ≤ (fr 1 Flow.prime + fr 1 (2 ^ 248)) + nodeMass 121 := add_le_add startFiberMass_le le_rfl
      _ ≤ ((fr 1 (170 * 2 ^ 121) + fr 1 (2 ^ 183)) + fr 1 (2 ^ 185)) +
            (fr 1 (170 * 2 ^ 121) + fr 1 (2 ^ 185)) := by
          unfold nodeMass; exact add_le_add (add_le_add hp_bound h248_le) le_rfl
      _ = (fr 1 (170 * 2 ^ 121) + fr 1 (170 * 2 ^ 121)) +
            (fr 1 (2 ^ 183) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185))) := by ac_rfl
  have hdoub1 : fr 1 (170 * 2 ^ 121) + fr 1 (170 * 2 ^ 121) = fr 1 (85 * 2 ^ 121) := by
    rw [fr_add (by positivity) (by positivity)]
    exact le_antisymm
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
  have hdoub2 : fr 1 (2 ^ 183) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185)) ≤ fr 1 (2 ^ 182) := by
    have h185 : fr 1 (2 ^ 185) + fr 1 (2 ^ 185) = fr 1 (2 ^ 184) := by
      rw [fr_add (by positivity) (by positivity)]
      exact le_antisymm
        (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
        (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
    rw [h185, fr_add (by positivity) (by positivity)]
    exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)
  refine (hsum_le.trans (add_le_add (le_of_eq hdoub1) hdoub2)).trans ?_
  rw [strike_exact, fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

private def prothCert : List (Bool × Nat × Nat) := [
  (true, 1, 3),
  (false, 9, 9),
  (true, 81, 243),
  (false, 59049, 59049),
  (true, 3486784401, 10460353203),
  (false, 109418989131512359209, 109418989131512359209),
  (false, 222139699823363745513832786214356002935, 222139699823363745513832786214356002935),
  (true, 219311078425587737053313890252946512289, 205995716709891824887291392277966802146),
  (true, 99646058569796356057114463551476126623, 298938175709389068171343390654428379869),
  (true, 107651125863889390270657032592865176582, 322953377591668170811971097778595529746),
  (true, 335836682774371762810167824043206878144, 103635011189372515885202915167875164990),
  (true, 389820816182562735394900361319646548882, 265587411413945433639400526997194177204),
  (true, 158339660658914328409959320427104782088, 23081463409871598957227682800441611543),
  (true, 14166744219783719986532654981680316146, 42500232659351159959597964945040948438),
  (true, 78994543969837895045040302947196848417, 236983631909513685135120908841590545251),
  (true, 367594547595154756688862833706876556282, 198908605651721497521287944158884199404),
  (true, 279193725538461440646063267749550444141, 385643658048512935665539524767778597702),
  (true, 220750912921753254713779649709590278203, 210315220198388377868688670647898099888),
  (true, 96658067811741787733307613680959450326, 289974203435225363199922841042878350978),
  (true, 447904175402393966234851535835301998121, 439837489073439126159254050544160524921),
  (true, 374579888060448927102160147602299285897, 219864627047604008761179885845152388249),
  (true, 193875105110743520692248224432340533966, 129687796765359175804094394816148867177),
  (true, 247215289167216379572414613023208554312, 289708348934777752444593560588752928215),
  (true, 13936208201469475049190220967818565758, 41808624604408425147570662903455697274),
  (true, 284619145463689626175164622048667434419, 401919917824197492252843587665129568536),
  (true, 371791658126295792179533148626971098806, 211499937245144603993298888919167826976),
  (true, 137772766258806997515648620794793290360, 413318298776420992546945862384379871080),
  (true, 293628715963530080754955447542027100143, 428948629323718855992216064145208565708),
  (true, 203172797920178385403454308610356671079, 157580875193663769937712647350197278516),
  (true, 441227224596846068790959488432405430602, 419806636656795433827577908335470822364),
  (true, 429553381673106609937190203683443477965, 384785107885577057266270054088584964453),
  (true, 27310176798211589129449521766864927921, 81930530394634767388348565300594783763),
  (true, 215401493307007702151921526346979906842, 194266961354151720183114300560066985805),
  (true, 408062765882017495950983541904963790944, 320313260512309715307650068753145903390),
  (true, 41360176415081578811525565449066726036, 124080529245244736434576696347200178108),
  (true, 23673554917798140826198031818824010733, 71020664753394422478594095456472032199),
  (true, 417837679948056049028966010813995400279, 349638002710425374541597475480240731395),
  (true, 273256728250355883530754202082776964693, 367832666184196264319612327767458159358),
  (true, 206894089221304283486036157665319763532, 168744749097041464185458194515086555875),
  (true, 215806466345610277195389143654137153317, 195481880469959445313517152481538725230),
  (true, 330716016549937051072426699107203767168, 88273012516068380671979540359865832062),
  (true, 209238152662308139416557977169089713290, 175776939420053031977023653026396405149),
  (true, 384355288896743419030936596751799866129, 249190829556487484547509233293654128945),
  (true, 431332054210038406620743479952048073355, 390121125496372447316929882894398750623),
  (true, 342574084217101055971922378896835507770, 123847215517560395370466579728761053868),
  (true, 347605075169753964870855322941593832885, 138940188375519122067265411863036029213),
  (true, 91075802428972891978720456322130429220, 273227407286918675936161368966391287660),
  (true, 115036877725751459279744451547134463657, 345110633177254377839233354641403390971),
  (true, 105713351949825849394551525372504655675, 317140055849477548183654576117513967025),
  (true, 15562002105190966409540550296171437508, 46686006315572899228621650888514312524),
  (true, 66743976657761030748410716012587870603, 200231929973283092245232148037763611809),
  (true, 242472106480079325357064562633074561207, 275478800873366589798543409418350948900),
  (true, 327794081965780802170717901998715162734, 79507208763599633966853149034400018760),
  (true, 223396106364596011255788040744413361689, 218250800526916647494713843752367350346),
  (true, 183139269655477562928377002640916913613, 97480290399561302512480729441878006118),
  (false, 335261393524050131234080744907120129097, 335261393524050131234080744907120129097),
  (true, 378355014077153238157415115891568312918, 231190005097716941926944790712959469312),
  (true, 335549653521777172453760276465144232790, 102773923431588744815980272433687228928),
  (true, 126754439867539281045276735164492965608, 380263319602617843135830205493478896824),
  (false, 294922796628963388268016047337991653426, 294922796628963388268016047337991653426),
  (false, 117340990289686549669492985979343304196, 117340990289686549669492985979343304196),
  (false, 61517818915915439765633771130620144763, 61517818915915439765633771130620144763),
  (true, 182572409048874477818337829760342741852, 95779708579752047182363210800155490835),
  (true, 125094154633322688125697327544947436313, 375282463899968064377091982634842308939),
  (false, 232201705428620434164858126742748302535, 232201705428620434164858126742748302535),
  (false, 226963918417053833607463766077138176280, 226963918417053833607463766077138176280),
  (false, 120478352998914592744147034325010544548, 120478352998914592744147034325010544548),
  (false, 229931397312512173322566767531176464436, 229931397312512173322566767531176464436),
  (false, 59138595861699642805380693750527948958, 59138595861699642805380693750527948958),
  (false, 442788731869636763778611047853588830019, 442788731869636763778611047853588830019),
  (false, 325466259555233698000870006815960585730, 325466259555233698000870006815960585730),
  (false, 6971449995643959242714093911122242665, 6971449995643959242714093911122242665),
  (false, 447401177395142649613004702387832584024, 447401177395142649613004702387832584024),
  (false, 449479063709006422610630579232696231223, 449479063709006422610630579232696231223),
  (false, 275769091454068150073552911827496621283, 275769091454068150073552911827496621283),
  (false, 417105494972465410207982041434646446133, 417105494972465410207982041434646446133),
  (false, 162915895227140252673953824036722434927, 162915895227140252673953824036722434927),
  (false, 114579773975292399154942711797666081106, 114579773975292399154942711797666081106),
  (false, 250999195303179093509285983783659541898, 250999195303179093509285983783659541898),
  (false, 419489387050718582129237883950185056769, 419489387050718582129237883950185056769),
  (false, 103862950507915691220042384246590223851, 103862950507915691220042384246590223851),
  (false, 434829442041301715157393911224480279350, 434829442041301715157393911224480279350),
  (false, 345586885633509164793803001089670580903, 345586885633509164793803001089670580903),
  (false, 317961960001752104916539729894137010343, 317961960001752104916539729894137010343),
  (false, 270329420321751989820912651459096575805, 270329420321751989820912651459096575805),
  (false, 167412986947528635741537407761993658523, 167412986947528635741537407761993658523),
  (false, 441620957814475308343413144825899706512, 441620957814475308343413144825899706512),
  (false, 423064750303126711728502243657927043310, 423064750303126711728502243657927043310),
  (false, 215430612874188098426472546930182308871, 215430612874188098426472546930182308871),
  (false, 179791392866449348913752382480645789830, 179791392866449348913752382480645789830),
  (false, 418747970193548706710874809865365249610, 418747970193548706710874809865365249610),
  (false, 147170138609051939331292877989069449880, 147170138609051939331292877989069449880),
  (false, 451258104563275959143301817427332536175, 451258104563275959143301817427332536175),
  (false, 141146788072530149055884740475229512680, 141146788072530149055884740475229512680),
  (false, 110595077208547644781432879129619888291, 110595077208547644781432879129619888291),
  (false, 88358419431938597868924367803454253937, 88358419431938597868924367803454253937),
  (false, 161830529259892482018794455764207735214, 161830529259892482018794455764207735214),
  (false, 260346852640585636500739561936816007222, 260346852640585636500739561936816007222),
  (false, 269613784187470182428735710226182326520, 269613784187470182428735710226182326520),
  (false, 388209937351416593632852026139876630242, 388209937351416593632852026139876630242),
  (false, 286854574187272343145054790429080241743, 286854574187272343145054790429080241743),
  (false, 221100055054721721079029364017171650681, 221100055054721721079029364017171650681),
  (false, 364944631522006657476468724145665992648, 364944631522006657476468724145665992648),
  (false, 279091683510054279619596281520848873241, 279091683510054279619596281520848873241),
  (false, 179156331018979641676061391643926304275, 179156331018979641676061391643926304275),
  (false, 257009474264658426565580967297944419599, 257009474264658426565580967297944419599),
  (false, 333428388351475780829754883548092960304, 333428388351475780829754883548092960304),
  (false, 350888312264919815249807880441783561349, 350888312264919815249807880441783561349),
  (false, 144055566455611698957807451560282208745, 144055566455611698957807451560282208745),
  (false, 323981658363627737577563311806937512239, 323981658363627737577563311806937512239),
  (false, 435301731620041231463100256111640282785, 435301731620041231463100256111640282785),
  (false, 152653270423720091153309184862168131051, 152653270423720091153309184862168131051),
  (false, 450921384483974175144703509884774704678, 450921384483974175144703509884774704678),
  (false, 155221919305814851005763783516383019178, 155221919305814851005763783516383019178),
  (false, 35928694814751720693899953070709213200, 35928694814751720693899953070709213200),
  (false, 268162794261781571847954494499881730827, 268162794261781571847954494499881730827),
  (false, 42371773332708033522115540894439291100, 42371773332708033522115540894439291100),
  (false, 5771747890381534382382887258546189528, 5771747890381534382382887258546189528),
  (false, 408292453387898651234402856577993377946, 408292453387898651234402856577993377946),
  (false, 418495648865618650385254195489847341477, 418495648865618650385254195489847341477),
  (false, 98070718257434286045567214180259358609, 98070718257434286045567214180259358609),
  (false, 131592330185756699796892191443767946101, 131592330185756699796892191443767946101),
  (false, 262985143946337756322358693012705128194, 262985143946337756322358693012705128194),
  (false, 438043506463643305154932041307808236430, 438043506463643305154932041307808236430),
  (false, 119422781669142280965043212671235451657, 119422781669142280965043212671235451657),
  (false, 59086178270119258180739676854702383566, 59086178270119258180739676854702383566),
  (false, 86426049557863653734794707841425319236, 86426049557863653734794707841425319236),
  (false, 451937518566871386272650278480872734720, 451937518566871386272650278480872734720)
]
private def checkProthSteps : Nat → Nat → List (Bool × Nat × Nat) → Bool
  | acc, exp, [] => (acc == Flow.prime - 1) && (exp == (Flow.prime - 1) / 2)
  | acc, exp, (b, a2, an) :: rest =>
    (a2 == (acc * acc) % Flow.prime) &&
    (an == (if b then (a2 * 3) % Flow.prime else a2)) &&
    checkProthSteps an (2 * exp + if b then 1 else 0) rest

private theorem checkProthSteps_sound :
    ∀ (steps : List (Bool × Nat × Nat)) (acc exp : Nat),
      acc = 3 ^ exp % Flow.prime →
      checkProthSteps acc exp steps = true →
      3 ^ ((Flow.prime - 1) / 2) % Flow.prime = Flow.prime - 1
  | [], acc, exp, hacc, hchk => by
    unfold checkProthSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [← hchk.2, ← hacc, hchk.1]
  | (b, a2, an) :: rest, acc, exp, hacc, hchk => by
    unfold checkProthSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨ha2, han⟩, hrest⟩ := hchk
    refine checkProthSteps_sound rest an (2 * exp + if b then 1 else 0) ?_ hrest
    rw [han, ha2, hacc]
    have hsq : (3 ^ exp % Flow.prime * (3 ^ exp % Flow.prime)) % Flow.prime =
        3 ^ (2 * exp) % Flow.prime := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    cases b
    · simp
    · simp only [↓reduceIte]
      rw [Nat.mod_mul_mod, pow_add, pow_one]

private theorem proth_pow_eq : 3 ^ ((Flow.prime - 1) / 2) % Flow.prime = Flow.prime - 1 :=
  checkProthSteps_sound prothCert 1 0 (by decide) (by decide +kernel)

private theorem prime_dvd_flow_prime_gt {q : Nat} (hq : Nat.Prime q) (hdvd : q ∣ Flow.prime) :
    2 ^ 65 < q := by
  have _ : Fact (Nat.Prime q) := ⟨hq⟩
  have hodd_q : q ≠ 2 := by
    intro h2; subst h2
    have : ¬ (2 ∣ Flow.prime) := by decide
    exact this hdvd
  have h3_ne : ((3 : ZMod q)) ≠ 0 := by
    intro h30
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h30)
    have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq3
    subst hq_eq
    have : ¬ (3 ∣ Flow.prime) := by decide
    exact this hdvd
  let u : (ZMod q)ˣ := Units.mk0 (3 : ZMod q) h3_ne
  have hm : (Flow.prime - 1) / 2 = 12249790986447748835 * 2 ^ 64 := by decide
  have hpow_neg1 : ((3 : ZMod q)) ^ ((Flow.prime - 1) / 2) = -1 := by
    have hmod : Flow.prime ∣ 3 ^ ((Flow.prime - 1) / 2) + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, proth_pow_eq]
      decide
    have hqdvd : q ∣ 3 ^ ((Flow.prime - 1) / 2) + 1 := dvd_trans hdvd hmod
    have hz : ((3 ^ ((Flow.prime - 1) / 2) + 1 : Nat) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hu_half : u ^ (12249790986447748835 * 2 ^ 64) = -1 := by
    apply Units.ext
    simpa [u, hm] using hpow_neg1
  have hu_full : u ^ (12249790986447748835 * 2 ^ 65) = 1 := by
    have h2 : 12249790986447748835 * 2 ^ 65 = (12249790986447748835 * 2 ^ 64) * 2 := by ring
    rw [h2, pow_mul, hu_half]; norm_num
  have hord_dvd : orderOf u ∣ 12249790986447748835 * 2 ^ 65 := orderOf_dvd_of_pow_eq_one hu_full
  have hord_ndvd : ¬ (orderOf u ∣ 12249790986447748835 * 2 ^ 64) := by
    intro hd
    have h1 : u ^ (12249790986447748835 * 2 ^ 64) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hu_half] at h1
    have h1z : ((-1 : ZMod q)) = (1 : ZMod q) := congrArg Units.val h1
    have h2z : ((2 : Nat) : ZMod q) = 0 := by
      have h11 : (1 : ZMod q) + 1 = 0 := by
        have := congrArg (fun x => x + 1) h1z
        simpa using this.symm
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    exact hodd_q ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
  have h2_65_dvd : 2 ^ 65 ∣ orderOf u := by
    have hcop : Nat.Coprime (2 ^ 65) 12249790986447748835 := by decide
    have hord_pos : 0 < orderOf u := orderOf_pos u
    set v := (orderOf u).factorization 2
    have hv_lt_or : v ≤ 64 ∨ 65 ≤ v := by omega
    rcases hv_lt_or with hle | hge
    · exfalso
      apply hord_ndvd
      rw [← Nat.factorization_le_iff_dvd hord_pos.ne' (by positivity)]
      intro r
      have hfull_le := (Nat.factorization_le_iff_dvd hord_pos.ne' (by positivity)).mpr hord_dvd r
      by_cases hr2 : r = 2
      · subst hr2
        have hfac : (12249790986447748835 * 2 ^ 64).factorization 2 = 64 := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          have hodd : ¬ (2 ∣ 12249790986447748835) := by decide
          rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add]
        rw [hfac]; exact hle
      · have hfac1 : (12249790986447748835 * 2 ^ 65).factorization r =
            (12249790986447748835).factorization r := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, add_zero]
        have hfac2 : (12249790986447748835 * 2 ^ 64).factorization r =
            (12249790986447748835).factorization r := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, add_zero]
        rw [hfac2]; rwa [hfac1] at hfull_le
    · exact dvd_trans (pow_dvd_pow 2 hge) (Nat.ordProj_dvd (orderOf u) 2)
  have hord_dvd_q : orderOf u ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
    rw [← hcard]
    exact orderOf_dvd_card
  have h2_65_dvd_q : 2 ^ 65 ∣ q - 1 := dvd_trans h2_65_dvd hord_dvd_q
  have hq_sub_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle : 2 ^ 65 ≤ q - 1 := Nat.le_of_dvd hq_sub_pos h2_65_dvd_q
  omega

theorem flow_prime_prime : Nat.Prime Flow.prime := by
  by_contra hnp
  have hp1 : 1 < Flow.prime := by decide
  have hp_ne1 : Flow.prime ≠ 1 := by decide
  let q := Flow.prime.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hp_ne1
  have hq_dvd : q ∣ Flow.prime := Nat.minFac_dvd Flow.prime
  have hq_gt : 2 ^ 65 < q := prime_dvd_flow_prime_gt hq_prime hq_dvd
  have hq_sq_le : q * q ≤ Flow.prime := by
    have hle := Nat.minFac_sq_le_self (by decide : 0 < Flow.prime) hnp
    simpa [sq] using hle
  have hpow_gt : Flow.prime < 2 ^ 65 * 2 ^ 65 := by decide
  have hmul : 2 ^ 65 * 2 ^ 65 < q * q := Nat.mul_lt_mul_of_lt_of_lt hq_gt hq_gt
  omega

end A156.Hazard

