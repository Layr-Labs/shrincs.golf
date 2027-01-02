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

def nodeMass (k : Nat) : ℝ≥0∞ := fr 1 (176 * 2^k) + fr 1 (2^(k+64))
def wotsMass : ℝ≥0∞ := fr 95325 (2^144)
def rootMass : ℝ≥0∞ := fr 1 (2^128)

theorem project_fields (k : Nat) (hk : k ≤ 121) (x : BitVec 256) :
    (project k x).toNat =
      (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % 176) * 2^k := by
  simp only [project, BitVec.toNat_ofNat, toNat_extract, pow_zero, Nat.div_one]
  apply Nat.mod_eq_of_lt
  let q := x.toNat / 2^128 % 2^64 % 176
  calc
    _ < 2^k + q * 2^k := Nat.add_lt_add_right (Nat.mod_lt _ (by positivity)) _
    _ = (1 + q) * 2^k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 176 * 2^121 := Nat.mul_le_mul (by unfold q; omega) (Nat.pow_le_pow_right (by decide) hk)
    _ < _ := by decide

theorem project_mass {k : Nat} (hk : k ≤ 121) (v : Node) :
    Pr[fun x : BitVec 256 => project k x = v | ($ᵗ BitVec 256)] ≤ nodeMass k := by
  apply frac_mass_le 176 (by decide) (by decide) k (128 - k) (by omega)
    (v.toNat % 2^k) (v.toNat / 2^k)
  rintro x rfl
  exact frac_red_fields 176 k x _ (project_fields _ hk x)

theorem root_mass (v : Key) :
    Pr[fun x : BitVec 256 => pkOf x = v | ($ᵗ BitVec 256)] ≤ rootMass := by
  apply probEvent_uniform_lowBits_le 128 128 rfl v.toNat
  rintro x rfl
  simp [pkOf]

def reach (l : Layer) (r c : Nat) (x : BitVec 256) : Prop :=
  below l x ∧ rank l x = r ∧ grant l x = c

private theorem win_size (l : Layer) :
    0 < Codec.carryRad (layerSlot l) * nRanks l ∧
    95325 * (Codec.carryRad (layerSlot l) * nRanks l) ≤ 2^144 := by
  have h : ∀ l : Layer, 0 < Codec.carryRad (layerSlot l) * nRanks l ∧
      95325 * (Codec.carryRad (layerSlot l) * nRanks l) ≤ 2^144 := by decide +kernel
  exact h l

theorem reach_mass (l : Layer) (r c : Nat) :
    Pr[reach l r c | ($ᵗ BitVec 256)] ≤ wotsMass := by
  obtain ⟨hm, cap⟩ := win_size l
  let t := Codec.carryRad (layerSlot l)
  let M := t * nRanks l
  let v := r + c * nRanks l
  let P (i : Nat) := i < 95325 * M ∧ i % M = v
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
    have h : ((Finset.range (2^144)).filter P).card ≤ 95325 := by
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

theorem strike_exact : a156Strike = fr (2^55 + 11) (11 * 2^179) := by
  have h : a156StrikeQ = ((2^55 + 11 : Nat) : ℚ) / ((11 * 2^179 : Nat) : ℚ) := by decide +kernel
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
  have hp_bound : fr 1 Flow.prime ≤ fr 1 (176 * 2 ^ 121) + fr 1 (2 ^ 184) := by
    rw [fr_add (by positivity) (by positivity)]
    exact fr_le_fr hp_pos.ne' (by positivity) (by decide +kernel)
  have h248_le : fr 1 (2 ^ 248) ≤ fr 1 (2 ^ 185) :=
    fr_le_fr (by positivity) (by positivity) (by
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 185 ≤ 248))
  have hsum_le : startFiberMass + nodeMass 121 ≤
      (fr 1 (176 * 2 ^ 121) + fr 1 (176 * 2 ^ 121)) +
      (fr 1 (2 ^ 184) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185))) := by
    calc startFiberMass + nodeMass 121
        ≤ (fr 1 Flow.prime + fr 1 (2 ^ 248)) + nodeMass 121 := add_le_add startFiberMass_le le_rfl
      _ ≤ ((fr 1 (176 * 2 ^ 121) + fr 1 (2 ^ 184)) + fr 1 (2 ^ 185)) +
            (fr 1 (176 * 2 ^ 121) + fr 1 (2 ^ 185)) := by
          unfold nodeMass; exact add_le_add (add_le_add hp_bound h248_le) le_rfl
      _ = (fr 1 (176 * 2 ^ 121) + fr 1 (176 * 2 ^ 121)) +
            (fr 1 (2 ^ 184) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185))) := by ac_rfl
  have hdoub1 : fr 1 (176 * 2 ^ 121) + fr 1 (176 * 2 ^ 121) = fr 1 (88 * 2 ^ 121) := by
    rw [fr_add (by positivity) (by positivity)]
    exact le_antisymm
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
  have hdoub2 : fr 1 (2 ^ 184) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185)) = fr 1 (2 ^ 183) := by
    have h185 : fr 1 (2 ^ 185) + fr 1 (2 ^ 185) = fr 1 (2 ^ 184) := by
      rw [fr_add (by positivity) (by positivity)]
      exact le_antisymm
        (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
        (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
    rw [h185, fr_add (by positivity) (by positivity)]
    exact le_antisymm
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
      (fr_le_fr (by positivity) (by positivity) (by decide +kernel))
  refine hsum_le.trans ?_
  rw [hdoub1, hdoub2, strike_exact, fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by decide +kernel)

private def prothCert : List (Bool × Nat × Nat) := [
  (true, 1, 3),
  (false, 9, 9),
  (true, 81, 243),
  (false, 59049, 59049),
  (true, 3486784401, 10460353203),
  (true, 109418989131512359209, 328256967394537077627),
  (true, 138338104311389663545111183136257829939, 415014312934168990635333549408773489817),
  (true, 26678789802218471552704162743362796313, 80036369406655414658112488230088388939),
  (true, 160166409146654363883658092498875574618, 12610972923672707155845803334378175501),
  (true, 71633023864794095242624853831186345920, 214899071594382285727874561493559037760),
  (true, 38667818775303214286124540209728104974, 116003456325909642858373620629184314922),
  (true, 111370919763710321430549464086218512160, 334112759291130964291648392258655536480),
  (true, 446736773052195185525596697739667400894, 404433810124004787586533144894505105976),
  (true, 321959097665509770567216910226963973720, 30100783963948542711393782356394824454),
  (true, 304699896885672114192098079777874631947, 446211436140725958081165765171375347488),
  (true, 27098534396828186745774471057091512639, 81295603190484560237323413171274537917),
  (true, 148889801585095760223242209877425663165, 446669404755287280669726629632276989495),
  (true, 248461804990437577200189997187086498049, 277497160455022347105441517399010945794),
  (true, 35489841208852908475994378253329825431, 106469523626558725427983134759989476293),
  (true, 252838155276614592150204696939850762599, 290626211313553391955485616657303739444),
  (true, 95994054163003106109657334438500028182, 287982162489009318328972003315500084546),
  (true, 117737642308887976885594590178043836337, 353212926926663930656783770534131509011),
  (true, 226907110707857588029262541154987036951, 212833077607282379592659149302712562500),
  (true, 176106988331229264310686936487161400563, 60432710477397408436932335299235653336),
  (true, 73978807254472427425560802288635028551, 221936421763417282276682406865905085653),
  (true, 455241502488927473274915456972257747229, 429947998434201650834489422592276144981),
  (true, 386794622187347405329159498332148750462, 224607357529461446997221546671949154680),
  (true, 271924826653125502998978719517460210594, 347886225443086124501807684390132083429),
  (true, 427627265400103279695433881321844762629, 347105287167729070096044695641037191181),
  (true, 140171587077341785845134663656417956824, 420514761232025357535403990969253870472),
  (true, 155691328582062007434785496896688209663, 467073985746186022304356490690064628989),
  (true, 192565216266331650015701055163538254019, 109807394282704565551974691328366213704),
  (true, 313740031153427455254316792369960879560, 5443584427701596772693428785385541974),
  (true, 397708345773490717161402048420654289080, 257348528287891382493949196937465770534),
  (true, 356227381389786805673034664309765979130, 132905635136779648028847044604800840684),
  (true, 28627906193895908328682747590140708295, 85883718581687724986048242770422124885),
  (true, 15544354238463216012027252296141888995, 46633062715389648036081756888425666985),
  (true, 346900131762312572238209976257718062664, 104923886254356947724372980448657091286),
  (true, 102004041903774804317728095152116990803, 306012125711324412953184285456350972409),
  (true, 216645178033218968325809168921797498346, 182047279583366520482299032603143946685),
  (true, 228557594626084983292480527800938090194, 217784529361964565382313109240565722229),
  (true, 238873143866178129056200099736654201677, 248731177082244002673471825047714056678),
  (true, 320504812588096210431371746538833868580, 25737928731707862303858291292004509034),
  (true, 218882217939625935206427827708374799969, 188758399302587421124155008962875851554),
  (true, 134507236401779809692500098271049636549, 403521709205339429077500294813148909647),
  (true, 225418159462849667905809865869049910110, 208366223872258619222301123444901181977),
  (true, 177213906997421050137777326613782796890, 63753466475972765918203505679099842317),
  (true, 29868648257001919073625907973827083379, 89605944771005757220877723921481250137),
  (true, 203407771969591954503388985581367858950, 142335061392485479015038482581855028497),
  (true, 178600036104322159952289789536055858611, 67911853796676095361740894445919027480),
  (true, 397783511678390059538885572912934772712, 257574026002589409626399770414307221430),
  (true, 296590060787753505738186868641543592007, 421881927846970132719432131762382227668),
  (true, 45086254426749266922981622953653772155, 135258763280247800768944868860961316465),
  (true, 309460204865862874156800103976722606654, 460492360081298237975271837767919271609),
  (true, 301098009667938491542240146900127261377, 435405774487525090131591966538133235778),
  (true, 344174180935397071475975990403045168424, 96746033773610445437671022884638408566),
  (true, 390183409392206758560806971896234505883, 234773719144039506692163967364206420943),
  (false, 334490323574199841399906328856377365723, 334490323574199841399906328856377365723),
  (true, 40525714942675640980621467384989760261, 121577144828026922941864402154969280783),
  (true, 437184809948792856881679145560488954364, 375777920813797801654780488356969766386),
  (false, 310730143638879809860043538341559430527, 310730143638879809860043538341559430527),
  (true, 126174662079728648671453970894776269435, 378523986239185946014361912684328808305),
  (false, 302844893562627602284825193302245244116, 302844893562627602284825193302245244116),
  (true, 74441819143574785124656058182997571236, 223325457430724355373968174548992713708),
  (false, 349724220423559540811151421908539469183, 349724220423559540811151421908539469183),
  (false, 33788878586092961117771419511091342762, 33788878586092961117771419511091342762),
  (false, 257364542089674259199083617827661121568, 257364542089674259199083617827661121568),
  (false, 16956063154620327722785888525869576376, 16956063154620327722785888525869576376),
  (false, 321041192098449317948288035553770329925, 321041192098449317948288035553770329925),
  (false, 21250430602411980259149973069581761623, 21250430602411980259149973069581761623),
  (false, 159755355880228107471931536935917524046, 159755355880228107471931536935917524046),
  (false, 1637859148339957477286346277135853220, 1637859148339957477286346277135853220),
  (false, 165429703058225547182120046217508150014, 165429703058225547182120046217508150014),
  (false, 81811110657620875359654351570538228475, 81811110657620875359654351570538228475),
  (false, 141348998165298052623728786191557609439, 141348998165298052623728786191557609439),
  (false, 345890874656472888867677908132146421712, 345890874656472888867677908132146421712),
  (false, 324183102562769613285207677556176162863, 324183102562769613285207677556176162863),
  (false, 386199089948231114515429828369103555869, 386199089948231114515429828369103555869),
  (false, 360769082330987937559884301459949845300, 360769082330987937559884301459949845300),
  (false, 336139785070259826812418105222083079045, 336139785070259826812418105222083079045),
  (false, 148445831132419390134082408760399549714, 148445831132419390134082408760399549714),
  (false, 418182379169927914178534228473400369399, 418182379169927914178534228473400369399),
  (false, 108886836902858697453274912194865371141, 108886836902858697453274912194865371141),
  (false, 400410161033639155960662981656507993990, 400410161033639155960662981656507993990),
  (false, 340380859697599098944446109144785928940, 340380859697599098944446109144785928940),
  (false, 43994467586153176175049758943071008938, 43994467586153176175049758943071008938),
  (false, 113882916965034048458086213905051923257, 113882916965034048458086213905051923257),
  (false, 171082007856542664137502637697180520728, 171082007856542664137502637697180520728),
  (false, 159246944330803794686687888230112143531, 159246944330803794686687888230112143531),
  (false, 310049348523675014660538574030828682935, 310049348523675014660538574030828682935),
  (false, 221980138946339668669835713844158743872, 221980138946339668669835713844158743872),
  (false, 45171864117612677279869781561394146201, 45171864117612677279869781561394146201),
  (false, 160154901930719452310621182481601013194, 160154901930719452310621182481601013194),
  (false, 14709522054848772172954407219539805697, 14709522054848772172954407219539805697),
  (false, 342757911415734345256383009277664997723, 342757911415734345256383009277664997723),
  (false, 147390867068349669092472959989251245165, 147390867068349669092472959989251245165),
  (false, 118985124008291608362434754151730408514, 118985124008291608362434754151730408514),
  (false, 251705116745543977994018868230337647335, 251705116745543977994018868230337647335),
  (false, 432027237104531750237940197842673680694, 432027237104531750237940197842673680694),
  (false, 391251987097316905536388802044564903923, 391251987097316905536388802044564903923),
  (false, 362947707982306987989385565154694842319, 362947707982306987989385565154694842319),
  (false, 298489206834319434537577932929075558263, 298489206834319434537577932929075558263),
  (false, 264736229704193922041319627291352525278, 264736229704193922041319627291352525278),
  (false, 181098590317414000146105075332953106833, 181098590317414000146105075332953106833),
  (false, 186918126609007960568767688244136240005, 186918126609007960568767688244136240005),
  (false, 76755572092071366494171873417730930793, 76755572092071366494171873417730930793),
  (false, 41907236203919646562312402284622690318, 41907236203919646562312402284622690318),
  (false, 352810921516003870848896461959889461612, 352810921516003870848896461959889461612),
  (false, 51362541344438113535577563593986348339, 51362541344438113535577563593986348339),
  (false, 173762596319604146126418065607405660127, 173762596319604146126418065607405660127),
  (false, 28527297955770304187740247246966302699, 28527297955770304187740247246966302699),
  (false, 346425011354126104143275319693000468740, 346425011354126104143275319693000468740),
  (false, 254664853001510848352462732003512983019, 254664853001510848352462732003512983019),
  (false, 456360610118465400928228966309340869147, 456360610118465400928228966309340869147),
  (false, 225436233236102275387083038908974427174, 225436233236102275387083038908974427174),
  (false, 21099337485263589776778570062453051281, 21099337485263589776778570062453051281),
  (false, 193771387247560651132290076536062678419, 193771387247560651132290076536062678419),
  (false, 293279203475154550612152705715550212702, 293279203475154550612152705715550212702),
  (false, 78678602006399640041585269025583286459, 78678602006399640041585269025583286459),
  (false, 309879626390861051919987316657701475260, 309879626390861051919987316657701475260),
  (false, 325334507973117260027554840414696552169, 325334507973117260027554840414696552169),
  (false, 263056320557894381129367767499739632921, 263056320557894381129367767499739632921),
  (false, 170802834359485528944576989243973878418, 170802834359485528944576989243973878418),
  (false, 3543113323861944825409363418796025999, 3543113323861944825409363418796025999),
  (false, 23884658097684186307489011719873388066, 23884658097684186307489011719873388066),
  (false, 255585174894917045579344714107579534276, 255585174894917045579344714107579534276),
  (false, 229283735896734369117700399140925636544, 229283735896734369117700399140925636544),
  (false, 467888254516290384495128474162248548352, 467888254516290384495128474162248548352)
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
  have hm : (Flow.prime - 1) / 2 = 12682136550675316661 * 2 ^ 64 := by decide
  have hpow_neg1 : ((3 : ZMod q)) ^ ((Flow.prime - 1) / 2) = -1 := by
    have hmod : Flow.prime ∣ 3 ^ ((Flow.prime - 1) / 2) + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, proth_pow_eq]
      decide
    have hqdvd : q ∣ 3 ^ ((Flow.prime - 1) / 2) + 1 := dvd_trans hdvd hmod
    have hz : ((3 ^ ((Flow.prime - 1) / 2) + 1 : Nat) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hu_half : u ^ (12682136550675316661 * 2 ^ 64) = -1 := by
    apply Units.ext
    simpa [u, hm] using hpow_neg1
  have hu_full : u ^ (12682136550675316661 * 2 ^ 65) = 1 := by
    have h2 : 12682136550675316661 * 2 ^ 65 = (12682136550675316661 * 2 ^ 64) * 2 := by ring
    rw [h2, pow_mul, hu_half]; norm_num
  have hord_dvd : orderOf u ∣ 12682136550675316661 * 2 ^ 65 := orderOf_dvd_of_pow_eq_one hu_full
  have hord_ndvd : ¬ (orderOf u ∣ 12682136550675316661 * 2 ^ 64) := by
    intro hd
    have h1 : u ^ (12682136550675316661 * 2 ^ 64) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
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
    have hcop : Nat.Coprime (2 ^ 65) 12682136550675316661 := by decide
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
        have hfac : (12682136550675316661 * 2 ^ 64).factorization 2 = 64 := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          have hodd : ¬ (2 ∣ 12682136550675316661) := by decide
          rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add]
        rw [hfac]; exact hle
      · have hfac1 : (12682136550675316661 * 2 ^ 65).factorization r =
            (12682136550675316661).factorization r := by
          rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, add_zero]
        have hfac2 : (12682136550675316661 * 2 ^ 64).factorization r =
            (12682136550675316661).factorization r := by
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

