import ShrincsGolfCandidate.M167_2832.SplitDP

/-! # Heavy-path split: packed form of one round (`SplitPacked.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitDP

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccFirewall
open ShrincsGolfCandidate.M167_2832.OccDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry b16Exact k2Entry_le_b16)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR tvL1_256 tvL2_256)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitLaw
open ShrincsGolfCandidate.M167_2832.SplitStep
open ShrincsGolfCandidate.M167_2832.SplitPath
open ShrincsGolfCandidate.M167_2832.SplitPack
open Finset

theorem sum_binom (n : ℕ) : ∑ h ∈ range (n + 1), n.choose h * 15 ^ (n - h) = 16 ^ n := by
  have h := add_pow (1 : ℕ) 15 n
  rw [show 1 + 15 = 16 from rfl] at h
  rw [h]; exact sum_congr rfl fun h _ => by rw [one_pow]; simp [mul_comm]

theorem ESN_le {rem B : ℕ} {v : ℕ → ℕ} (h : ∀ n, v n ≤ B) (a : ℕ) : ESN rem v a ≤ 16 ^ rem * B := by
  unfold ESN
  rw [← sum_binom, sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h _)

theorem ESN_succ (rem : ℕ) (v : ℕ → ℕ) (a : ℕ) : ESN (rem + 1) v a = ESN rem v (a + 1) + 15 * ESN rem v a := by
  unfold ESN
  rw [sum_range_succ', mul_sum]
  have h1 : ∀ h ∈ range (rem + 1), (rem + 1).choose (h + 1) * 15 ^ (rem + 1 - (h + 1)) * v (a + (h + 1)) =
      rem.choose h * 15 ^ (rem - h) * v (a + 1 + h) + rem.choose (h + 1) * 15 ^ (rem - h) * v (a + (h + 1)) :=
    fun h _ => by
      rw [Nat.choose_succ_succ, show rem + 1 - (h + 1) = rem - h by omega, show a + 1 + h = a + (h + 1) by ring]; ring
  rw [sum_congr rfl h1, sum_add_distrib, add_assoc]
  congr 1
  rw [sum_range_succ, Nat.choose_succ_self, zero_mul, zero_mul, add_zero]
  rw [sum_range_succ' (fun i => 15 * (rem.choose i * 15 ^ (rem - i) * v (a + i)))]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [show rem - h = rem - (h + 1) + 1 by omega, pow_succ]; ring
  · simp [pow_succ]; ring

theorem ESN_pack (rem n : ℕ) (V : ℕ → ℕ → ℕ) (a : ℕ) :
    ESN rem (fun k => pack 320 n (V k)) a = pack 320 n fun s => ESN rem (fun k => V k s) a := by
  unfold ESN
  rw [← pack_sum]
  exact sum_congr rfl fun h _ => by rw [mul_comm, pack_mul]; exact pack_congr fun i _ => mul_comm _ _

/-- The second-moment kernel has total mass at most 1. -/
theorem k2_sum (is0 : Bool) {z : ℕ} (hz : z ≤ 64) (m : ℕ) : ∑ j ∈ range (z + 1), k2Entry is0 z m j ≤ 2 ^ 256 := by
  refine (sum_le_sum fun j _ => k2Entry_le_b16 is0 z m j).trans (le_of_eq ?_)
  unfold b16Exact
  rw [← sum_mul, sum_binom, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_add]
  congr 1; simp only [PairDPLocalData.PBITS]; omega

theorem nD_le (is0 : Bool) {q : ℕ} (hq : q ≤ 20) {D : ℕ → ℕ → ℕ} (hD : ∀ n m, D n m ≤ 2 ^ 160) {z : ℕ} (hz : z ≤ q)
    (m : ℕ) : nD is0 q D z m ≤ 2 ^ 160 := by
  unfold nD
  split_ifs
  · refine cd_le ?_
    calc _ ≤ ∑ j ∈ range (z + 1), k2Entry is0 z m j * (16 ^ (q - z) * 2 ^ 160) :=
          sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ESN_le (fun n => hD n _) _)
      _ ≤ 2 ^ 256 * (16 ^ (q - z) * 2 ^ 160) := by
          rw [← sum_mul]; exact Nat.mul_le_mul_right _ (k2_sum is0 (by omega) m)
      _ = _ := by rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, pow_add]; ring
  · exact Nat.zero_le _

theorem inB_unique {f : ℚ} {a b : ℕ} (h0 : 0 ≤ f) (ha : InB f a) (hb : InB f b) : a = b := by
  have key : ∀ {a b : ℕ}, InB f a → InB f b → ¬ a < b := fun {a b} ha hb hlt => by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (Nat.succ_le_of_lt hlt))
      (pow_nonneg h0 RB)
    exact absurd (ha.2.trans_le (this.trans hb.1)) (lt_irrefl _)
  exact le_antisymm (not_lt.mp (key hb ha)) (not_lt.mp (key ha hb))

/-- The bucket law has total mass at most 1. -/
theorem w_sum {is0 : Bool} {Rk : Type} [Fintype Rk] [Nonempty Rk]
    {word : Rk → ValidCW (if is0 then shape0 else shapeM)} {q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : WOK is0 word q w)
    {z m : ℕ} (hz : z ≤ q) (hm : m ≤ z) (hm7 : m ≤ 7) :
    ∑ j ∈ range (z + 1), ∑ b ∈ range (220 + 1), w7 w z m j b ≤ 2 ^ (77 + 4 * z) := by
  classical
  by_cases h7 : m = 7
  · have : ∀ j ∈ range (z + 1), ∑ b ∈ range (220 + 1), w7 w z m j b = z.choose j * 15 ^ (z - j) * 2 ^ 77 :=
      fun j _ => by simp [w7, h7]
    rw [sum_congr rfl this, ← sum_mul, sum_binom, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_add, add_comm]
  · simp only [w7, h7, if_false]
    obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset (Fin z))) (by simpa using hm)
    have hk := fun j hj => (hw z m hz hm (by omega) j hj M 0 (Fintype.card_fin z) hM).1
    have hq : ((∑ j ∈ range (z + 1), ∑ b ∈ range (220 + 1), w z m j b : ℕ) : ℚ) / 2 ^ (77 + 4 * z) ≤ 1 := by
      push_cast
      rw [sum_div]
      simp_rw [sum_div]
      rw [sum_congr rfl fun j hj => sum_congr rfl fun b hb => (hk j (Nat.lt_succ_iff.mp (mem_range.mp hj)) b
        (Nat.lt_succ_iff.mp (mem_range.mp hb))).symm]
      unfold wgt
      simp_rw [← umean_sum]
      refine (umean_mono fun r => umean_mono fun wi => ?_).trans_eq (by rw [umean_congr fun _ => umean_const _ (1 : ℚ)]; exact umean_const _ 1)
      have h0 := covProbZ_nonneg is0 word M 0 r wi
      have h1 := covProbZ_le_one is0 word M 0 r wi
      rw [sum_eq_single (univ.filter fun i => r i = 0).card]
      · by_cases hex : ∃ b ∈ range (220 + 1), InB (covProbZ is0 word M 0 r wi) b
        · obtain ⟨b, hb, hin⟩ := hex
          rw [sum_eq_single b]
          · split_ifs <;> linarith
          · intro b' _ hne; exact if_neg fun h => hne (inB_unique h0 h.2 hin)
          · intro h; exact absurd hb h
        · rw [sum_eq_zero fun b hb => if_neg fun h => hex ⟨b, hb, h.2⟩]; norm_num
      · intro j _ hj; exact sum_eq_zero fun b _ => if_neg fun h => hj h.1.symm
      · intro h
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin z)))) h
    rw [div_le_one (by positivity)] at hq
    exact_mod_cast hq

theorem nV_le {is0 : Bool} {Rk : Type} [Fintype Rk] [Nonempty Rk]
    {word : Rk → ValidCW (if is0 then shape0 else shapeM)} {q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : WOK is0 word q w)
    {e : ℕ → ℕ} (he : EOK e) {V : ℕ → ℕ → ℕ → ℕ} (hV : ∀ n m s, V n m s ≤ 2 ^ 160) {D' : ℕ → ℕ → ℕ}
    {z m s : ℕ} (hD : D' z m ≤ 2 ^ 160) (hz : z ≤ q) (hm7 : m ≤ 7) (hs : s < 700) : nV w e q V D' z m s ≤ 2 ^ 160 := by
  unfold nV
  split_ifs with h1 h2
  · refine cd_le ?_
    calc _ ≤ ∑ j ∈ range (z + 1), ∑ b ∈ range (220 + 1), w7 w z m j b * (16 ^ (q - z) * 2 ^ 160) :=
          sum_le_sum fun j _ => sum_le_sum fun b _ => Nat.mul_le_mul_left _ (ESN_le (fun n => hV n _ _) _)
      _ ≤ 2 ^ (77 + 4 * z) * (16 ^ (q - z) * 2 ^ 160) := by
          simp_rw [← sum_mul]; exact Nat.mul_le_mul_right _ (w_sum hw hz h1 hm7)
      _ = _ := by
          rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  · refine cd_le ?_
    rw [mul_comm]; exact Nat.mul_le_mul hD ((he s hs).2 (by omega))
  · exact Nat.zero_le _

/-- Packed kernel entry. -/
def PK (w : ℕ → ℕ → ℕ → ℕ → ℕ) (z m j : ℕ) : ℕ := ∑ b ∈ range (220 + 1), w7 w z m j b * (2 ^ 320) ^ (220 - b)

/-- Slots 220 to 699 of `S`, divided by `2 ^ (77 + 4 q)` and rounded up, then the price slots. -/
def rdS (e : ℕ → ℕ) (q S d : ℕ) : ℕ :=
  (((S / (2 ^ 320) ^ 220 % (2 ^ 320) ^ 480 + pack 320 480 fun _ => 2 ^ (77 + 4 * q) - 1) / 2 ^ (77 + 4 * q)) &&&
      pack 320 480 fun _ => 2 ^ (320 - (77 + 4 * q)) - 1) +
    (2 ^ 320) ^ 480 * (((pack 320 220 (fun j => e (480 + j)) * d + pack 320 220 fun _ => 2 ^ 32 - 1) / 2 ^ 32) &&&
      pack 320 220 fun _ => 2 ^ (320 - 32) - 1)

/-- **The packed step computes the slots of `nV`.** -/
theorem packed_step {is0 : Bool} {Rk : Type} [Fintype Rk] [Nonempty Rk]
    {word : Rk → ValidCW (if is0 then shape0 else shapeM)} {q : ℕ} (hq : q ≤ 20) {w : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hw : WOK is0 word q w) {e : ℕ → ℕ} (he : EOK e) {V : ℕ → ℕ → ℕ → ℕ} (hV : ∀ n m s, V n m s ≤ 2 ^ 160)
    {D' : ℕ → ℕ → ℕ} {z m : ℕ} (hD : D' z m ≤ 2 ^ 160) (hz : z ≤ q) (hm : m ≤ z) (hm7 : m ≤ 7) :
    rdS e q (∑ j ∈ range (z + 1), PK w z m j * ESN (q - z) (fun n => pack 320 700 (V n (min j 7))) j) (D' z m) =
      pack 320 700 (nV w e q V D' z m) := by
  -- slots of the product
  set c : ℕ → ℕ := fun i => ∑ j ∈ range (z + 1), cv 220 700 (w7 w z m j)
    (fun s => ESN (q - z) (fun n => V n (min j 7) s) j) i with hc
  have hS : ∑ j ∈ range (z + 1), PK w z m j * ESN (q - z) (fun n => pack 320 700 (V n (min j 7))) j =
      pack 320 (220 + (480 + 220)) c := by
    rw [hc, ← pack_sum]
    exact sum_congr rfl fun j _ => by rw [ESN_pack (q - z) 700 fun n => V n (min j 7)]; exact conv 220 700 _ _
  have hp : 2 ^ (77 + 4 * z) * (16 ^ (q - z) * 2 ^ 160) = 2 ^ (237 + 4 * q) := by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hcb : ∀ i, c i ≤ 2 ^ (237 + 4 * q) := fun i => by
    rw [← hp]
    refine le_trans (sum_le_sum fun j _ => cv_le 220 700 _ _ (fun s => ESN_le (fun n => hV n _ _) _) i) ?_
    rw [← sum_mul]; exact Nat.mul_le_mul_right _ (w_sum hw hz hm hm7)
  have h317 : 2 ^ (237 + 4 * q) ≤ 2 ^ 317 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h157 : 2 ^ (77 + 4 * q) ≤ 2 ^ 157 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : ∀ i, c i < 2 ^ 320 := fun i => ((hcb i).trans h317).trans_lt (by decide +kernel)
  have hr1 := pack_ceil (W := 320) (s := 77 + 4 * q) (by omega) 480 (f := fun i => c (220 + i)) fun i _ => by
    have := (hcb (220 + i)).trans h317
    have h2 : (2 : ℕ) ^ 317 + 2 ^ 157 < 2 ^ 320 := by decide +kernel
    omega
  have hr2 := pack_ceil (W := 320) (s := 32) (by omega) 220 (f := fun i => e (480 + i) * D' z m) fun i hi => by
    have h1 : e (480 + i) * D' z m ≤ 2 ^ 32 * 2 ^ 160 := Nat.mul_le_mul ((he _ (by omega)).2 (by omega)) hD
    have h2 : (2 : ℕ) ^ 32 * 2 ^ 160 + 2 ^ 32 < 2 ^ 320 := by decide +kernel
    omega
  unfold rdS
  have h1 : pack 320 (220 + (480 + 220)) c / (2 ^ 320) ^ 220 % (2 ^ 320) ^ 480 = pack 320 480 fun i => c (220 + i) := by
    rw [pack_div (480 + 220) fun i _ => hlt i]; exact pack_mod (a := 480) 220 fun i _ => hlt _
  rw [hS, h1, hr1, pack_mul, hr2]
  have ha : (pack 320 480 fun i => (c (220 + i) + (2 ^ (77 + 4 * q) - 1)) / 2 ^ (77 + 4 * q)) =
      pack 320 480 (nV w e q V D' z m) := pack_congr fun i hi => by
    simp only [nV, if_pos hm, if_pos hi, cd, hc]
    rw [sum_congr rfl fun j _ => cv_mid (by omega) _ _]
  have hb : (pack 320 220 fun i => (e (480 + i) * D' z m + (2 ^ 32 - 1)) / 2 ^ 32) =
      pack 320 220 fun i => nV w e q V D' z m (480 + i) := pack_congr fun i _ => by
    simp only [nV, if_pos hm, cd]
    rw [if_neg (by omega)]
  rw [ha, hb]
  exact (pack_append 480 220 (nV w e q V D' z m)).symm

end ShrincsGolfCandidate.M167_2832.SplitDP
