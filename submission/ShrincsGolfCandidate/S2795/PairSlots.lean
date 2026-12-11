import ShrincsGolfCandidate.S2795.PairStep
import ShrincsGolfCandidate.M167_2832.SplitPack

/-!
# The packed round computes the recursion, and no slot overflows (`Slots.lean`)

The total of all slots of a state grows by a factor of at most `1 + 2 ^ -14` per round, plus rounding (`mN`).
-/

namespace P512S

open ShrincsGolfCandidate.M167_2832.SplitPack
open Finset

variable {W : ℕ}

/-- Terms grouped by slot. -/
theorem group {ι : Type*} (S : Finset ι) (N : ℕ) (c pos : ι → ℕ) (h : ∀ τ ∈ S, pos τ < N) :
    ∑ τ ∈ S, c τ * (2 ^ W) ^ pos τ = pack W N fun i => ∑ τ ∈ S, if pos τ = i then c τ else 0 := by
  unfold pack
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  rw [sum_eq_single (pos τ)]
  · simp
  · intro i _ hi; rw [if_neg (Ne.symm hi), zero_mul]
  · intro hn; exact absurd (mem_range.mpr (h τ hτ)) hn

/-- Slots at or above `J` fall into slot `J`. -/
def fold (J N : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ range N, if min k J = i then z k else 0

theorem fold_lt {J d i : ℕ} (hi : i < J) (z : ℕ → ℕ) : fold J (J + d) z i = z i := by
  unfold fold
  rw [sum_eq_single i]
  · rw [if_pos (min_eq_left hi.le)]
  · intro k _ hk; exact if_neg (by omega)
  · intro h; exact absurd (mem_range.mpr (by omega)) h

theorem fold_J (J d : ℕ) (z : ℕ → ℕ) : fold J (J + d) z J = ∑ k ∈ range d, z (J + k) := by
  unfold fold
  rw [sum_range_add, sum_eq_zero fun k hk => if_neg (by rw [mem_range] at hk; omega), zero_add]
  exact sum_congr rfl fun k _ => if_pos (by omega)

/-- The sum of the slots is the remainder modulo `2 ^ W - 1`. -/
theorem pack_casting (n : ℕ) (z : ℕ → ℕ) (h : ∑ k ∈ range n, z k < 2 ^ W - 1) :
    pack W n z % (2 ^ W - 1) = ∑ k ∈ range n, z k := by
  have h1 : 1 ≡ 2 ^ W [MOD 2 ^ W - 1] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl
  have : pack W n z ≡ ∑ k ∈ range n, z k [MOD 2 ^ W - 1] := by
    unfold pack
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      rw [sum_range_succ] at h
      refine (ih (by omega)).add ?_
      have := (h1.symm.pow n).mul_left (z n)
      simpa using this
  rw [this, Nat.mod_eq_of_lt h]

/-- Rounding of one packed entry: `pb = 0` drops the slots from `J` on, `pb = 1` adds them up in slot `J`. -/
theorem round_slots {J d s : ℕ} (hs : s ≤ W) {z : ℕ → ℕ} (hz : (∑ k ∈ range (J + d), z k) + 2 ^ s < 2 ^ W) :
    ((pack W (J + d) z % (2 ^ W) ^ J + pack W J fun _ => 2 ^ s - 1) / 2 ^ s &&& pack W J fun _ => 2 ^ (W - s) - 1) =
        pack W J (fun i => cdv (fold J (J + d) z i) s) ∧
    ((pack W (J + d) z % (2 ^ W) ^ J + (2 ^ W) ^ J * (pack W (J + d) z / (2 ^ W) ^ J % (2 ^ W - 1)) +
        pack W (J + 1) fun _ => 2 ^ s - 1) / 2 ^ s &&& pack W (J + 1) fun _ => 2 ^ (W - s) - 1) =
        pack W (J + 1) (fun i => cdv (fold J (J + d) z i) s) := by
  have h2 : 0 < 2 ^ s := by positivity
  have hle : ∀ i < J + d, z i ≤ ∑ k ∈ range (J + d), z k := fun i hi =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have hlt : ∀ i < J, z i < 2 ^ W := fun i hi => by have := hle i (by omega); omega
  rw [pack_mod d hlt, pack_div d hlt]
  constructor
  · rw [pack_ceil hs J fun i hi => by have := hle i (by omega); omega]
    exact pack_congr fun i hi => by rw [fold_lt hi, cdv]
  · have hsum : ∑ k ∈ range d, z (J + k) ≤ ∑ k ∈ range (J + d), z k := by rw [sum_range_add]; omega
    rw [pack_casting d (fun i => z (J + i)) (by omega)]
    have e : pack W J z + (2 ^ W) ^ J * ∑ k ∈ range d, z (J + k) = pack W (J + 1) (fold J (J + d) z) := by
      rw [pack_append]
      congr 1
      · exact pack_congr fun i hi => (fold_lt hi z).symm
      · simp [pack, fold_J]
    rw [e, pack_ceil hs (J + 1) fun i hi => ?_]
    · rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · rw [fold_lt h]; have := hle i (by omega); omega
      · rw [h, fold_J]; omega

/-! ### One entry -/

theorem sum_bw (n : ℕ) : ∑ k ∈ range (n + 1), bw n k = 8 ^ n := by
  have h := add_pow (1 : ℕ) 7 n
  rw [show 1 + 7 = 8 from rfl] at h
  rw [h]; exact sum_congr rfl fun k _ => by rw [one_pow, bw]; simp [mul_comm]

/-- Index set of one entry: hits `x`, score `e`, hits `j`, `k`, next score class `i'`. -/
def idx (D n s h o : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range (s + 1) ×ˢ range (D + 1) ×ˢ range (h + 1) ×ˢ range (o + 1) ×ˢ range n

/-- One term of the recursion. -/
def trm (q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) (τ : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  w (c + b) c τ.1 τ.2.1 * (bw h τ.2.2.1 * bw (q - (c + b) - h) τ.2.2.2.1 *
    U (min τ.1 8) (τ.1 + τ.2.2.1 - min τ.1 8) τ.2.2.2.1 τ.2.2.2.2)

theorem stp_eq (J n D q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h i : ℕ) : stp J n D q w U c b h i =
    ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), if min (τ.2.2.2.2 + τ.2.1) J = i then trm q w U c b h τ else 0 := by
  unfold idx stp phi trm
  simp only [sum_product, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i' _ => ?_
  split_ifs <;> simp

/-- The number that the program computes for one entry, before rounding. -/
def ent (W n D q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) : ℕ :=
  ∑ x ∈ range (c + b + 1), pack W (D + 1) (w (c + b) c x) * ∑ j ∈ range (h + 1), bw h j *
    ∑ k ∈ range (q - (c + b) - h + 1), bw (q - (c + b) - h) k * pack W n (U (min x 8) (x + j - min x 8) k)

/-- Slots of `ent`. -/
def slt (n D q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h i : ℕ) : ℕ :=
  ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), if τ.2.2.2.2 + τ.2.1 = i then trm q w U c b h τ else 0

theorem idx_lt {D n s h o N : ℕ} (hN : n + D ≤ N) {τ : ℕ × ℕ × ℕ × ℕ × ℕ} (hτ : τ ∈ idx D n s h o) : τ.2.2.2.2 + τ.2.1 < N := by
  simp only [idx, mem_product, mem_range] at hτ; omega

theorem ent_eq {n D N : ℕ} (hN : n + D ≤ N) (q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) :
    ent W n D q w U c b h = pack W N (slt n D q w U c b h) := by
  unfold slt
  rw [← group _ N (trm q w U c b h) (fun τ => τ.2.2.2.2 + τ.2.1) fun τ hτ => idx_lt hN hτ]
  unfold idx ent pack trm
  simp only [sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i' _ => ?_
  rw [pow_add]; ring

theorem fold_slt {n D N : ℕ} (hN : n + D ≤ N) (J q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h i : ℕ) :
    fold J N (slt n D q w U c b h) i = stp J n D q w U c b h i := by
  rw [stp_eq]
  unfold fold slt
  have : ∀ k, (if min k J = i then ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), (if τ.2.2.2.2 + τ.2.1 = k then
      trm q w U c b h τ else 0) else 0) = ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h),
      if τ.2.2.2.2 + τ.2.1 = k then (if min (τ.2.2.2.2 + τ.2.1) J = i then trm q w U c b h τ else 0) else 0 := fun k => by
    split_ifs with hk
    · exact sum_congr rfl fun τ _ => by split_ifs with h1 h2 <;> first | rfl | (subst h1; contradiction)
    · exact (sum_eq_zero fun τ _ => by split_ifs with h1 h2 <;> first | rfl | (subst h1; contradiction)).symm
  simp_rw [this]
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  rw [sum_ite_eq (range N), if_pos (mem_range.mpr (idx_lt hN hτ))]

/-! ### Totals -/

/-- All slots of every state add up to at most `M`. -/
def Mass (q n : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ c b h, c ≤ 8 → c + b + h ≤ q → ∑ i ∈ range n, U c b h i ≤ M

/-- The local table has total mass at most `1 + 2 ^ -14`. -/
def MassK (q D : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s c, s ≤ q → c ≤ s → c ≤ 8 → ∑ x ∈ range (s + 1), ∑ e ∈ range (D + 1), w s c x e ≤ 2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)

theorem trm_mass {n D q M : ℕ} {w U : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : MassK q D w) (hU : Mass q n U M) {c b h : ℕ} (hc : c ≤ 8)
    (hq : c + b + h ≤ q) :
    ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), trm q w U c b h τ ≤ (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * M := by
  set s := c + b with hs
  set o := q - s - h with ho
  have h1 : ∀ x ∈ range (s + 1), ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), ∑ i' ∈ range n,
      bw h j * bw o k * U (min x 8) (x + j - min x 8) k i' ≤ 8 ^ h * 8 ^ o * M := fun x hx => by
    rw [mem_range] at hx
    rw [← sum_bw h, ← sum_bw o, sum_mul_sum, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hj hk
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (hU _ _ _ (min_le_right x 8) (by omega))
  have h2 : ∑ τ ∈ idx D n s h o, trm q w U c b h τ ≤
      ∑ x ∈ range (s + 1), ∑ e ∈ range (D + 1), w s c x e * (8 ^ h * 8 ^ o * M) := by
    unfold idx trm
    simp only [sum_product]
    refine sum_le_sum fun x hx => sum_le_sum fun e _ => ?_
    rw [← hs, ← ho]
    simp only [← mul_sum]
    refine Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) (h1 x hx))
    simp only [mul_sum]
  refine h2.trans ?_
  simp_rw [← sum_mul]
  refine (Nat.mul_le_mul_right _ (hw s c (by omega) (by omega) hc)).trans (le_of_eq ?_)
  have e8 : (8 : ℕ) ^ h * 8 ^ o * 2 ^ (3 * s) = 2 ^ (3 * q) := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  calc (2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)) * (8 ^ h * 8 ^ o * M)
      = (8 ^ h * 8 ^ o * 2 ^ (3 * s)) * (2 ^ 24 + 2 ^ 10) * M := by rw [pow_add, pow_add]; ring
    _ = _ := by rw [e8, pow_add]; ring

/-- Bound of the total after `k` rounds with `n` slots. -/
def mN (n E : ℕ) : ℕ → ℕ
  | 0 => 2 ^ E
  | k + 1 => mN n E k + mN n E k / 2 ^ 14 + n + 1

theorem mN_le (n E : ℕ) {j k : ℕ} (h : j ≤ k) : mN n E j ≤ mN n E k :=
  monotone_nat_of_le_succ (fun k => by rw [mN]; omega) h

theorem sum_cdv (n s : ℕ) (f : ℕ → ℕ) : (∑ i ∈ range n, cdv (f i) s) * 2 ^ s ≤ (∑ i ∈ range n, f i) + n * 2 ^ s := by
  have h2 : 0 < 2 ^ s := by positivity
  rw [sum_mul]
  calc ∑ i ∈ range n, cdv (f i) s * 2 ^ s ≤ ∑ i ∈ range n, (f i + 2 ^ s) := sum_le_sum fun i _ =>
        (Nat.div_mul_le_self _ _).trans (by omega)
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

theorem slt_sum {n D N : ℕ} (hN : n + D ≤ N) (q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) :
    ∑ i ∈ range N, slt n D q w U c b h i = ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), trm q w U c b h τ := by
  unfold slt
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  rw [sum_ite_eq (range N), if_pos (mem_range.mpr (idx_lt hN hτ))]

theorem stp_sum (J n D q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h : ℕ) :
    ∑ i ∈ range n, stp J n D q w U c b h i ≤ ∑ τ ∈ idx D n (c + b) h (q - (c + b) - h), trm q w U c b h τ := by
  simp_rw [stp_eq]
  rw [sum_comm]
  refine sum_le_sum fun τ _ => ?_
  rw [sum_ite_eq (range n)]
  split_ifs; exacts [le_rfl, Nat.zero_le _]

theorem mass_itU {J n D q E : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hw : MassK q D w)
    (hT : ∀ c ≤ 8, ∑ i ∈ range n, T c i ≤ 2 ^ E) : ∀ k, Mass q n (itU J n D q w T k) (mN n E k)
  | 0 => fun c _ _ hc _ => hT c hc
  | k + 1 => fun c b h hc hq => by
    have h2 : 0 < 2 ^ (3 * q + 24) := by positivity
    have h1 := (sum_cdv n (3 * q + 24) (stp J n D q w (itU J n D q w T k) c b h)).trans
      (Nat.add_le_add_right ((stp_sum J n D q w _ c b h).trans (trm_mass hw (mass_itU hw hT k) hc hq)) _)
    set M := mN n E k with hM
    have e : 2 ^ (3 * q + 24) = 2 ^ 14 * 2 ^ (3 * q + 10) := by rw [← pow_add]; congr 1; omega
    have h3 : M ≤ 2 ^ 14 * (M / 2 ^ 14 + 1) := by omega
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) h2
    change _ ≤ (M + M / 2 ^ 14 + n + 1) * _
    calc (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * M + n * 2 ^ (3 * q + 24)
        = (2 ^ 14 * 2 ^ (3 * q + 10)) * M + 2 ^ (3 * q + 10) * M + n * 2 ^ (3 * q + 24) := by ring
      _ ≤ (2 ^ 14 * 2 ^ (3 * q + 10)) * M + 2 ^ (3 * q + 10) * (2 ^ 14 * (M / 2 ^ 14 + 1)) + n * 2 ^ (3 * q + 24) := by gcongr
      _ = _ := by rw [e]; ring

end P512S
