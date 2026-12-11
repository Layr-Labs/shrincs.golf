import ShrincsGolfCandidate.S2795.PathRnd
/-! # Packed numbers of a 16-leaf round: the program computes `ent16`, no slot overflows (`PathSlot.lean`) -/
set_option exponentiation.threshold 100000
namespace P512E
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div pack_ceil pack_mul pack_lt pack_succ)
open P512 (ones)
open P512S (cdv group fold fold_lt fold_J pack_casting sum_cdv)
open Finset

/-- Score classes `0, ..., n - 1` in one number, downwards. -/
def pkD (W n : ℕ) (u : ℕ → ℕ) : ℕ := pack W n fun j => u (n - 1 - j)
theorem pkD_congr {W n : ℕ} {u v : ℕ → ℕ} (h : ∀ i < n, u i = v i) : pkD W n u = pkD W n v := pack_congr fun i hi => h _ (by omega)
/-- The same as a sum over the classes. -/
theorem pkD_sum (W n : ℕ) (u : ℕ → ℕ) : pkD W n u = ∑ i ∈ range n, u i * (2 ^ W) ^ (n - 1 - i) := by
  unfold pkD pack
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  change u (n - 1 - (n - 1 - i)) * _ = _
  rw [show n - 1 - (n - 1 - i) = i by omega]

theorem TP_sum {ι : Type} (S : Finset ι) (p : ι → ℕ) (a b c : ℕ) : ∀ (n : ℕ) (g : ι → ℕ → ℕ → ℕ),
    (TP a b c)^[n] (fun j k => ∑ i ∈ S, g i j k * p i) = fun j k => ∑ i ∈ S, ((TP a b c)^[n] (g i)) j k * p i
  | 0, _ => rfl
  | n + 1, g => by
    have h : TP a b c (fun j k => ∑ i ∈ S, g i j k * p i) = fun j k => ∑ i ∈ S, TP a b c (g i) j k * p i := by
      funext j k; simp only [TP, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [Function.iterate_succ_apply, h, TP_sum S p a b c n]; rfl
theorem TT2_sum {ι : Type} (S : Finset ι) (p : ι → ℕ) (t h o : ℕ) (g : ι → ℕ → ℕ → ℕ) (j k : ℕ) :
    TT2 t h o (fun j k => ∑ i ∈ S, g i j k * p i) j k = ∑ i ∈ S, TT2 t h o (g i) j k * p i := by unfold TT2; rw [TP_sum, TP_sum]
theorem TP_le {M a b c : ℕ} : ∀ (n : ℕ) {f : ℕ → ℕ → ℕ}, (∀ j k, f j k ≤ M) → ∀ j k, ((TP a b c)^[n] f) j k ≤ (a + b + c) ^ n * M
  | 0, _, h, j, k => by simpa using h j k
  | n + 1, f, h, j, k => by
    have h1 := TP_le (a := a) (b := b) (c := c) (M := (a + b + c) * M) n (f := TP a b c f) (fun j k => by
      have h1 := Nat.mul_le_mul_left a (h (j + 1) k); have h2 := Nat.mul_le_mul_left b (h j (k + 1)); have h3 := Nat.mul_le_mul_left c (h j k)
      simp only [TP]; rw [add_mul, add_mul]; omega) j k
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]; exact h1
theorem TT2_le {M t : ℕ} (ht : t ≤ 15) (h o : ℕ) {F : ℕ → ℕ → ℕ} (hF : ∀ j k, F j k ≤ M) (j k : ℕ) : TT2 t h o F j k ≤ 16 ^ h * (16 ^ o * M) := by
  have h1 := TP_le (a := 0) (b := 1 + t) (c := 15 - t) o hF
  have h2 := TP_le (a := 1) (b := t) (c := 15 - t) h h1 j k
  rw [show 1 + t + (15 - t) = 16 by omega, show 0 + (1 + t) + (15 - t) = 16 by omega] at h2; exact h2
theorem TT2_shift (t h o : ℕ) (F : ℕ → ℕ → ℕ) (j0 j k : ℕ) : TT2 t h o (fun j k => F (j0 + j) k) j k = TT2 t h o F (j0 + j) k := by
  have a : ∀ (a b c n : ℕ) (f : ℕ → ℕ → ℕ), (TP a b c)^[n] (fun j k => f (j0 + j) k) = fun j k => ((TP a b c)^[n] f) (j0 + j) k := fun a b c n f => by
    funext j k; simpa using TP_shift a b c j0 0 n f j k
  unfold TT2; rw [a, a]

/-! ### The sum of one entry -/
section
variable (J n t s h o : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ)
/-- Index set: hits `x`, `e`, score `d`, class `i'`. -/
def ixE : Finset (ℕ × ℕ × ℕ × ℕ) := (range (s + 1) ×ˢ range (s + 1) ×ˢ range 16 ×ˢ range n).filter fun τ => τ.1 + τ.2.1 ≤ s
def trE (τ : ℕ × ℕ × ℕ × ℕ) : ℕ := w τ.1 τ.2.1 τ.2.2.1 * TT2 t h o (fun j k => U τ.1 j k τ.2.2.2) 0 τ.2.1
theorem ixE_sum (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ∑ τ ∈ ixE n s, f τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 = ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, ∑ i ∈ range n, f x e d i := by
  unfold ixE
  rw [sum_filter]
  simp only [sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  symm
  refine (sum_congr rfl fun e he => ?_).trans (sum_subset (range_subset_range.mpr (by omega)) fun e _ he => ?_)
  · rw [mem_range] at he
    exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => (if_pos (by omega)).symm
  · rw [mem_range] at he
    exact sum_eq_zero fun d _ => sum_eq_zero fun i _ => if_neg (by omega)
/-- Total over the pairs of score and class with sum `y`. -/
def AE (y : ℕ) : ℕ := ∑ τ ∈ ixE n s, if τ.2.2.1 + τ.2.2.2 = y then trE t h o w U τ else 0

theorem mem_ixE {τ : ℕ × ℕ × ℕ × ℕ} (hτ : τ ∈ ixE n s) : τ.2.2.1 < 16 ∧ τ.2.2.2 < n := by
  simp only [ixE, mem_filter, mem_product, mem_range] at hτ; exact ⟨hτ.1.2.2.1, hτ.1.2.2.2⟩

theorem ent16_fold (i : ℕ) : ent16 J n t s h o w U i = fold J (n + 15) (AE n t s h o w U) i := by
  have e1 : ent16 J n t s h o w U i = ∑ τ ∈ ixE n s, if min (τ.2.2.2 + τ.2.2.1) J = i then trE t h o w U τ else 0 := by
    rw [ixE_sum n s fun x e d i' => if min (i' + d) J = i then trE t h o w U (x, e, d, i') else 0]
    unfold ent16
    refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
    have e2 : (fun j k => cls J n d i (U x j k)) = fun j k => ∑ i' ∈ range n, U x j k i' * if min (i' + d) J = i then 1 else 0 := by
      funext j k; unfold cls; exact sum_congr rfl fun i' _ => by split_ifs <;> simp
    rw [e2, TT2_sum (range n) (fun i' => if min (i' + d) J = i then 1 else 0) t h o (fun i' j k => U x j k i'), mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    unfold trE; split_ifs <;> simp
  rw [e1]
  unfold P512S.fold AE
  have e3 : ∀ y, (if min y J = i then ∑ τ ∈ ixE n s, (if τ.2.2.1 + τ.2.2.2 = y then trE t h o w U τ else 0) else 0) =
      ∑ τ ∈ ixE n s, if τ.2.2.1 + τ.2.2.2 = y then (if min y J = i then trE t h o w U τ else 0) else 0 := fun y => by
    split_ifs with hy
    · rfl
    · exact (sum_eq_zero fun τ _ => by simp).symm
  simp_rw [e3]
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  have := mem_ixE n s hτ
  rw [sum_ite_eq (range (n + 15)), if_pos (mem_range.mpr (by omega)), add_comm τ.2.2.1]

theorem pack_ent (W : ℕ) : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), pkD W 16 (w x e) * TT2 t h o (fun j k => pkD W n (U x j k)) 0 e =
    pkD W (n + 15) (AE n t s h o w U) := by
  have e0 : ∀ x e, pkD W 16 (w x e) * TT2 t h o (fun j k => pkD W n (U x j k)) 0 e =
      ∑ d ∈ range 16, ∑ i ∈ range n, trE t h o w U (x, e, d, i) * (2 ^ W) ^ (n + 14 - (d + i)) := fun x e => by
    have : (fun j k => pkD W n (U x j k)) = fun j k => ∑ i ∈ range n, U x j k i * (2 ^ W) ^ (n - 1 - i) := by funext j k; exact pkD_sum _ _ _
    rw [this, TT2_sum (range n) (fun i => (2 ^ W) ^ (n - 1 - i)) t h o (fun i j k => U x j k i), pkD_sum, sum_mul_sum]
    refine sum_congr rfl fun d hd => sum_congr rfl fun i hi => ?_
    rw [mem_range] at hd hi
    rw [show n + 14 - (d + i) = (16 - 1 - d) + (n - 1 - i) by omega, pow_add]; unfold trE; ring
  simp_rw [e0]
  rw [← ixE_sum n s fun x e d i => trE t h o w U (x, e, d, i) * (2 ^ W) ^ (n + 14 - (d + i)),
    group (W := W) (ixE n s) (n + 15) (fun τ => trE t h o w U τ) (fun τ => n + 14 - (τ.2.2.1 + τ.2.2.2)) fun τ hτ => by omega]
  unfold pkD AE
  refine pack_congr fun k hk => sum_congr rfl fun τ hτ => ?_
  have := mem_ixE n s hτ
  exact if_congr (by omega) rfl rfl

variable {n t s h o w U}
theorem AE_sum : ∑ y ∈ range (n + 15), AE n t s h o w U y = ∑ τ ∈ ixE n s, trE t h o w U τ := by
  unfold AE
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  have := mem_ixE n s hτ
  rw [sum_ite_eq (range (n + 15)), if_pos (mem_range.mpr (by omega))]
theorem AE_mass (ht : t ≤ 15) {MK M : ℕ} (hw : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d ≤ MK) (hU : ∀ x j k, ∑ i ∈ range n, U x j k i ≤ M) :
    ∑ y ∈ range (n + 15), AE n t s h o w U y ≤ MK * (16 ^ h * (16 ^ o * M)) := by
  rw [AE_sum, ixE_sum n s fun x e d i => trE t h o w U (x, e, d, i)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hw)
  simp only [sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun e _ => sum_le_sum fun d _ => ?_
  dsimp only [trE]
  rw [← mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  have := TT2_sum (range n) (fun _ => 1) t h o (fun i j k => U x j k i) 0 e
  simp only [mul_one] at this
  rw [← this]
  exact TT2_le ht h o (hU x) 0 e
end

/-! ### Rounding -/
/-- The rounding function that `rdE` passes on. -/
noncomputable def rdF (p W J sh : ℕ) : ℕ → ℕ := Nat.rec (rA (W * 15) (ones W (J + p) * (2 ^ sh - 1)) sh (ones W (J + p) * (2 ^ (W - sh) - 1)))
  (fun _ _ => rB (W * 15) (2 ^ (W * 15) - 1) (2 ^ W - 1) (ones W (J + p) * (2 ^ sh - 1)) sh (ones W (J + p) * (2 ^ (W - sh) - 1))) p
theorem rdE_eq (p W J sh : ℕ) (k : (ℕ → ℕ) → ℕ) : rdE p W J sh k = k (rdF p W J sh) := by unfold rdE cst; simp only [force_eq]; rfl

theorem ones_mul {W : ℕ} (hW : 0 < W) (n a : ℕ) : ones W n * a = pack W n fun _ => a := by
  change ShrincsGolfCandidate.M167_2832.SplitPack.ones W n * a = _
  rw [ShrincsGolfCandidate.M167_2832.SplitPack.ones_eq hW, pack_mul]; simp

/-- The scores beyond the last class join it. -/
theorem top15 (W J : ℕ) (A : ℕ → ℕ) : (pack W (J + 1) fun j => A (J + 1 - 1 - j)) + ∑ k ∈ range 15, A (J + 1 + k) = pack W (J + 1) fun j => fold J (J + 1 + 15) A (J + 1 - 1 - j) := by
  have f1 : fold J (J + 16) A J = A J + ∑ k ∈ range 15, A (J + 1 + k) := by
    rw [fold_J, sum_range_succ', add_comm, add_zero]; exact congrArg (A J + ·) (sum_congr rfl fun k _ => by rw [show J + (k + 1) = J + 1 + k by omega])
  rw [pack_succ, pack_succ, show J + 1 + 15 = J + 16 by omega, show J + 1 - 1 - 0 = J by omega, f1,
    pack_congr (g := fun i => fold J (J + 16) A (J + 1 - 1 - (i + 1))) fun i hi => (fold_lt (by omega) A).symm]
  omega

theorem rdF_eq {p W J sh : ℕ} (hp : p ≤ 1) (hW : 0 < W) (hs : sh ≤ W) {A : ℕ → ℕ} (hA : (∑ y ∈ range (J + p + 15), A y) + 2 ^ sh < 2 ^ W) :
    rdF p W J sh (pkD W (J + p + 15) A) = pkD W (J + p) fun i => cdv (fold J (J + p + 15) A i) sh := by
  have h2 : 0 < 2 ^ sh := by positivity
  set n := J + p with hn
  have hle : ∀ y < n + 15, A y ≤ ∑ y ∈ range (n + 15), A y := fun y hy => single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)
  have e1 : pkD W (n + 15) A = pack W (15 + n) fun j => A (n + 14 - j) := by unfold pkD; rw [add_comm n 15]; exact pack_congr fun j hj => by congr 1; omega
  have lt : ∀ j < 15, A (n + 14 - j) < 2 ^ W := fun j hj => by have := hle (n + 14 - j) (by omega); omega
  have sh1 : ∀ a b, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
  have e2 : pkD W (n + 15) A / 2 ^ (W * 15) = pack W n fun j => A (n - 1 - j) := by
    rw [e1, pow_mul, pack_div n lt]; exact pack_congr fun j hj => by congr 1; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h0
  · subst h0
    change Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight _ _) _) _) _ = _
    rw [sh1, sh1, e2, ones_mul hW, ones_mul hW]
    refine (pack_ceil hs n fun j hj => ?_).trans ?_
    · have := hle (n - 1 - j) (by omega); omega
    · refine pack_congr fun j hj => ?_
      have : fold J (n + 15) A (n - 1 - j) = A (n - 1 - j) := fold_lt (d := 15) (by omega) A
      simp only [this]; rfl
  · subst h0
    change Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.shiftRight _ _) (Nat.mod (Nat.land _ _) _)) _) _) _ = _
    have e3 : Nat.land (pkD W (n + 15) A) (2 ^ (W * 15) - 1) = pack W 15 fun j => A (n + 14 - j) := by
      refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
      rw [e1, pow_mul, pack_mod n lt]
    have e4 : ∑ j ∈ range 15, A (n + 14 - j) = ∑ k ∈ range 15, A (n + k) := by
      rw [← sum_range_reflect]; exact sum_congr rfl fun k hk => by rw [mem_range] at hk; congr 1; omega
    have e5 : ∑ k ∈ range 15, A (n + k) ≤ ∑ y ∈ range (n + 15), A y := by rw [sum_range_add]; omega
    have e6 : (pack W 15 fun j => A (n + 14 - j)) % (2 ^ W - 1) = ∑ k ∈ range 15, A (n + k) := by rw [pack_casting 15 _ (by rw [e4]; omega), e4]
    have e7 : (pack W n fun j => A (n - 1 - j)) + ∑ k ∈ range 15, A (n + k) = pack W n fun j => fold J (n + 15) A (n - 1 - j) := top15 W J A
    rw [sh1, sh1, e2, e3, ones_mul hW, ones_mul hW]
    have e8 : Nat.mod (pack W 15 fun j => A (n + 14 - j)) (2 ^ W - 1) = ∑ k ∈ range 15, A (n + k) := e6
    have e9 : Nat.add (pack W n fun j => A (n - 1 - j)) (∑ k ∈ range 15, A (n + k)) = pack W n fun j => fold J (n + 15) A (n - 1 - j) := e7
    rw [e8, e9]
    refine (pack_ceil hs n fun j hj => ?_).trans rfl
    have : fold J (n + 15) A (n - 1 - j) ≤ ∑ y ∈ range (n + 15), A y := by unfold P512S.fold; exact sum_le_sum fun y _ => by split_ifs; exacts [le_rfl, Nat.zero_le _]
    omega

/-- **One entry of the program.** -/
theorem newE_eq {p W J q t s c h o M : ℕ} (hp : p ≤ 1) (hW : 0 < W) (ht : t ≤ 15) (hq : s + h + o = q) (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W)
    {w : ℕ → ℕ → ℕ → ℕ} (hw : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d ≤ 16 ^ s * 2 ^ 33) {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hκ : ∀ x e, x + e ≤ s → κ s c x e = pkD W 16 (w x e))
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M) :
    newE (rdF p W J (4 * q + 32)) t κ (fun c b k => pkD W (J + p) (U c b k)) s c h o =
      pkD W (J + p) (fun i => cdv (ent16 J (J + p) t s h o w (fun x j k => U (min x 8) (x - min x 8 + j) k) i) (4 * q + 32)) ∧
    ∑ i ∈ range (J + p), cdv (ent16 J (J + p) t s h o w (fun x j k => U (min x 8) (x - min x 8 + j) k) i) (4 * q + 32) ≤ 2 * M + (J + p) := by
  set U' : ℕ → ℕ → ℕ → ℕ → ℕ := fun x j k => U (min x 8) (x - min x 8 + j) k with hU'
  have mass := AE_mass (t := t) (h := h) (o := o) (U := U') ht hw fun x j k => hU (min x 8) (x - min x 8 + j) k
  have e16 : 16 ^ s * 2 ^ 33 * (16 ^ h * (16 ^ o * M)) = 2 ^ (4 * q + 33) * M := by
    rw [← hq, pow_add, pow_mul, pow_add, pow_add]; norm_num; ring
  rw [e16] at mass
  have hs : 4 * q + 32 ≤ W := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show W ≤ 4 * q + 32 by omega); omega
  constructor
  · unfold newE clv
    have e : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), κ s c x e * TT2 t h o ((fun c b k => pkD W (J + p) (U c b k)) (min x 8)) (x - min x 8) e = pkD W (J + p + 15) (AE (J + p) t s h o w U') := by
      rw [← pack_ent]
      refine sum_congr rfl fun x hx => sum_congr rfl fun e he => ?_
      rw [mem_range] at hx he
      rw [hκ x e (by omega)]
      congr 1
      have := TT2_shift t h o (fun b k => pkD W (J + p) (U (min x 8) b k)) (x - min x 8) 0 e
      rw [add_zero] at this; exact this.symm
    rw [e, rdF_eq hp hW hs (by omega)]
    exact pkD_congr fun i _ => by rw [ent16_fold]
  · have h1 := sum_cdv (J + p) (4 * q + 32) (ent16 J (J + p) t s h o w U')
    have h3 : ∑ i ∈ range (J + p), ent16 J (J + p) t s h o w U' i ≤ ∑ y ∈ range (J + p + 15), AE (J + p) t s h o w U' y := by
      simp_rw [ent16_fold]
      unfold P512S.fold
      rw [sum_comm]
      exact sum_le_sum fun y _ => by rw [sum_ite_eq (range (J + p))]; split_ifs; exacts [le_rfl, Nat.zero_le _]
    refine Nat.le_of_mul_le_mul_right (h1.trans ((Nat.add_le_add_right (h3.trans mass) _).trans (le_of_eq ?_))) (show 0 < 2 ^ (4 * q + 32) by positivity)
    rw [show 4 * q + 33 = 4 * q + 32 + 1 by omega, pow_succ]; ring
end P512E
