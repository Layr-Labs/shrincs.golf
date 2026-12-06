import ShrincsGolfCandidate.Lib.WaveDKernel
import ShrincsGolfCandidate.Lib.BudgetsInfra

/-!
# Cubic3S Track S1: Generic 4-Word Product-Fiber Decoders (`H_wots` & `H_msg`) and 64-Bit FRAC Point Masses

Scheme-independent probability & counting foundations for `Cubic3S`:
1. `card_range_mul_filter`, `probEvent_uniform_toNat`, `frac_mass_le`, `frac_red_fields` (exact 64-bit FRAC
   point-mass bounds for `chainNodeOf`, `merkleNodeOf`, `step1NodeOf`).
2. `split4Equiv : BitVec 256 ≃ BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64`.
3. `decodeProd4` / `decodeProd4Filter` and exact constant-fiber bijection `prod4FiberEquiv` (`H_wots`:
   4-word `(W0, W1, W2, W3)` strict rejection `W_k < Q_k * R_k`, `W3 < T_HIT`, fiber `Q0 * Q1 * Q2 * T_HIT`).
4. `decodeHMsg4` and exact constant-fiber bijection `hmsg4FiberEquiv` (`H_msg`: `(W0, W1)` bit-split
   `(pos, path, gate)` + `(W2, W3)` quotient-remainder ranks, fiber `T_GATE * Q2 * Q3`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.HitMult4

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.HitMult (map_bvEmb_univ)
open ShrincsGolfCandidate.Lib.Kernel (fr fr_le_fr fr_add card_fiber_mod_le)
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any)
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-! ### 1. Counting through `n ↦ (n % A, n / A)` and 64-bit FRAC point masses -/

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

theorem probEvent_uniform_toNat (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    Pr[fun x : BitVec n => P x.toNat | ($ᵗ BitVec n : ProbComp (BitVec n))] =
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any n]
  rw [tsum_fintype]
  have h1 : ∀ x : BitVec n, (if P x.toNat then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (if P x.toNat then 1 else 0) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_mul, fr, div_eq_mul_inv]
  congr 1
  rw [← map_bvEmb_univ, Finset.filter_map, Finset.card_map, Finset.card_filter]
  push_cast
  rfl

theorem probEvent_uniform_toNat_le (n : Nat) (P : Nat → Prop) [DecidablePred P] (Q : BitVec n → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x → P x.toNat) :
    Pr[Q | ($ᵗ BitVec n : ProbComp (BitVec n))] ≤
      fr ((Finset.range (2 ^ n)).filter P).card (2 ^ n) := by
  rw [← probEvent_uniform_toNat n P]
  exact probEvent_mono fun x _ hx => hQ x hx

theorem probEvent_uniform_card_eq (n : Nat) (Q : BitVec n → Prop) [DecidablePred Q] :
    Pr[Q | ($ᵗ BitVec n : ProbComp (BitVec n))] =
      fr (Fintype.card { x : BitVec n // Q x }) (2 ^ n) := by
  rw [probEvent_eq_tsum_ite]
  simp_rw [probOutput_uniformSample, card_bitVec_any n]
  rw [tsum_fintype]
  have h1 : ∀ x : BitVec n, (if Q x then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (if Q x then 1 else 0) * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_mul, fr, div_eq_mul_inv]
  congr 1
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

theorem card_filter_eq_le (A : Nat) (a : Nat) :
    ((Finset.range A).filter (fun x => x = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  rw [hx.2, hy.2]

theorem card_true (B : Nat) : ((Finset.range B).filter (fun _ : Nat => True)).card = B := by
  simp

theorem toNat_extract (x : BitVec 256) (s w : Nat) :
    (x.extractLsb' s w).toNat = x.toNat / 2 ^ s % 2 ^ w := by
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
  have hc := card_low_eq_le k m g
  rw [hkm] at hc
  refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)).trans ?_
  apply fr_le_fr (by positivity) (by positivity)
  rw [← hkm, pow_add, one_mul, Nat.mul_comm]

theorem probEvent_uniform_eq256_le (g : BitVec 256) :
    Pr[fun x : BitVec 256 => x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (2 ^ 256) := by
  apply probEvent_uniform_lowBits_le 256 0 rfl g.toNat
  intro x hx; subst hx; exact Nat.mod_eq_of_lt x.isLt

/-- Generic 64-bit FRAC reduction point-mass bound: `lo = n % 2^k`, `hi = (n / 2^128 % 2^64) % A`. -/
theorem frac_mass_le (A : Nat) (hA0 : 0 < A) (_hA : A ≤ 2 ^ 64) (k j : Nat) (hkj : k + j = 128)
    (a b : Nat) (Q : BitVec 256 → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q x → x.toNat % 2 ^ k = a ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = b) :
    Pr[Q | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ fr 1 (A * 2 ^ k) + fr 1 (2 ^ (k + 64)) := by
  refine (probEvent_uniform_toNat_le 256
    (fun n => (n % 2 ^ 128) % 2 ^ k = a ∧ (n / 2 ^ 128 % 2 ^ 64) % A = b) Q ?_).trans ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := hQ x hx
    refine ⟨?_, h2⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ 128))]; exact h1
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun a' => a' % 2 ^ k = a)
      (fun m => m % 2 ^ 64 % A = b) (2 ^ 128)
    have hP : ((Finset.range (2 ^ 128)).filter (fun a' => a' % 2 ^ k = a)).card ≤ 2 ^ j := by
      have h := card_low_eq_le k j a
      rw [hkj] at h
      simpa only [and_true] using h
    have hQc : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card ≤
        (2 ^ 64 / A + 1) * 2 ^ 64 := by
      have h := card_range_mul_filter (2 ^ 64) (fun y => y % A = b) (fun _ => True) (2 ^ 64)
      rw [← pow_add, card_true] at h
      have h' : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % A = b)).card =
          ((Finset.range (2 ^ 64)).filter (fun y => y % A = b)).card * 2 ^ 64 := by
        simpa only [and_true] using h
      rw [h']
      exact Nat.mul_le_mul_right _ (card_fiber_mod_le (2 ^ 64) A b)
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
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (A * (2 ^ 64 / A) + A) := by
      rw [pow_add]; ring
    have e2 : (1 * 2 ^ (k + 64) + A * 2 ^ k * 1) * (2 ^ j * 2 ^ k * 2 ^ 64 * 2 ^ 64) =
        (2 ^ j * 2 ^ k * 2 ^ 64) * (2 ^ k * 2 ^ 64) * (2 ^ 64 + A) := by
      rw [pow_add]; ring
    rw [e, e2]
    exact Nat.mul_le_mul_left _ (by omega)

theorem frac_red_fields (A k : Nat) (x : BitVec 256) (g : BitVec 129)
    (hg : g.toNat = (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k) :
    x.toNat % 2 ^ k = g.toNat % 2 ^ k ∧ x.toNat / 2 ^ 128 % 2 ^ 64 % A = g.toNat / 2 ^ k := by
  rw [hg, toNat_extract, toNat_extract]
  have hlo : x.toNat / 2 ^ 0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  simp only [pow_zero, Nat.div_one] at hlo ⊢
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-! ### 2. Exact 4-Word Split Equivalence (`BitVec 256 ≃ (BitVec 64)^4`) -/

def w0Of (x : BitVec 256) : BitVec 64 := x.extractLsb' 0 64
def w1Of (x : BitVec 256) : BitVec 64 := x.extractLsb' 64 64
def w2Of (x : BitVec 256) : BitVec 64 := x.extractLsb' 128 64
def w3Of (x : BitVec 256) : BitVec 64 := x.extractLsb' 192 64

def join4 (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  ((w3 ++ w2) ++ (w1 ++ w0)).cast (by decide)

theorem w0Of_join4 (w0 w1 w2 w3 : BitVec 64) : w0Of (join4 w0 w1 w2 w3) = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [w0Of, join4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi, show i < 128 by omega]

theorem w1Of_join4 (w0 w1 w2 w3 : BitVec 64) : w1Of (join4 w0 w1 w2 w3) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [w1Of, join4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega]

theorem w2Of_join4 (w0 w1 w2 w3 : BitVec 64) : w2Of (join4 w0 w1 w2 w3) = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [w2Of, join4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi, show ¬ (128 + i < 128) by omega, show 128 + i - 128 = i by omega]

theorem w3Of_join4 (w0 w1 w2 w3 : BitVec 64) : w3Of (join4 w0 w1 w2 w3) = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [w3Of, join4, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp [hi, show ¬ (192 + i < 128) by omega, show ¬ (192 + i - 128 < 64) by omega,
    show 192 + i - 128 - 64 = i by omega]

theorem join4_words (x : BitVec 256) : join4 (w0Of x) (w1Of x) (w2Of x) (w3Of x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [join4, w0Of, w1Of, w2Of, w3Of, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  split_ifs with h1 h2 h3
  · simp [h2]
  · simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  · simp [show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega]
  · simp [show i - 128 - 64 < 64 by omega, show 192 + (i - 128 - 64) = i by omega]

def split4Equiv : BitVec 256 ≃ (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) where
  toFun x := (w0Of x, w1Of x, w2Of x, w3Of x)
  invFun w := join4 w.1 w.2.1 w.2.2.1 w.2.2.2
  left_inv := join4_words
  right_inv := fun ⟨w0, w1, w2, w3⟩ => by
    simp [w0Of_join4, w1Of_join4, w2Of_join4, w3Of_join4]

private theorem toNat_ofNat64 {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem mul_add_lt_mul {q Q r R : Nat} (hq : q < Q) (hr : r < R) : q * R + r < Q * R :=
  calc q * R + r < q * R + R := Nat.add_lt_add_left hr _
    _ = (q + 1) * R := (Nat.succ_mul q R).symm
    _ ≤ Q * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hq)

private theorem mul_add_div_right {a b c : Nat} (hb : 0 < b) : (a * b + c) / b = a + c / b := by
  rw [Nat.mul_comm a b, Nat.mul_add_div hb]

/-! ### 3. Exact 4-Word Quotient-Remainder Decoder (`H_wots`) -/

/-- Generic 4-word strict-rejection decoder (`W0 < Q0*R0`, `W1 < Q1*R1`, `W2 < Q2*R2`, `W3 < T3`),
    returning `(W0 % R0, W1 % R1, W2 % R2)`. -/
def decodeProd4 (Q0 R0 Q1 R1 Q2 R2 T3 : Nat) (ans : BitVec 256) :
    Option (Fin R0 × Fin R1 × Fin R2) :=
  let a0 := (w0Of ans).toNat
  let a1 := (w1Of ans).toNat
  let a2 := (w2Of ans).toNat
  let a3 := (w3Of ans).toNat
  if h : a0 < Q0 * R0 ∧ a1 < Q1 * R1 ∧ a2 < Q2 * R2 ∧ a3 < T3 then
    have hR0 : 0 < R0 := by
      rcases Nat.eq_zero_or_pos R0 with rfl | hp
      · simp at h
      · exact hp
    have hR1 : 0 < R1 := by
      rcases Nat.eq_zero_or_pos R1 with rfl | hp
      · simp at h
      · exact hp
    have hR2 : 0 < R2 := by
      rcases Nat.eq_zero_or_pos R2 with rfl | hp
      · simp at h
      · exact hp
    some (⟨a0 % R0, Nat.mod_lt _ hR0⟩, ⟨a1 % R1, Nat.mod_lt _ hR1⟩, ⟨a2 % R2, Nat.mod_lt _ hR2⟩)
  else none

theorem decodeProd4_some_iff {Q0 R0 Q1 R1 Q2 R2 T3 : Nat} (ans : BitVec 256)
    (v : Fin R0 × Fin R1 × Fin R2) :
    decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans = some v ↔
      (w0Of ans).toNat < Q0 * R0 ∧ (w1Of ans).toNat < Q1 * R1 ∧
      (w2Of ans).toNat < Q2 * R2 ∧ (w3Of ans).toNat < T3 ∧
      (w0Of ans).toNat % R0 = v.1.val ∧ (w1Of ans).toNat % R1 = v.2.1.val ∧
      (w2Of ans).toNat % R2 = v.2.2.val := by
  rcases v with ⟨v0, v1, v2⟩
  unfold decodeProd4
  by_cases h : (w0Of ans).toNat < Q0 * R0 ∧ (w1Of ans).toNat < Q1 * R1 ∧
      (w2Of ans).toNat < Q2 * R2 ∧ (w3Of ans).toNat < T3
  · rw [dif_pos h]
    constructor
    · intro heq
      have h1 := Option.some.inj heq
      have c0 := congrArg (fun p : Fin R0 × Fin R1 × Fin R2 => p.1.val) h1
      have c1 := congrArg (fun p : Fin R0 × Fin R1 × Fin R2 => p.2.1.val) h1
      have c2 := congrArg (fun p : Fin R0 × Fin R1 × Fin R2 => p.2.2.val) h1
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, c0, c1, c2⟩
    · rintro ⟨_, _, _, _, c0, c1, c2⟩
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨c0, c1, c2⟩
  · rw [dif_neg h]
    constructor
    · intro heq; cases heq
    · rintro ⟨h0, h1, h2, h3, _⟩; exact absurd ⟨h0, h1, h2, h3⟩ h

/-- Exact constant-fiber bijection for `decodeProd4`: every output `v` has fiber `Fin Q0 × Fin Q1 × Fin Q2 × Fin T3`. -/
def prod4FiberEquiv {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (v : Fin R0 × Fin R1 × Fin R2) :
    { ans : BitVec 256 // decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans = some v } ≃
      (Fin Q0 × Fin Q1 × Fin Q2 × Fin T3) where
  toFun s :=
    have hs := (decodeProd4_some_iff s.1 v).mp s.2
    have hR0 : 0 < R0 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.1.isLt)
    have hR1 : 0 < R1 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.1.isLt)
    have hR2 : 0 < R2 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.isLt)
    (⟨(w0Of s.1).toNat / R0, (Nat.div_lt_iff_lt_mul hR0).mpr hs.1⟩,
     ⟨(w1Of s.1).toNat / R1, (Nat.div_lt_iff_lt_mul hR1).mpr hs.2.1⟩,
     ⟨(w2Of s.1).toNat / R2, (Nat.div_lt_iff_lt_mul hR2).mpr hs.2.2.1⟩,
     ⟨(w3Of s.1).toNat, hs.2.2.2.1⟩)
  invFun f :=
    let b0 := BitVec.ofNat 64 (f.1.val * R0 + v.1.val)
    let b1 := BitVec.ofNat 64 (f.2.1.val * R1 + v.2.1.val)
    let b2 := BitVec.ofNat 64 (f.2.2.1.val * R2 + v.2.2.val)
    let b3 := BitVec.ofNat 64 f.2.2.2.val
    ⟨join4 b0 b1 b2 b3, (decodeProd4_some_iff _ v).mpr (by
      have hb0_lt : f.1.val * R0 + v.1.val < Q0 * R0 := mul_add_lt_mul f.1.isLt v.1.isLt
      have hb1_lt : f.2.1.val * R1 + v.2.1.val < Q1 * R1 := mul_add_lt_mul f.2.1.isLt v.2.1.isLt
      have hb2_lt : f.2.2.1.val * R2 + v.2.2.val < Q2 * R2 := mul_add_lt_mul f.2.2.1.isLt v.2.2.isLt
      have hb3_lt : f.2.2.2.val < T3 := f.2.2.2.isLt
      rw [w0Of_join4, w1Of_join4, w2Of_join4, w3Of_join4,
          toNat_ofNat64 (lt_of_lt_of_le hb0_lt h0), toNat_ofNat64 (lt_of_lt_of_le hb1_lt h1),
          toNat_ofNat64 (lt_of_lt_of_le hb2_lt h2), toNat_ofNat64 (lt_of_lt_of_le hb3_lt h3)]
      refine ⟨hb0_lt, hb1_lt, hb2_lt, hb3_lt, ?_, ?_, ?_⟩
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.1.isLt]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2.1.isLt]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2.2.isLt])⟩
  left_inv s := by
    apply Subtype.ext
    have hs := (decodeProd4_some_iff s.1 v).mp s.2
    have e0 : BitVec.ofNat 64 ((w0Of s.1).toNat / R0 * R0 + v.1.val) = w0Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hs.2.2.2.2.1, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w0Of s.1).isLt]
    have e1 : BitVec.ofNat 64 ((w1Of s.1).toNat / R1 * R1 + v.2.1.val) = w1Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hs.2.2.2.2.2.1, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w1Of s.1).isLt]
    have e2 : BitVec.ofNat 64 ((w2Of s.1).toNat / R2 * R2 + v.2.2.val) = w2Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hs.2.2.2.2.2.2, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w2Of s.1).isLt]
    have e3 : BitVec.ofNat 64 (w3Of s.1).toNat = w3Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w3Of s.1).isLt]
    dsimp only
    rw [e0, e1, e2, e3, join4_words]
  right_inv f := by
    have hR0 : 0 < R0 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.1.isLt)
    have hR1 : 0 < R1 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.1.isLt)
    have hR2 : 0 < R2 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.isLt)
    have hb0_lt : f.1.val * R0 + v.1.val < Q0 * R0 := mul_add_lt_mul f.1.isLt v.1.isLt
    have hb1_lt : f.2.1.val * R1 + v.2.1.val < Q1 * R1 := mul_add_lt_mul f.2.1.isLt v.2.1.isLt
    have hb2_lt : f.2.2.1.val * R2 + v.2.2.val < Q2 * R2 := mul_add_lt_mul f.2.2.1.isLt v.2.2.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · change (w0Of (join4 _ _ _ _)).toNat / R0 = f.1.val
      rw [w0Of_join4, toNat_ofNat64 (lt_of_lt_of_le hb0_lt h0), mul_add_div_right hR0,
        Nat.div_eq_of_lt v.1.isLt, Nat.add_zero]
    · change (w1Of (join4 _ _ _ _)).toNat / R1 = f.2.1.val
      rw [w1Of_join4, toNat_ofNat64 (lt_of_lt_of_le hb1_lt h1), mul_add_div_right hR1,
        Nat.div_eq_of_lt v.2.1.isLt, Nat.add_zero]
    · change (w2Of (join4 _ _ _ _)).toNat / R2 = f.2.2.1.val
      rw [w2Of_join4, toNat_ofNat64 (lt_of_lt_of_le hb2_lt h2), mul_add_div_right hR2,
        Nat.div_eq_of_lt v.2.2.isLt, Nat.add_zero]
    · change (w3Of (join4 _ _ _ _)).toNat = f.2.2.2.val
      rw [w3Of_join4, toNat_ofNat64 (lt_of_lt_of_le f.2.2.2.isLt h3)]

theorem card_prod4_preimage {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (v : Fin R0 × Fin R1 × Fin R2) :
    Fintype.card { ans : BitVec 256 // decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans = some v } =
      Q0 * Q1 * Q2 * T3 := by
  rw [Fintype.card_congr (prod4FiberEquiv h0 h1 h2 h3 v)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem prob_prod4_hit_eq {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (v : Fin R0 × Fin R1 × Fin R2) :
    Pr[fun ans => decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans = some v |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      fr (Q0 * Q1 * Q2 * T3) (2 ^ 256) := by
  rw [probEvent_uniform_card_eq, card_prod4_preimage h0 h1 h2 h3 v]

/-- Filtered 4-word decoder (e.g. `H_wots` with `P v ↔ sum = V ∧ s1_cnt ≤ 1`). -/
def decodeProd4Filter (Q0 R0 Q1 R1 Q2 R2 T3 : Nat)
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) (ans : BitVec 256) :
    Option (Fin R0 × Fin R1 × Fin R2) :=
  match decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans with
  | some v => if P v then some v else none
  | none => none

theorem decodeProd4Filter_some_iff {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) (ans : BitVec 256) (v : Fin R0 × Fin R1 × Fin R2) :
    decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans = some v ↔
      decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans = some v ∧ P v = true := by
  unfold decodeProd4Filter
  cases h : decodeProd4 Q0 R0 Q1 R1 Q2 R2 T3 ans with
  | none => simp
  | some w =>
    by_cases hp : P w = true
    · simp only [hp, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hp⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hEq; cases hEq; exact hp

def prod4FilterFiberEquiv {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) (v : Fin R0 × Fin R1 × Fin R2) (hp : P v = true) :
    { ans : BitVec 256 // decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans = some v } ≃
      (Fin Q0 × Fin Q1 × Fin Q2 × Fin T3) :=
  (Equiv.subtypeEquivRight fun ans => by
    simp [decodeProd4Filter_some_iff, hp]).trans (prod4FiberEquiv h0 h1 h2 h3 v)

theorem prob_prod4Filter_hit_le {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) (v : Fin R0 × Fin R1 × Fin R2) :
    Pr[fun ans => decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans = some v |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      fr (Q0 * Q1 * Q2 * T3) (2 ^ 256) := by
  rw [← prob_prod4_hit_eq h0 h1 h2 h3 v]
  exact probEvent_mono fun ans _ h => ((decodeProd4Filter_some_iff P ans v).mp h).1

/-- Exact product bijection on accepted answers: `{ans // isSome} ≃ {v // P v} × (Fin Q0 × Fin Q1 × Fin Q2 × Fin T3)`. -/
def prod4FilterAcceptEquiv {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) :
    { ans : BitVec 256 // (decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans).isSome = true } ≃
      { v : Fin R0 × Fin R1 × Fin R2 // P v = true } × (Fin Q0 × Fin Q1 × Fin Q2 × Fin T3) where
  toFun := fun ⟨ans, hs⟩ =>
    let v := (decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans).get hs
    have hEq : decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans = some v := (Option.some_get hs).symm
    have hp : P v = true := ((decodeProd4Filter_some_iff P ans v).mp hEq).2
    (⟨v, hp⟩, prod4FilterFiberEquiv h0 h1 h2 h3 P v hp ⟨ans, hEq⟩)
  invFun := fun ⟨⟨v, hp⟩, f⟩ =>
    let s := (prod4FilterFiberEquiv h0 h1 h2 h3 P v hp).symm f
    ⟨s.1, by simp [s.2]⟩
  left_inv := fun ⟨ans, hs⟩ => by
    apply Subtype.ext
    dsimp only
    let v := (decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans).get hs
    have hEq : decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans = some v := (Option.some_get hs).symm
    have hp : P v = true := ((decodeProd4Filter_some_iff P ans v).mp hEq).2
    exact congrArg Subtype.val ((prod4FilterFiberEquiv h0 h1 h2 h3 P v hp).left_inv ⟨ans, hEq⟩)
  right_inv := fun ⟨⟨v, hp⟩, f⟩ => by
    dsimp only
    set s := (prod4FilterFiberEquiv h0 h1 h2 h3 P v hp).symm f
    have hs : decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P s.1 = some v := s.2
    have hget : (decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P s.1).get (by simp [hs]) = v := by
      simp [hs]
    refine Prod.ext (Subtype.ext hget) ?_
    change prod4FilterFiberEquiv h0 h1 h2 h3 P
      ((decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P s.1).get (by simp [hs]))
      (((decodeProd4Filter_some_iff P s.1 _).mp (Option.some_get (by simp [hs])).symm).2)
      ⟨s.1, (Option.some_get (by simp [hs])).symm⟩ = f
    have hfun : ∀ (v' : Fin R0 × Fin R1 × Fin R2) (hv : v' = v) (hp' : P v' = true)
        (hs' : decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P s.1 = some v'),
        prod4FilterFiberEquiv h0 h1 h2 h3 P v' hp' ⟨s.1, hs'⟩ =
          prod4FilterFiberEquiv h0 h1 h2 h3 P v hp s := by
      rintro _ rfl hp' hs'; rfl
    rw [hfun _ hget]
    exact (prod4FilterFiberEquiv h0 h1 h2 h3 P v hp).right_inv f

/-- Exact total acceptance cardinality for `decodeProd4Filter`: `(Q0*Q1*Q2*T3) * |{v | P v}|`. -/
theorem card_prod4Filter_accept {Q0 R0 Q1 R1 Q2 R2 T3 : Nat}
    (h0 : Q0 * R0 ≤ 2 ^ 64) (h1 : Q1 * R1 ≤ 2 ^ 64) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : T3 ≤ 2 ^ 64)
    (P : Fin R0 × Fin R1 × Fin R2 → Bool) :
    Fintype.card { ans : BitVec 256 // (decodeProd4Filter Q0 R0 Q1 R1 Q2 R2 T3 P ans).isSome = true } =
      (Q0 * Q1 * Q2 * T3) * Fintype.card { v : Fin R0 × Fin R1 × Fin R2 // P v = true } := by
  rw [Fintype.card_congr (prod4FilterAcceptEquiv h0 h1 h2 h3 P)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### 4. Exact 4-Word `H_msg` Decoder & Constant-Fiber Bijection -/

/-- Generic 4-word `H_msg` decoder matching `Cubic3S`:
    - `W0 = gate_lo + pos * 2^gLo` (`pos < nPos`, `gate_lo < 2^gLo`)
    - `W1 = path + gate_hi * 2^pBits` (`path < 2^pBits`, `gate_hi < 2^(64 - pBits)`)
    - `gate = gate_lo + gate_hi * 2^gLo < tGate`
    - `W2 < Q2 * R2`, `W3 < Q3 * R3`. -/
def decodeHMsg4 (nPos pBits gLo tGate Q2 R2 Q3 R3 : Nat) (ans : BitVec 256) :
    Option (Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3) :=
  let a0 := (w0Of ans).toNat
  let a1 := (w1Of ans).toNat
  let a2 := (w2Of ans).toNat
  let a3 := (w3Of ans).toNat
  let pos := a0 / 2 ^ gLo
  let path := a1 % 2 ^ pBits
  let gate := a0 % 2 ^ gLo + (a1 / 2 ^ pBits) * 2 ^ gLo
  if h : pos < nPos ∧ gate < tGate ∧ a2 < Q2 * R2 ∧ a3 < Q3 * R3 then
    have hR2 : 0 < R2 := by
      rcases Nat.eq_zero_or_pos R2 with rfl | hp
      · simp at h
      · exact hp
    have hR3 : 0 < R3 := by
      rcases Nat.eq_zero_or_pos R3 with rfl | hp
      · simp at h
      · exact hp
    some (⟨pos, h.1⟩, ⟨path, Nat.mod_lt _ (by positivity)⟩,
          ⟨a2 % R2, Nat.mod_lt _ hR2⟩, ⟨a3 % R3, Nat.mod_lt _ hR3⟩)
  else none

theorem decodeHMsg4_some_iff {nPos pBits gLo tGate Q2 R2 Q3 R3 : Nat} (ans : BitVec 256)
    (v : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3) :
    decodeHMsg4 nPos pBits gLo tGate Q2 R2 Q3 R3 ans = some v ↔
      (w0Of ans).toNat / 2 ^ gLo = v.1.val ∧
      (w1Of ans).toNat % 2 ^ pBits = v.2.1.val ∧
      (w0Of ans).toNat % 2 ^ gLo + ((w1Of ans).toNat / 2 ^ pBits) * 2 ^ gLo < tGate ∧
      (w2Of ans).toNat < Q2 * R2 ∧ (w3Of ans).toNat < Q3 * R3 ∧
      (w2Of ans).toNat % R2 = v.2.2.1.val ∧ (w3Of ans).toNat % R3 = v.2.2.2.val := by
  rcases v with ⟨v0, v1, v2, v3⟩
  unfold decodeHMsg4
  by_cases h : (w0Of ans).toNat / 2 ^ gLo < nPos ∧
      (w0Of ans).toNat % 2 ^ gLo + ((w1Of ans).toNat / 2 ^ pBits) * 2 ^ gLo < tGate ∧
      (w2Of ans).toNat < Q2 * R2 ∧ (w3Of ans).toNat < Q3 * R3
  · rw [dif_pos h]
    constructor
    · intro heq
      have h1 := Option.some.inj heq
      have c0 := congrArg (fun p : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3 => p.1.val) h1
      have c1 := congrArg (fun p : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3 => p.2.1.val) h1
      have c2 := congrArg (fun p : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3 => p.2.2.1.val) h1
      have c3 := congrArg (fun p : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3 => p.2.2.2.val) h1
      exact ⟨c0, c1, h.2.1, h.2.2.1, h.2.2.2, c2, c3⟩
    · rintro ⟨c0, c1, _, _, _, c2, c3⟩
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨c0, c1, c2, c3⟩
  · rw [dif_neg h]
    constructor
    · intro heq; cases heq
    · rintro ⟨c0, _, hg, h2, h3, _, _⟩
      exact absurd ⟨c0 ▸ v0.isLt, hg, h2, h3⟩ h

/-- Exact constant-fiber bijection for `decodeHMsg4`: every `(pos, path, r2, r3)` has exact fiber
    `Fin tGate × Fin Q2 × Fin Q3`. -/
def hmsg4FiberEquiv {nPos pBits gLo tGate Q2 R2 Q3 R3 : Nat}
    (hp : pBits ≤ 64)
    (h0 : nPos * 2 ^ gLo ≤ 2 ^ 64)
    (ht : tGate ≤ 2 ^ (gLo + (64 - pBits)))
    (h2 : Q2 * R2 ≤ 2 ^ 64)
    (h3 : Q3 * R3 ≤ 2 ^ 64)
    (v : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3) :
    { ans : BitVec 256 // decodeHMsg4 nPos pBits gLo tGate Q2 R2 Q3 R3 ans = some v } ≃
      (Fin tGate × Fin Q2 × Fin Q3) where
  toFun s :=
    have hs := (decodeHMsg4_some_iff s.1 v).mp s.2
    have hR2 : 0 < R2 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.1.isLt)
    have hR3 : 0 < R3 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.2.isLt)
    (⟨(w0Of s.1).toNat % 2 ^ gLo + ((w1Of s.1).toNat / 2 ^ pBits) * 2 ^ gLo, hs.2.2.1⟩,
     ⟨(w2Of s.1).toNat / R2, (Nat.div_lt_iff_lt_mul hR2).mpr hs.2.2.2.1⟩,
     ⟨(w3Of s.1).toNat / R3, (Nat.div_lt_iff_lt_mul hR3).mpr hs.2.2.2.2.1⟩)
  invFun f :=
    let gVal := f.1.val
    let gLoPart := gVal % 2 ^ gLo
    let gHiPart := gVal / 2 ^ gLo
    let b0 := BitVec.ofNat 64 (v.1.val * 2 ^ gLo + gLoPart)
    let b1 := BitVec.ofNat 64 (gHiPart * 2 ^ pBits + v.2.1.val)
    let b2 := BitVec.ofNat 64 (f.2.1.val * R2 + v.2.2.1.val)
    let b3 := BitVec.ofNat 64 (f.2.2.val * R3 + v.2.2.2.val)
    ⟨join4 b0 b1 b2 b3, (decodeHMsg4_some_iff _ v).mpr (by
      have hpowG : 0 < 2 ^ gLo := by positivity
      have hpowP : 0 < 2 ^ pBits := by positivity
      have hgl : gLoPart < 2 ^ gLo := Nat.mod_lt _ hpowG
      have hb0_lt : v.1.val * 2 ^ gLo + gLoPart < 2 ^ 64 :=
        lt_of_lt_of_le (mul_add_lt_mul v.1.isLt hgl) h0
      have hghi_lt : gHiPart < 2 ^ (64 - pBits) := by
        rw [Nat.div_lt_iff_lt_mul hpowG, ← pow_add, Nat.add_comm]
        exact lt_of_lt_of_le f.1.isLt ht
      have hb1_lt : gHiPart * 2 ^ pBits + v.2.1.val < 2 ^ 64 := by
        have h2' : 2 ^ (64 - pBits) * 2 ^ pBits = 2 ^ 64 := by
          rw [← pow_add, Nat.sub_add_cancel hp]
        exact h2' ▸ mul_add_lt_mul hghi_lt v.2.1.isLt
      have hb2_lt : f.2.1.val * R2 + v.2.2.1.val < Q2 * R2 := mul_add_lt_mul f.2.1.isLt v.2.2.1.isLt
      have hb3_lt : f.2.2.val * R3 + v.2.2.2.val < Q3 * R3 := mul_add_lt_mul f.2.2.isLt v.2.2.2.isLt
      rw [w0Of_join4, w1Of_join4, w2Of_join4, w3Of_join4,
          toNat_ofNat64 hb0_lt, toNat_ofNat64 hb1_lt,
          toNat_ofNat64 (lt_of_lt_of_le hb2_lt h2), toNat_ofNat64 (lt_of_lt_of_le hb3_lt h3)]
      refine ⟨?_, ?_, ?_, hb2_lt, hb3_lt, ?_, ?_⟩
      · rw [mul_add_div_right hpowG, Nat.div_eq_of_lt hgl, Nat.add_zero]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2.1.isLt]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hgl,
            mul_add_div_right hpowP, Nat.div_eq_of_lt v.2.1.isLt, Nat.add_zero]
        have hd : gLoPart + gHiPart * 2 ^ gLo = gVal := by
          dsimp only [gLoPart, gHiPart]; rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
        rw [hd]; exact f.1.isLt
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2.2.1.isLt]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.2.2.2.isLt])⟩
  left_inv s := by
    apply Subtype.ext
    have hs := (decodeHMsg4_some_iff s.1 v).mp s.2
    have hpowG : 0 < 2 ^ gLo := by positivity
    have hmod_g : ((w0Of s.1).toNat % 2 ^ gLo + (w1Of s.1).toNat / 2 ^ pBits * 2 ^ gLo) % 2 ^ gLo =
        (w0Of s.1).toNat % 2 ^ gLo := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hdiv_g : ((w0Of s.1).toNat % 2 ^ gLo + (w1Of s.1).toNat / 2 ^ pBits * 2 ^ gLo) / 2 ^ gLo =
        (w1Of s.1).toNat / 2 ^ pBits := by
      rw [Nat.add_mul_div_right _ _ hpowG, Nat.div_eq_of_lt (Nat.mod_lt _ hpowG), Nat.zero_add]
    have e0 : BitVec.ofNat 64 (v.1.val * 2 ^ gLo +
        ((w0Of s.1).toNat % 2 ^ gLo + (w1Of s.1).toNat / 2 ^ pBits * 2 ^ gLo) % 2 ^ gLo) = w0Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hmod_g, ← hs.1, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (w0Of s.1).isLt]
    have e1 : BitVec.ofNat 64 (((w0Of s.1).toNat % 2 ^ gLo +
        (w1Of s.1).toNat / 2 ^ pBits * 2 ^ gLo) / 2 ^ gLo * 2 ^ pBits + v.2.1.val) = w1Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hdiv_g, ← hs.2.1, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (w1Of s.1).isLt]
    have e2 : BitVec.ofNat 64 ((w2Of s.1).toNat / R2 * R2 + v.2.2.1.val) = w2Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hs.2.2.2.2.2.1, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (w2Of s.1).isLt]
    have e3 : BitVec.ofNat 64 ((w3Of s.1).toNat / R3 * R3 + v.2.2.2.val) = w3Of s.1 := by
      apply BitVec.eq_of_toNat_eq
      rw [← hs.2.2.2.2.2.2, Nat.mul_comm, Nat.div_add_mod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (w3Of s.1).isLt]
    dsimp only
    rw [e0, e1, e2, e3, join4_words]
  right_inv f := by
    have hpowG : 0 < 2 ^ gLo := by positivity
    have hpowP : 0 < 2 ^ pBits := by positivity
    have hR2 : 0 < R2 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.1.isLt)
    have hR3 : 0 < R3 := Nat.pos_of_ne_zero (by intro hz; subst hz; exact Nat.not_lt_zero _ v.2.2.2.isLt)
    have hgl : f.1.val % 2 ^ gLo < 2 ^ gLo := Nat.mod_lt _ hpowG
    have hb0_lt : v.1.val * 2 ^ gLo + f.1.val % 2 ^ gLo < 2 ^ 64 :=
      lt_of_lt_of_le (mul_add_lt_mul v.1.isLt hgl) h0
    have hghi_lt : f.1.val / 2 ^ gLo < 2 ^ (64 - pBits) := by
      rw [Nat.div_lt_iff_lt_mul hpowG, ← pow_add, Nat.add_comm]
      exact lt_of_lt_of_le f.1.isLt ht
    have hb1_lt : f.1.val / 2 ^ gLo * 2 ^ pBits + v.2.1.val < 2 ^ 64 := by
      have h2' : 2 ^ (64 - pBits) * 2 ^ pBits = 2 ^ 64 := by
        rw [← pow_add, Nat.sub_add_cancel hp]
      exact h2' ▸ mul_add_lt_mul hghi_lt v.2.1.isLt
    have hb2_lt : f.2.1.val * R2 + v.2.2.1.val < Q2 * R2 := mul_add_lt_mul f.2.1.isLt v.2.2.1.isLt
    have hb3_lt : f.2.2.val * R3 + v.2.2.2.val < Q3 * R3 := mul_add_lt_mul f.2.2.isLt v.2.2.2.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · change (w0Of (join4 _ _ _ _)).toNat % 2 ^ gLo +
        (w1Of (join4 _ _ _ _)).toNat / 2 ^ pBits * 2 ^ gLo = f.1.val
      rw [w0Of_join4, w1Of_join4, toNat_ofNat64 hb0_lt, toNat_ofNat64 hb1_lt,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hgl,
          mul_add_div_right hpowP, Nat.div_eq_of_lt v.2.1.isLt, Nat.add_zero,
          Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
    · change (w2Of (join4 _ _ _ _)).toNat / R2 = f.2.1.val
      rw [w2Of_join4, toNat_ofNat64 (lt_of_lt_of_le hb2_lt h2), mul_add_div_right hR2,
          Nat.div_eq_of_lt v.2.2.1.isLt, Nat.add_zero]
    · change (w3Of (join4 _ _ _ _)).toNat / R3 = f.2.2.val
      rw [w3Of_join4, toNat_ofNat64 (lt_of_lt_of_le hb3_lt h3), mul_add_div_right hR3,
          Nat.div_eq_of_lt v.2.2.2.isLt, Nat.add_zero]

theorem card_hmsg4_preimage {nPos pBits gLo tGate Q2 R2 Q3 R3 : Nat}
    (hp : pBits ≤ 64) (h0 : nPos * 2 ^ gLo ≤ 2 ^ 64)
    (ht : tGate ≤ 2 ^ (gLo + (64 - pBits))) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : Q3 * R3 ≤ 2 ^ 64)
    (v : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3) :
    Fintype.card { ans : BitVec 256 // decodeHMsg4 nPos pBits gLo tGate Q2 R2 Q3 R3 ans = some v } =
      tGate * Q2 * Q3 := by
  rw [Fintype.card_congr (hmsg4FiberEquiv hp h0 ht h2 h3 v)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem prob_hmsg4_hit_eq {nPos pBits gLo tGate Q2 R2 Q3 R3 : Nat}
    (hp : pBits ≤ 64) (h0 : nPos * 2 ^ gLo ≤ 2 ^ 64)
    (ht : tGate ≤ 2 ^ (gLo + (64 - pBits))) (h2 : Q2 * R2 ≤ 2 ^ 64) (h3 : Q3 * R3 ≤ 2 ^ 64)
    (v : Fin nPos × Fin (2 ^ pBits) × Fin R2 × Fin R3) :
    Pr[fun ans => decodeHMsg4 nPos pBits gLo tGate Q2 R2 Q3 R3 ans = some v |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      fr (tGate * Q2 * Q3) (2 ^ 256) := by
  rw [probEvent_uniform_card_eq, card_hmsg4_preimage hp h0 ht h2 h3 v]

end ShrincsGolfCandidate.Cubic3S.Security.HitMult4
