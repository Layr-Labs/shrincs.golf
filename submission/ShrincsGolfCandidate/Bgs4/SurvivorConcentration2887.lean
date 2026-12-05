import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Phase 1: a factorial-moment survivor bound for the proposed 2887-byte parameters

This standalone module changes no scheme parameter or exported submission theorem.
The decisive result is `survivor_layer01`: joint subset failure bounds with exponents
12 and 15 imply tails at 30,000,000 and 10,000 failed leaves, respectively, of at most
2^-147. It uses moments of orders 2048 and 512, not the much weaker union bound over
subsets whose size equals the tail threshold. No independence assumption is made.

`joint_bound_of_exact_count` matches the integer equality exported by the existing
`Ext16b.card_allFail`. Its remaining premise is the one-leaf rejection bound for the
new counter range. This module does not port that range or the probability interface.

For a nonempty uniform finite sample space, `bad.card * 2^E <= sample.card` is exactly the
probability bound `Pr[bad] <= 2^-E`, without division or floating-point arithmetic.
Only Mathlib is imported: the scratch project's older candidate is not used as evidence
about dadon's tree. Full security, cap, machine and comparator proofs remain unported.
-/

namespace ShrincsGolfCandidate.Bgs4.SurvivorConcentration2887

open scoped BigOperators

section Counting

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

/-- Double-count pairs (sample, failed m-subset), retaining the multiplicity
`choose(K,m)` of every sample with at least K failures. -/
theorem card_tail_mul_choose_le (s : Finset α) (F : Ω → Finset α)
    (hF : ∀ ω, F ω ⊆ s) (K m : ℕ) :
    (Finset.univ.filter fun ω => K ≤ (F ω).card).card * K.choose m ≤
      ∑ t ∈ s.powersetCard m, (Finset.univ.filter fun ω => t ⊆ F ω).card := by
  classical
  have hsub (ω : Ω) : (s.powersetCard m).filter (fun t => t ⊆ F ω) =
      (F ω).powersetCard m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hc⟩, ht⟩; exact ⟨ht, hc⟩
    · rintro ⟨ht, hc⟩; exact ⟨⟨ht.trans (hF ω), hc⟩, ht⟩
  have hcount : (∑ ω : Ω, (F ω).card.choose m) =
      ∑ t ∈ s.powersetCard m, (Finset.univ.filter fun ω => t ⊆ F ω).card := by
    calc _ = ∑ ω : Ω, ((s.powersetCard m).filter fun t => t ⊆ F ω).card := by
            simp only [hsub, Finset.card_powersetCard]
      _ = _ := by simp only [Finset.card_filter]; rw [Finset.sum_comm]
  rw [← hcount]
  calc _ = ∑ ω : Ω, if K ≤ (F ω).card then K.choose m else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun ω _ => by
      split_ifs with h
      · exact Nat.choose_le_choose m h
      · exact Nat.zero_le _

/-- Exact finite factorial-moment Markov inequality, with the joint subset
probabilities supplied as integer inequalities. -/
theorem factorial_moment_bound (s : Finset α) (F : Ω → Finset α)
    (hF : ∀ ω, F ω ⊆ s) (K m b : ℕ)
    (hjoint : ∀ t ∈ s.powersetCard m,
      (Finset.univ.filter fun ω => t ⊆ F ω).card * 2 ^ (b * m) ≤ Fintype.card Ω) :
    (Finset.univ.filter fun ω => K ≤ (F ω).card).card * K.choose m * 2 ^ (b * m) ≤
      Fintype.card Ω * s.card.choose m := by
  have h := Nat.mul_le_mul_right (2 ^ (b * m)) (card_tail_mul_choose_le s F hF K m)
  refine h.trans ?_
  rw [Finset.sum_mul]
  calc _ ≤ ∑ _t ∈ s.powersetCard m, Fintype.card Ω :=
          Finset.sum_le_sum fun t ht => hjoint t ht
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, Nat.mul_comm]

/-- A conveniently checkable sufficient certificate. Unlike a K-subset union bound,
the moment order m can be much smaller than K. -/
theorem tail_le_of_power_certificate (s : Finset α) (F : Ω → Finset α)
    (hF : ∀ ω, F ω ⊆ s) (K m b E : ℕ) (hm : m ≤ K)
    (hjoint : ∀ t ∈ s.powersetCard m,
      (Finset.univ.filter fun ω => t ⊆ F ω).card * 2 ^ (b * m) ≤ Fintype.card Ω)
    (hnum : s.card ^ m * 2 ^ E ≤ (K + 1 - m) ^ m * 2 ^ (b * m)) :
    (Finset.univ.filter fun ω => K ≤ (F ω).card).card * 2 ^ E ≤ Fintype.card Ω := by
  classical
  let A := (Finset.univ.filter fun ω => K ≤ (F ω).card).card
  let N := Fintype.card Ω
  have h := Nat.mul_le_mul_right m.factorial (factorial_moment_bound s F hF K m b hjoint)
  have hd : A * K.descFactorial m * 2 ^ (b * m) ≤ N * s.card.descFactorial m := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, A, N, mul_assoc, mul_comm,
      mul_left_comm] using h
  have hp : A * ((K + 1 - m) ^ m * 2 ^ (b * m)) ≤ N * s.card ^ m := by
    calc _ ≤ A * K.descFactorial m * 2 ^ (b * m) := by
              simpa only [mul_assoc] using
                Nat.mul_le_mul_right (2 ^ (b * m))
                  (Nat.mul_le_mul_left A (Nat.pow_sub_le_descFactorial K m))
      _ ≤ N * s.card.descFactorial m := hd
      _ ≤ _ := Nat.mul_le_mul_left N (Nat.descFactorial_le_pow s.card m)
  have hc : (A * 2 ^ E) * ((K + 1 - m) ^ m * 2 ^ (b * m)) ≤
      N * ((K + 1 - m) ^ m * 2 ^ (b * m)) := by
    calc _ = (A * ((K + 1 - m) ^ m * 2 ^ (b * m))) * 2 ^ E := by ring
      _ ≤ (N * s.card ^ m) * 2 ^ E := Nat.mul_le_mul_right _ hp
      _ = N * (s.card ^ m * 2 ^ E) := by ring
      _ ≤ _ := Nat.mul_le_mul_left N hnum
  exact Nat.le_of_mul_le_mul_right hc (by
    apply Nat.mul_pos
    · exact Nat.pow_pos (by omega)
    · exact Nat.pow_pos (by decide))

/-- The decisive new concentration result for the two large layers, with all
numeric certificates kernel checked. The conclusion is a probability bound 2^-147. -/
theorem survivor_layer01 (s : Finset α) (F : Ω → Finset α) (hF : ∀ ω, F ω ⊆ s)
    (l : Fin 2)
    (hn : s.card = if l.val = 0 then 111669149696 else 218103808)
    (hjoint : ∀ t ∈ s.powersetCard (if l.val = 0 then 2048 else 512),
      (Finset.univ.filter fun ω => t ⊆ F ω).card *
        2 ^ ((if l.val = 0 then 12 else 15) * (if l.val = 0 then 2048 else 512)) ≤
          Fintype.card Ω) :
    (Finset.univ.filter fun ω => (if l.val = 0 then 30000000 else 10000) ≤ (F ω).card).card *
      2 ^ 147 ≤ Fintype.card Ω := by
  fin_cases l
  · change s.card = 111669149696 at hn
    apply tail_le_of_power_certificate s F hF 30000000 2048 12 147 (by decide) hjoint
    rw [hn]
    decide +kernel
  · change s.card = 218103808 at hn
    apply tail_le_of_power_certificate s F hF 10000 512 15 147 (by decide) hjoint
    rw [hn]
    decide +kernel

end Counting

/-- Algebraic bridge from the *existing* exact joint count shape `card_allFail`
to the hypothesis above. The one-leaf bound must be reproved for changed counters. -/
theorem joint_bound_of_exact_count (A N base rej R m b : ℕ) (hbase : 0 < base)
    (hcount : A * base ^ (m * R) = N * rej ^ (m * R))
    (hone : rej ^ R * 2 ^ b ≤ base ^ R) : A * 2 ^ (b * m) ≤ N := by
  have hp := Nat.pow_le_pow_left hone m
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hp
  have hc : (A * 2 ^ (b * m)) * base ^ (m * R) ≤ N * base ^ (m * R) := by
    calc _ = (A * base ^ (m * R)) * 2 ^ (b * m) := by ring
      _ = (N * rej ^ (m * R)) * 2 ^ (b * m) := by rw [hcount]
      _ = N * (rej ^ (R * m) * 2 ^ (b * m)) := by rw [Nat.mul_comm m R]; ring
      _ ≤ N * base ^ (R * m) := Nat.mul_le_mul_left N hp
      _ = _ := by rw [Nat.mul_comm R m]
  exact Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hbase)

/-- Direct source-shaped corollary: exact `card_allFail` counts plus a one-leaf
bound suffice. No probabilistic independence hypothesis or `PRTailHyp` is used. -/
theorem survivor_layer01_of_exact_count {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (F : Ω → Finset α) (hF : ∀ ω, F ω ⊆ s) (l : Fin 2)
    (hn : s.card = if l.val = 0 then 111669149696 else 218103808)
    (base rej R : ℕ) (hbase : 0 < base)
    (hleaf : rej ^ R * 2 ^ (if l.val = 0 then 12 else 15) ≤ base ^ R)
    (hcount : ∀ t ∈ s.powersetCard (if l.val = 0 then 2048 else 512),
      (Finset.univ.filter fun ω => t ⊆ F ω).card * base ^ (t.card * R) =
        Fintype.card Ω * rej ^ (t.card * R)) :
    (Finset.univ.filter fun ω => (if l.val = 0 then 30000000 else 10000) ≤ (F ω).card).card *
      2 ^ 147 ≤ Fintype.card Ω := by
  apply survivor_layer01 s F hF l hn
  intro t ht
  have hc := hcount t ht
  rw [(Finset.mem_powersetCard.mp ht).2] at hc
  exact joint_bound_of_exact_count _ _ base rej R _ _ hbase hc hleaf

/-- The two small-layer union-bound certificates need only the relaxed 147-bit
per-layer target. They do not satisfy the old 161-bit top-layer target. -/
theorem survivor_layer2_numeric :
    425984 ^ 50 * 2 ^ 147 ≤ Nat.factorial 50 * 2 ^ (18 * 50) := by decide +kernel

theorem survivor_layer3_numeric :
    416 ^ 7 * 2 ^ 147 ≤ Nat.factorial 7 * 2 ^ (28 * 7) := by decide +kernel

/-- Fewer than the four proposed thresholds loses at most this many positions. -/
theorem survivor_loss_numeric :
    (30000000 - 1) + 512 * (10000 - 1) + 262144 * (50 - 1) + 268435456 * (7 - 1) =
      1658577279 ∧ 1658577279 + 110000000000 + 10572417 = 111669149696 := by decide +kernel

/-- A binomial-theorem certificate for `choose((d+1)h,h)`, avoiding real
exponentials and Stirling approximations entirely. -/
theorem choose_mul_le_of_certificate (d c h : ℕ) (hd : 0 < d)
    (hc : (d + 1) ^ (d + 1) ≤ c * d ^ d) : ((d + 1) * h).choose h ≤ c ^ h := by
  have ht : d ^ (d * h) * ((d + 1) * h).choose h ≤ (d + 1) ^ ((d + 1) * h) := by
    calc _ = 1 ^ h * d ^ ((d + 1) * h - h) * ((d + 1) * h).choose h := by
              simp only [one_pow, one_mul, add_mul, Nat.add_sub_cancel]
      _ ≤ (1 + d) ^ ((d + 1) * h) := by
        rw [add_pow]
        simpa only [Nat.cast_id] using
          (Finset.single_le_sum (a := h) (s := Finset.range ((d + 1) * h + 1))
            (f := fun i : ℕ => (1 : ℕ) ^ i * d ^ ((d + 1) * h - i) * ((d + 1) * h).choose i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by nlinarith)))
      _ = _ := by rw [Nat.add_comm 1 d]
  have hp := Nat.pow_le_pow_left hc h
  rw [mul_pow, ← pow_mul, ← pow_mul] at hp
  have hm : ((d + 1) * h).choose h * d ^ (d * h) ≤ c ^ h * d ^ (d * h) := by
    calc _ = d ^ (d * h) * ((d + 1) * h).choose h := Nat.mul_comm _ _
      _ ≤ (d + 1) ^ ((d + 1) * h) := ht
      _ ≤ _ := hp
  exact Nat.le_of_mul_le_mul_right hm (Nat.pow_pos hd)

theorem choose16_le (h : ℕ) : (16 * h).choose h ≤ 48 ^ h :=
  choose_mul_le_of_certificate 15 48 h (by decide) (by decide +kernel)

theorem choose32_le (h : ℕ) : (32 * h).choose h ≤ 96 ^ h :=
  choose_mul_le_of_certificate 31 96 h (by decide) (by decide +kernel)

/-- Integer version of the improved concentration tail: dividing by `2^(b*h)`
gives a bound `2^-E`. The source's 16- and 32-part events use c=6 and c=7. -/
theorem scaled_choose_tail (d c h b E : ℕ) (hb : c ≤ b)
    (hchoose : (d * h).choose h ≤ 2 ^ (c * h)) (hE : E ≤ (b - c) * h) :
    (d * h).choose h * 2 ^ E ≤ 2 ^ (b * h) := by
  calc _ ≤ 2 ^ (c * h) * 2 ^ ((b - c) * h) :=
          Nat.mul_le_mul hchoose (Nat.pow_le_pow_right (by decide) hE)
    _ = _ := by rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hb]

theorem concentration16 (h b E : ℕ) (hb : 6 ≤ b) (hE : E ≤ (b - 6) * h) :
    (16 * h).choose h * 2 ^ E ≤ 2 ^ (b * h) := by
  apply scaled_choose_tail 16 6 h b E hb _ hE
  calc _ ≤ 48 ^ h := choose16_le h
    _ ≤ (2 ^ 6) ^ h := Nat.pow_le_pow_left (by decide) h
    _ = _ := (pow_mul 2 6 h).symm

theorem concentration32 (h b E : ℕ) (hb : 7 ≤ b) (hE : E ≤ (b - 7) * h) :
    (32 * h).choose h * 2 ^ E ≤ 2 ^ (b * h) := by
  apply scaled_choose_tail 32 7 h b E hb _ hE
  calc _ ≤ 96 ^ h := choose32_le h
    _ ≤ (2 ^ 7) ^ h := Nat.pow_le_pow_left (by decide) h
    _ = _ := (pow_mul 2 7 h).symm

#print axioms survivor_layer01
#print axioms joint_bound_of_exact_count
#print axioms survivor_layer01_of_exact_count
#print axioms concentration16
#print axioms concentration32

end ShrincsGolfCandidate.Bgs4.SurvivorConcentration2887
