-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchRaw
import ShrincsGolfCandidate.Match.SkelParams

/-! Compare the actual Merkle reduction with independent uniform bucket draws.
All expectations below may be taken after fixing the earlier lists. -/

namespace ShrincsGolfCandidate.S2769.BiasedJoin
open Finset BigOperators
open ShrincsGolfCandidate.Match (ex_pull ex_le_ex pr cntS pT cntU pr_cntS_of_pull node_raw_of_tail)
noncomputable section

def factor : ℝ := 1 + 135 / 2^64
def bound : ℝ := 1 / (1 - 135 * 2^21 / 2^64)

theorem one_le : 1 ≤ factor := by norm_num [factor]

/-- A form of Bernoulli that does not expand any long power. -/
theorem factor_le (n : ℕ) (hn : n ≤ 2^21) : factor ^ n ≤ bound := by
  let d : ℝ := 135 / 2^64
  have hd : 0 ≤ d := by unfold d; positivity
  have aux (k : ℕ) : (1 - k*d) * factor^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans one_le) k)) ih
      change (1 - (k+1 : ℝ)*d)*(1+d) ≤ _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]
  rw [bound, le_div_iff₀ (by norm_num), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans one_le) n)) (aux n)
  have he : (n : ℝ) ≤ 2^21 := by exact_mod_cast hn
  unfold d
  linarith

def residue {c : ℕ} (hc : 0 < c) (x : ShrincsGolfCandidate.S2795.Node) : Fin c :=
  ⟨x.toNat % c, Nat.mod_lt _ hc⟩

abbrev Answer := BitVec 256

private theorem value (v : Answer) :
    (merkleNodeOf v).toNat = v.toNat % 2^120 + v.toNat / 2^128 % 2^64 % HI_A * 2^120 := by
  simpa only [leafNodeOf, leafLo, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one,
    Nat.shiftRight_eq_div_pow] using leafNodeOf_toNat 0 v

/-- Fixing the residue leaves the quotient of the node, eight unused low bits,
the quotient of the high limb and the final limb. -/
theorem atom {c : ℕ} (hc : 0 < c) (hd : c ∣ MERKLE_RADIX) (r : Fin c) :
    (#{v : Answer | residue hc (merkleNodeOf v) = r} : ℝ) * Fintype.card (Fin c)
      ≤ factor * Fintype.card Answer := by
  let Q := MERKLE_RADIX / c
  have he : Q * c = MERKLE_RADIX := Nat.div_mul_cancel hd
  have h : #{v : Answer | residue hc (merkleNodeOf v) = r} ≤
      #(range Q ×ˢ (range (2^8) ×ˢ (range (2^64 / HI_A + 1) ×ˢ range (2^64)))) := by
    refine card_le_card_of_injOn (fun v =>
      ((merkleNodeOf v).toNat / c, v.toNat / 2^120 % 2^8, v.toNat / 2^128 % 2^64 / HI_A,
        v.toNat / 2^192)) (fun v _ => ?_) ?_
    · simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
      refine ⟨(Nat.div_lt_iff_lt_mul hc).mpr ?_, ?_⟩
      · rw [he]
        exact (inLeaf_leafNodeOf 0 v).inMerkle
      · have := v.isLt
        unfold HI_A
        omega
    · intro v hv w hw e
      have hh := ((mem_filter.mp hv).2).trans (mem_filter.mp hw).2.symm
      have em : (merkleNodeOf v).toNat % c = (merkleNodeOf w).toNat % c := congrArg Fin.val hh
      simp only [Prod.mk.injEq] at e
      have eq : (merkleNodeOf v).toNat = (merkleNodeOf w).toNat := by
        have a := Nat.mod_add_div (merkleNodeOf v).toNat c
        rw [em, e.1, Nat.mod_add_div] at a
        exact a.symm
      rw [value, value] at eq
      unfold HI_A at e eq
      apply BitVec.eq_of_toNat_eq
      omega
  simp only [card_product, card_range] at h
  have hn := Nat.mul_le_mul_right c h
  rw [mul_right_comm Q, he] at hn
  rw [Fintype.card_fin, Fintype.card_bitVec]
  refine le_trans (b := ((MERKLE_RADIX * (2^8 * ((2^64 / HI_A + 1) * 2^64)) : ℕ) : ℝ)) ?_ ?_
  · exact_mod_cast hn
  · norm_num [MERKLE_RADIX, HI_A, factor]

section Transfer
variable {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R] [DecidableEq R]

/-- No independence is required of the cost and the observations. -/
theorem compare (p : V → R) (a : ℝ)
    (hp : ∀ r, (#{v | p v = r} : ℝ) * Fintype.card R ≤ a * Fintype.card V)
    (f : R → ℝ) (hf : ∀ r, 0 ≤ f r) :
    𝔼 v, f (p v) ≤ a * 𝔼 r, f r := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),
    ← sum_fiberwise (s := univ) (g := p) (f := fun v => f (p v)), sum_mul, mul_sum, sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [sum_congr rfl (g := fun _ => f r) (fun v hv => by rw [(mem_filter.mp hv).2]),
    sum_const, nsmul_eq_mul, mul_right_comm, mul_right_comm a]
  exact mul_le_mul_of_nonneg_right (hp r) (hf r)

/-- For any cost of a padded stream, including a cost read at a stopping time. -/
theorem stream {ι : Type} [Fintype ι] [DecidableEq ι] (p : V → R)
    (hp : ∀ r, (#{v | p v = r} : ℝ) * Fintype.card R ≤ factor * Fintype.card V)
    (F : (ι → R) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    𝔼 h : ι → V, F (fun i => p (h i)) ≤ factor ^ Fintype.card ι * 𝔼 r, F r := by
  classical
  refine compare (fun h : ι → V => fun i => p (h i)) _ (fun r => ?_) F hF
  have E : ({h : ι → V | (fun i => p (h i)) = r} : Finset _) =
      Fintype.piFinset (fun i => {v | p v = r i}) := by
    ext h
    simp [Fintype.mem_piFinset, funext_iff]
  rw [E, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fun, Nat.cast_prod,
    Nat.cast_pow, Nat.cast_pow]
  simpa only [prod_mul_distrib, prod_const, card_univ] using
    (prod_le_prod (s := (univ : Finset ι)) (fun i _ => by positivity) (fun i _ => hp (r i)))

/-- Once earlier lists are fixed the selected inputs must be distinct.
Unselected cells of the random function incur no bias charge. -/
theorem pull {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [DecidableEq V]
    (p : V → R) (hp : ∀ r, (#{v | p v = r} : ℝ) * Fintype.card R ≤ factor * Fintype.card V)
    (e : ι → γ) (he : Function.Injective e) (F : (ι → R) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    𝔼 h : γ → V, F (fun i => p (h (e i))) ≤ factor ^ Fintype.card ι * 𝔼 r, F r := by
  classical
  exact (ex_pull (id : V → V) (fun v => by simp [filter_eq']) e he
    (fun g => F (fun i => p (g i)))).trans_le (stream p hp F hF)

end Transfer

/-- Average over a fresh random table after fixing any prior history. The
stopping rule, costs and distinct inputs may all depend on this history. -/
theorem conditional {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {c : ℕ} (hc : 0 < c) (hd : c ∣ MERKLE_RADIX)
    (e : ι → γ) (he : Function.Injective e) (F : (ι → Fin c) → ℝ) (hF : ∀ r, 0 ≤ F r)
    (hn : Fintype.card ι ≤ 2^21) :
    𝔼 h : γ → Answer, F (fun i => residue hc (merkleNodeOf (h (e i)))) ≤ bound * 𝔼 r, F r := by
  let : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  exact (pull (fun v => residue hc (merkleNodeOf v)) (atom hc hd) e he F hF).trans
    (mul_le_mul_of_nonneg_right (factor_le _ hn) (expect_nonneg fun r _ => hF r))

section Lists
variable {γ : Type} [Fintype γ] [DecidableEq γ] {c : ℕ} (hc : 0 < c) (hd : c ∣ MERKLE_RADIX)
include hd

/-- Only the inspected prefixes need to fit the comparison budget. -/
theorem short (I J : Finset γ) (h : Disjoint I J) {n m T : ℕ}
    (hn : n ≤ #I) (hm : m ≤ #J) (hs : n+m ≤ 2^21) :
    pr (fun g => cntS (fun v => residue hc (merkleNodeOf v)) I J g < T) ≤
      bound * pT (Fin c) n m T := by
  refine pr_cntS_of_pull _ _ _ h hn hm bound fun e he F hF => ?_
  exact conditional hc hd e he F hF (by simpa using hs)

/-- Removing one twin pair requires a residue tail on the remaining inputs.
The two-twin term only uses the maximum point mass of a whole node. -/
theorem twin_free (κ : ℝ)
    (hκ : ∀ y, (#{v : Answer | merkleNodeOf v = y} : ℝ) ≤ κ * Fintype.card Answer)
    (U I J : Finset γ) (h : Disjoint I J) (hI : I ⊆ U) (hJ : J ⊆ U)
    {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (hs : n+n ≤ 2^21) (δ : ℝ)
    (d1 : pT (Fin c) (n - 2) n T ≤ δ) (d2 : pT (Fin c) (n - 1) (n - 1) T ≤ δ)
    (d3 : pT (Fin c) n (n - 2) T ≤ δ) :
    pr (fun g : γ → Answer => cntU (residue hc) U I J (fun x => merkleNodeOf (g x)) < T) ≤
      bound * pT (Fin c) n n T + (M : ℝ)^2 * (κ * (bound * δ)) + (M : ℝ)^4 * κ^2 :=
  node_raw_of_tail merkleNodeOf κ hκ (residue hc) U I J h hI hJ hn hm hM bound δ
    (by norm_num [bound]) (fun X Y h _ _ hi hj _ _ => short hc hd X Y h hi hj (by omega)) d1 d2 d3

end Lists

/-- Conditional cost pairs for adaptive residue draws. A leaf stops immediately,
so exhaustion and early return may have different nonnegative costs. A branch
can choose its modulus using all earlier outcomes. Common randomness is free. -/
inductive Stopped : ℕ → ℝ → ℝ → Prop where
  | stop {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : Stopped n x x
  | draw {n c : ℕ} (hc : 0 < c) (hd : c ∣ MERKLE_RADIX) (a b : Fin c → ℝ)
      (next : ∀ r, Stopped n (a r) (b r)) :
      Stopped (n+1) (𝔼 v : Answer, a (residue hc (merkleNodeOf v))) (𝔼 r, b r)
  | mix {n : ℕ} {Ω : Type} [Fintype Ω] (a b : Ω → ℝ)
      (next : ∀ r, Stopped n (a r) (b r)) : Stopped n (𝔼 r, a r) (𝔼 r, b r)

theorem Stopped.compare_pow {n : ℕ} {x y : ℝ} (h : Stopped n x y) :
    0 ≤ y ∧ x ≤ factor^n * y := by
  induction h with
  | stop hx => exact ⟨hx, le_mul_of_one_le_left hx (one_le_pow₀ one_le)⟩
  | @draw n c hc hd a b _ ih =>
    let : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
    refine ⟨expect_nonneg fun r _ => (ih r).1, ?_⟩
    have hu := compare (fun v => residue hc (merkleNodeOf v)) factor (atom hc hd) b
      (fun r => (ih r).1)
    rw [pow_succ, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans one_le) n))
    rw [mul_expect]
    exact ex_le_ex fun v => (ih _).2
  | mix a b _ ih =>
    refine ⟨expect_nonneg fun r _ => (ih r).1, ?_⟩
    rw [mul_expect]
    exact ex_le_ex fun r => (ih r).2

theorem Stopped.le {n : ℕ} {x y : ℝ} (h : Stopped n x y) (hn : n ≤ 2^21) :
    x ≤ bound * y :=
  h.compare_pow.2.trans (mul_le_mul_of_nonneg_right (factor_le n hn) h.compare_pow.1)

end
end ShrincsGolfCandidate.S2769.BiasedJoin
