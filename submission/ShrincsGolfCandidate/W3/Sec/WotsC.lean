import ShrincsGolf.Oracle
import VCVio.EvalDist.Expectation
import VCVio.EvalDist.IndepProduct

/-!
# Wave 2 WOTS+C Constant-Sum Soundness & Exact-Digit Collision Rate

Proves:
1. `const_sum_exists_lt`: two distinct digit vectors with equal sum must differ with `d' i < d i` at some chain `i`.
2. `exact_digestC_prob`: hitting both `b0 = 8` zero bits and an exact 20-digit base-64 target has probability `2^-128`.
3. `wotsC_unsigned_cases` / `wotsC_signed_cases`: matching WOTS+C endpoints implies either exact signature equality,
   a chain target collision (`val ≠ h t ∧ f t val = h (t + 1)`), or evaluation of a hidden preimage chain value.
4. `stopping_resample`: in a bounded retry table `f : Fin T → BitVec 256`, entries strictly after the first
   accepting counter are independent of the stopping prefix and can be resampled freshly.
-/

namespace ShrincsGolfCandidate.W3.Sec.WotsC

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-- Constant-sum property: if two vectors have the same sum and are not equal,
one coordinate must be strictly smaller. -/
theorem const_sum_exists_lt {ℓ w S : Nat} {d d' : Fin ℓ → Fin w}
    (hd : (∑ i : Fin ℓ, (d i).val) = S)
    (hd' : (∑ i : Fin ℓ, (d' i).val) = S)
    (hne : d' ≠ d) :
    ∃ i : Fin ℓ, (d' i).val < (d i).val := by
  by_contra h
  push Not at h
  have hsum : ∑ i : Fin ℓ, (d i).val = ∑ i : Fin ℓ, (d' i).val := hd.trans hd'.symm
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), (d i).val = (d' i).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp hsum
  apply hne
  funext i
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

/-- `BitVec 6` specialization of `const_sum_exists_lt` for Wave 2 WOTS+C (`ℓ = 20, w = 64, S_t = 670`). -/
theorem const_sum_bv6_exists_lt {d d' : Fin 20 → BitVec 6}
    (hd : (∑ i : Fin 20, (d i).toNat) = 670)
    (hd' : (∑ i : Fin 20, (d' i).toNat) = 670)
    (hne : d' ≠ d) :
    ∃ i : Fin 20, (d' i).toNat < (d i).toNat := by
  by_contra h
  push Not at h
  have hsum : ∑ i : Fin 20, (d i).toNat = ∑ i : Fin 20, (d' i).toNat := hd.trans hd'.symm
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin 20)), (d i).toNat = (d' i).toNat :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp hsum
  apply hne
  funext i
  exact BitVec.eq_of_toNat_eq (heq i (Finset.mem_univ i)).symm

/-- Since `670 < 20 * 63 = 1260`, every valid WOTS+C digit vector has a chain with `d' i < 63`. -/
theorem const_sum_exists_lt_63 {d' : Fin 20 → BitVec 6}
    (hd' : (∑ i : Fin 20, (d' i).toNat) = 670) :
    ∃ i : Fin 20, (d' i).toNat < 63 := by
  by_contra h
  push Not at h
  have hge : 1260 ≤ ∑ i : Fin 20, (d' i).toNat := by
    calc 1260 = ∑ _i : Fin 20, 63 := by decide
      _ ≤ ∑ i : Fin 20, (d' i).toNat := Finset.sum_le_sum fun i _ => h i
  omega

/-- **Exact WOTS+C digest collision probability (`2^-128`).**
For any bijective extraction of `(b0 : BitVec 8, digits : Fin 20 → BitVec 6, rest : BitVec 128)`
from `BitVec 256`, a uniform 256-bit hash hits `(0, target)` with probability exactly `2^-128`. -/
theorem exact_digestC_prob
    (split : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128)
    (target : Fin 20 → BitVec 6) :
    Pr[fun y : BitVec 256 => (split y).1 = 0 ∧ (split y).2.1 = target |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((2 : ENNReal) ^ 128)⁻¹ := by
  let P : BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128 → Prop :=
    fun z => z.1 = 0 ∧ z.2.1 = target
  have hmap : Pr[fun y : BitVec 256 => P (split y) | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[P | ($ᵗ (BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128) : ProbComp _)] := by
    change Pr[P ∘ split | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
    rw [← probEvent_map ($ᵗ BitVec 256) split P]
    rw [probEvent_def, evalSPMF_map_bijective_uniform_cross (α := BitVec 256) split split.bijective, ← probEvent_def]
  change Pr[fun y : BitVec 256 => P (split y) | _] = _
  rw [hmap, probEvent_eq_tsum_ite, tsum_fintype]
  have hcard_bv (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp
  have hcard_tot : Fintype.card (BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128) = 2 ^ 256 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hcard_bv, hcard_bv, hcard_bv, ← pow_mul, ← pow_add, ← pow_add]
  have hterm : ∀ z : BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128,
      (if P z then Pr[= z | ($ᵗ _ : ProbComp _)] else 0) =
      if P z then ((2 : ENNReal) ^ 256)⁻¹ else 0 := by
    intro z
    split
    · rw [probOutput_uniformSample, hcard_tot, Nat.cast_pow, Nat.cast_ofNat]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter P).card = 2 ^ 128 := by
    have hbij : Finset.univ.filter P =
        (Finset.univ : Finset (BitVec 128)).image (fun r => (0, target, r)) := by
      ext ⟨b, d, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨r, rfl, rfl, rfl⟩
      · rintro ⟨r', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h; simpa using h
  rw [hfilt]
  rw [show (256 : Nat) = 128 + 128 by rfl, pow_add,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc]
  have hcast : ((2 ^ 128 : Nat) : ENNReal) = (2 : ENNReal) ^ 128 := by norm_num
  rw [hcast, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-! ### Chain climbing and WOTS+C forgery case analysis -/

/-- Apply `k` chain steps starting from step `s` and value `x`. -/
def chainClimb (f : Nat → BitVec 128 → BitVec 128) : Nat → Nat → BitVec 128 → BitVec 128
  | _, 0, x => x
  | s, k + 1, x => chainClimb f (s + 1) k (f s x)

theorem chainClimb_honest (f : Nat → BitVec 128 → BitVec 128) (h : Nat → BitVec 128)
    (hh : ∀ t, h (t + 1) = f t (h t)) :
    ∀ s k, chainClimb f s k (h s) = h (s + k) := by
  intro s k
  induction k generalizing s with
  | zero => simp [chainClimb]
  | succ k ih =>
      simp only [chainClimb, ← hh s, ih (s + 1)]
      congr 1; omega

/-- A chain target collision at step `t`: a non-honest input maps to the honest next node. -/
def ChainCollision (f : Nat → BitVec 128 → BitVec 128) (h : Nat → BitVec 128)
    (lo hi : Nat) : Prop :=
  ∃ t val, lo ≤ t ∧ t < hi ∧ val ≠ h t ∧ f t val = h (t + 1)

/-- If climbing `k` steps from `(s, x)` reaches `h (s + k)`, then either `x = h s`
or some step in `[s, s + k)` suffered a chain target collision. -/
theorem chainClimb_eq_target_cases (f : Nat → BitVec 128 → BitVec 128) (h : Nat → BitVec 128)
    (_hh : ∀ t, h (t + 1) = f t (h t)) :
    ∀ s k x, chainClimb f s k x = h (s + k) →
      x = h s ∨ ChainCollision f h s (s + k) := by
  intro s k
  induction k generalizing s with
  | zero =>
      intro x hx
      exact Or.inl (by simpa [chainClimb] using hx)
  | succ k ih =>
      intro x hx
      simp only [chainClimb] at hx
      have hsucc : s + (k + 1) = (s + 1) + k := by omega
      rw [hsucc] at hx
      rcases ih (s + 1) (f s x) hx with hnext | ⟨t, val, hlo, hhi, hne, heq⟩
      · by_cases hxs : x = h s
        · exact Or.inl hxs
        · exact Or.inr ⟨s, x, le_rfl, by omega, hxs, hnext⟩
      · exact Or.inr ⟨t, val, by omega, by omega, hne, heq⟩

/-- **Unsigned WOTS+C instance soundness.**
If an adversary produces valid constant-sum digits `d'` and starting values `sig'`
that climb to the honest endpoints `h i 63`, then either some chain hit a target collision
or some chain `i` with `d' i < 63` supplied the exact hidden starting value `h i (d' i)`. -/
theorem wotsC_unsigned_cases
    (f : Fin 20 → Nat → BitVec 128 → BitVec 128)
    (h : Fin 20 → Nat → BitVec 128)
    (hh : ∀ i t, h i (t + 1) = f i t (h i t))
    (d' : Fin 20 → BitVec 6) (sig' : Fin 20 → BitVec 128)
    (hsum' : (∑ i : Fin 20, (d' i).toNat) = 670)
    (hend : ∀ i : Fin 20, chainClimb (f i) (d' i).toNat (63 - (d' i).toNat) (sig' i) = h i 63) :
    (∃ i : Fin 20, ChainCollision (f i) (h i) (d' i).toNat 63) ∨
    (∃ i : Fin 20, (d' i).toNat < 63 ∧ sig' i = h i (d' i).toNat) := by
  obtain ⟨i, hi⟩ := const_sum_exists_lt_63 hsum'
  have hle : (d' i).toNat ≤ 63 := by omega
  have hadd : (d' i).toNat + (63 - (d' i).toNat) = 63 := Nat.add_sub_of_le hle
  have hclimb : chainClimb (f i) (d' i).toNat (63 - (d' i).toNat) (sig' i) =
      h i ((d' i).toNat + (63 - (d' i).toNat)) := by rw [hadd]; exact hend i
  rcases chainClimb_eq_target_cases (f i) (h i) (hh i) (d' i).toNat (63 - (d' i).toNat) (sig' i) hclimb with
    heq | hcoll
  · exact Or.inr ⟨i, hi, heq⟩
  · rw [hadd] at hcoll
    exact Or.inl ⟨i, hcoll⟩

/-- **Signed WOTS+C instance soundness (strong unforgeability).**
Given an honestly signed WOTS+C instance with digit vector `d` (`∑ d = 670`) and honest
values `h i (d i)`, any valid `(d', sig')` with `∑ d' = 670` climbing to `h i 63` satisfies:
1. exact equality `d' = d ∧ ∀ i, sig' i = h i (d i).toNat`, OR
2. a chain target collision at some chain `i` and step `t ∈ [d' i, 63)`, OR
3. a hidden-preimage chain start `d' i < d i` with `sig' i = h i (d' i).toNat`
   (which evaluates the chain at step `d i - 1` on the hidden value `h i (d i - 1)`). -/
theorem wotsC_signed_cases
    (f : Fin 20 → Nat → BitVec 128 → BitVec 128)
    (h : Fin 20 → Nat → BitVec 128)
    (hh : ∀ i t, h i (t + 1) = f i t (h i t))
    (d d' : Fin 20 → BitVec 6) (sig' : Fin 20 → BitVec 128)
    (hsum : (∑ i : Fin 20, (d i).toNat) = 670)
    (hsum' : (∑ i : Fin 20, (d' i).toNat) = 670)
    (hend : ∀ i : Fin 20, chainClimb (f i) (d' i).toNat (63 - (d' i).toNat) (sig' i) = h i 63) :
    (d' = d ∧ ∀ i : Fin 20, sig' i = h i (d i).toNat) ∨
    (∃ i : Fin 20, ChainCollision (f i) (h i) (d' i).toNat 63) ∨
    (∃ i : Fin 20, (d' i).toNat < (d i).toNat ∧ sig' i = h i (d' i).toNat) := by
  by_cases hdeq : d' = d
  · subst hdeq
    by_cases hsig : ∀ i : Fin 20, sig' i = h i (d' i).toNat
    · exact Or.inl ⟨rfl, hsig⟩
    · push Not at hsig
      obtain ⟨i, hne⟩ := hsig
      have hle : (d' i).toNat ≤ 63 := by have := (d' i).isLt; omega
      have hadd : (d' i).toNat + (63 - (d' i).toNat) = 63 := Nat.add_sub_of_le hle
      have hclimb : chainClimb (f i) (d' i).toNat (63 - (d' i).toNat) (sig' i) =
          h i ((d' i).toNat + (63 - (d' i).toNat)) := by rw [hadd]; exact hend i
      rcases chainClimb_eq_target_cases (f i) (h i) (hh i) (d' i).toNat (63 - (d' i).toNat) (sig' i) hclimb with
        heq | hcoll
      · exact absurd heq hne
      · rw [hadd] at hcoll
        exact Or.inr (Or.inl ⟨i, hcoll⟩)
  · obtain ⟨i, hi⟩ := const_sum_bv6_exists_lt hsum hsum' hdeq
    have hle : (d' i).toNat ≤ 63 := by have := (d' i).isLt; omega
    have hadd : (d' i).toNat + (63 - (d' i).toNat) = 63 := Nat.add_sub_of_le hle
    have hclimb : chainClimb (f i) (d' i).toNat (63 - (d' i).toNat) (sig' i) =
        h i ((d' i).toNat + (63 - (d' i).toNat)) := by rw [hadd]; exact hend i
    rcases chainClimb_eq_target_cases (f i) (h i) (hh i) (d' i).toNat (63 - (d' i).toNat) (sig' i) hclimb with
      heq | hcoll
    · exact Or.inr (Or.inr ⟨i, hi, heq⟩)
    · rw [hadd] at hcoll
      exact Or.inr (Or.inl ⟨i, hcoll⟩)

/-! ### Stopping-time resampling for bounded grinding tables -/

/-- Number of trials consumed by `good` on `f : Fin T → α` (stops right after the first `good` hit). -/
def grindStop {α : Type} (good : α → Bool) : {T : Nat} → (Fin T → α) → Nat
  | 0, _ => 0
  | _ + 1, f => if good (f 0) then 1 else 1 + grindStop good (fun i => f i.succ)

theorem grindStop_le {α : Type} (good : α → Bool) : ∀ {T : Nat} (f : Fin T → α), grindStop good f ≤ T
  | 0, _ => le_rfl
  | _ + 1, f => by
      unfold grindStop
      split
      · omega
      · have := grindStop_le good (fun i => f i.succ); omega

/-- Combine prefix `< grindStop good f` from `f` with fresh suffix `≥ grindStop good f` from `r`. -/
def spliceAfterStop {α : Type} (good : α → Bool) {T : Nat} (f r : Fin T → α) : Fin T → α :=
  fun i => if i.val < grindStop good f then f i else r i

private theorem evalSPMF_bind_ignore {β γ : Type} (p : ProbComp β) [NeverFail p] (q : ProbComp γ) :
    𝒮[p >>= fun _ => q] = 𝒮[q] := by
  rw [evalSPMF_ext_iff]
  intro z
  simp [probOutput_bind_const]

/-- **Stopping-time independence**: splicing independent fresh draws strictly after the first
accepting counter does not change the joint distribution of `(grindStop, table)`. -/
theorem stopping_resample {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (good : α → Bool) (T : Nat) :
    𝒮[do let f ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
         let r ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
         pure (spliceAfterStop good f r)] =
    𝒮[Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))] := by
  induction T with
  | zero =>
      simp only [Fin.mOfFn, pure_bind]
      congr 2
  | succ T ih =>
      simp only [Fin.mOfFn, bind_assoc, pure_bind]
      -- Swap `r₀` past `f_tail` so `f₀` is outermost and `r_tail` is paired with `f_tail`.
      have hstep : ∀ x : α,
          𝒮[do let fs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
               let y ← ($ᵗ α : ProbComp α)
               let rs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
               pure (spliceAfterStop good (Fin.cons x fs) (Fin.cons y rs))] =
          𝒮[do let xs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
               pure (Fin.cons x xs)] := by
        intro x
        cases hx : good x
        · -- `good x = false`: `grindStop = 1 + grindStop fs`, so `y` is unused and `rs` splices `fs`.
          have hspl : ∀ (fs rs : Fin T → α) (y : α),
              spliceAfterStop good (Fin.cons x fs) (Fin.cons y rs) =
              Fin.cons (α := fun _ => α) x (spliceAfterStop good fs rs) := by
            intro fs rs y
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [spliceAfterStop, grindStop, hx]
            · intro j
              simp only [spliceAfterStop, grindStop, hx, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
                Bool.false_eq_true, if_false]
              have hiff : (j.val + 1 < 1 + grindStop good fs) ↔ (j.val < grindStop good fs) := by omega
              simp [hiff]
          simp_rw [hspl]
          have hdrop : ∀ (fs : Fin T → α),
              𝒮[do let _y ← ($ᵗ α : ProbComp α)
                   let rs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                   pure (Fin.cons (α := fun _ => α) x (spliceAfterStop good fs rs))] =
              𝒮[do let rs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                   pure (Fin.cons (α := fun _ => α) x (spliceAfterStop good fs rs))] := by
            intro fs
            exact evalSPMF_bind_ignore _ _
          have h1 : 𝒮[do let fs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                         let _y ← ($ᵗ α : ProbComp α)
                         let rs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                         pure (Fin.cons (α := fun _ => α) x (spliceAfterStop good fs rs))] =
              𝒮[Fin.cons x <$> (do let fs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                                   let rs ← Fin.mOfFn T (fun _ => ($ᵗ α : ProbComp α))
                                   pure (spliceAfterStop good fs rs))] := by
            simp only [map_bind, map_pure, evalSPMF_bind]
            congr 1; funext fs
            simpa only [evalSPMF_bind] using hdrop fs
          rw [h1, evalSPMF_map, ih, ← evalSPMF_map]
          simp [map_eq_bind_pure_comp]
        · -- `good x = true`: `grindStop = 1`, so `fs` and `y` are unused; result is `Fin.cons x rs`.
          have hspl : ∀ (fs rs : Fin T → α) (y : α),
              spliceAfterStop good (Fin.cons x fs) (Fin.cons y rs) = Fin.cons x rs := by
            intro fs rs y
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [spliceAfterStop, grindStop, hx]
            · intro j
              simp [spliceAfterStop, grindStop, hx]
          simp_rw [hspl]
          rw [evalSPMF_bind_ignore, evalSPMF_bind_ignore]
      simp only [evalSPMF_bind]
      congr 1; funext x
      simpa only [evalSPMF_bind] using hstep x

end ShrincsGolfCandidate.W3.Sec.WotsC

#print axioms ShrincsGolfCandidate.W3.Sec.WotsC.const_sum_bv6_exists_lt
#print axioms ShrincsGolfCandidate.W3.Sec.WotsC.exact_digestC_prob
#print axioms ShrincsGolfCandidate.W3.Sec.WotsC.wotsC_signed_cases
#print axioms ShrincsGolfCandidate.W3.Sec.WotsC.stopping_resample
