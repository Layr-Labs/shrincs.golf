import ShrincsGolfCandidate.W2.Prob.Geometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact Concrete Acceptance Probabilities for Wave 2 Grinding Predicates

Proves against uniform `BitVec 256`:
* **`powGood` (`H_msg` PoW):**
  `goodProb powGood = 111 / 2^24`, `badProb powGood = 1 - 111 / 2^24`.
* **`wotsDigestGood` (WOTS+C `w = 64, ℓ = 20, b₀ = 8, S_t = 660`):**
  Exact count `|A(20, 64, 660)| = 5,975,499,113,246,168,898,441,896,884,886,260` via the 11-term
  inclusion-exclusion identity (zero DP tables, zero kernel recursion), giving
  `7 / 400,000 ≤ goodProb wotsDigestGood` and `badProb wotsDigestGood ≤ 1 - 7 / 400,000`.
-/

namespace ShrincsGolfCandidate.W2.Prob
open OracleComp ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W2.Spec Finset
open scoped ENNReal NNReal

/-! ### Helper: `badProb` upper bound from `goodProb` lower bound -/

theorem badProb_le_of_goodProb_ge {good : BitVec 256 → Bool} {p : ℝ≥0} (hp1 : p ≤ 1)
    (hgood : (p : ℝ≥0∞) ≤ goodProb good) :
    badProb good ≤ ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  have hsum := goodProb_add_badProb good
  have h1 : (p : ℝ≥0∞) + badProb good ≤ 1 := by
    calc (p : ℝ≥0∞) + badProb good ≤ goodProb good + badProb good := by gcongr
      _ = 1 := hsum
  have hsub : (1 : ℝ≥0∞) = (p : ℝ≥0∞) + ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp1, ENNReal.coe_one]
  rw [hsub] at h1
  exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp h1

theorem badProb_le_ofReal_of_nnreal {good : BitVec 256 → Bool} {p : ℝ≥0} (hp1 : p ≤ 1)
    (h : badProb good ≤ ((1 - p : ℝ≥0) : ℝ≥0∞)) :
    badProb good ≤ ENNReal.ofReal (1 - (p : ℝ)) := by
  have hnn : (0 : ℝ) ≤ 1 - (p : ℝ) := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  have heq : ENNReal.ofReal (1 - (p : ℝ)) = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    congr 1
    ext
    simp [NNReal.coe_sub hp1]
  rwa [heq]

/-! ### 1. Exact `H_msg` PoW acceptance probability (`111 / 2^24`) -/

private def equivPow : BitVec 256 ≃ BitVec 24 × BitVec 232 where
  toFun d := (d.extractLsb' 0 24, d.extractLsb' 24 232)
  invFun p := leCat p.1 p.2
  left_inv d := leCat_extractLsb' (m := 24) (n := 232) d
  right_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp

theorem card_powGood :
    (Finset.univ.filter (fun d : BitVec 256 => powGood d = true)).card = POW_THRESH * 2 ^ 232 := by
  rw [← Fintype.card_subtype]
  let e : {d : BitVec 256 // powGood d = true} ≃ Fin POW_THRESH × BitVec 232 := {
    toFun := fun ⟨d, hd⟩ =>
      (⟨(d.extractLsb' 0 24).toNat, by
        unfold powGood powVal at hd
        exact of_decide_eq_true hd⟩,
       d.extractLsb' 24 232)
    invFun := fun ⟨k, rest⟩ =>
      ⟨equivPow.symm (BitVec.ofNat 24 k.val, rest), by
        have hfst : (equivPow (equivPow.symm (BitVec.ofNat 24 k.val, rest))).1 =
            BitVec.ofNat 24 k.val :=
          congrArg Prod.fst (equivPow.apply_symm_apply (BitVec.ofNat 24 k.val, rest))
        change (equivPow.symm (BitVec.ofNat 24 k.val, rest)).extractLsb' 0 24 = _ at hfst
        have hlt24 : k.val < 2 ^ 24 := Nat.lt_trans k.isLt (by unfold POW_THRESH; decide)
        unfold powGood powVal
        rw [hfst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt24, decide_eq_true_eq]
        exact k.isLt⟩
    left_inv := fun ⟨d, hd⟩ => by
      apply Subtype.ext
      dsimp only
      have hof : BitVec.ofNat 24 (d.extractLsb' 0 24).toNat = d.extractLsb' 0 24 :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (d.extractLsb' 0 24).isLt])
      rw [hof]
      exact equivPow.symm_apply_apply d
    right_inv := fun ⟨k, rest⟩ => by
      have happ := equivPow.apply_symm_apply (BitVec.ofNat 24 k.val, rest)
      have hfst : (equivPow.symm (BitVec.ofNat 24 k.val, rest)).extractLsb' 0 24 =
          BitVec.ofNat 24 k.val := congrArg Prod.fst happ
      have hsnd : (equivPow.symm (BitVec.ofNat 24 k.val, rest)).extractLsb' 24 232 =
          rest := congrArg Prod.snd happ
      have hlt24 : k.val < 2 ^ 24 := Nat.lt_trans k.isLt (by unfold POW_THRESH; decide)
      refine Prod.ext (Fin.ext ?_) hsnd
      dsimp only
      rw [hfst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt24]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]; simp

theorem goodProb_powGood : goodProb powGood = (111 : ℝ≥0∞) / 2 ^ 24 := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_powGood, hcard]
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (24 : ℕ) * 2 ^ (232 : ℕ) := by
    rw [← pow_add]
  unfold POW_THRESH
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h256, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]

private theorem pow_rate_le_one : ((111 : ℝ≥0) / 2 ^ 24 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem badProb_powGood_le_nnreal :
    badProb powGood ≤ ((1 - (111 : ℝ≥0) / 2 ^ 24 : ℝ≥0) : ℝ≥0∞) := by
  refine badProb_le_of_goodProb_ge pow_rate_le_one ?_
  rw [goodProb_powGood]
  rw [ENNReal.coe_div (by norm_num)]
  simp

theorem badProb_powGood_le_ofReal :
    badProb powGood ≤ ENNReal.ofReal (1 - 111 / 2 ^ 24) := by
  have h := badProb_le_ofReal_of_nnreal pow_rate_le_one badProb_powGood_le_nnreal
  simpa using h

/-! ### 2. Exact WOTS+C bounded-composition count by 11-term inclusion-exclusion -/

/-- Unbounded `n`-part weak compositions of `s` (represented in `Fin n → Fin (s + 1)`). -/
private def unbComp (n s : ℕ) : Finset (Fin n → Fin (s + 1)) :=
  Finset.univ.filter fun f => ∑ i : Fin n, (f i).val = s

private theorem card_unbComp :
    ∀ (n : ℕ) (s : ℕ), (unbComp (n + 1) s).card = (s + n).choose n
  | 0, s => by
      simp only [Nat.add_zero, Nat.choose_zero_right]
      have hunique : unbComp 1 s = {fun _ => ⟨s, Nat.lt_succ_self s⟩} := by
        ext f
        simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · intro h; funext i; fin_cases i; exact Fin.ext h
        · intro h; subst h; rfl
      rw [hunique, Finset.card_singleton]
  | n + 1, s => by
      have hpart :
          (unbComp (n + 2) s).card =
            ∑ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card := by
        have hEq : unbComp (n + 2) s =
            (Finset.range (s + 1)).biUnion (fun k =>
              (unbComp (n + 1) (s - k)).image
                (fun g => Fin.cons ⟨min k s, by omega⟩
                  (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩))) := by
          ext f
          simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_image]
          constructor
          · intro hsum
            rw [Fin.sum_univ_succ] at hsum
            have hf0 : (f 0).val < s + 1 := by omega
            refine ⟨(f 0).val, hf0, fun i => ⟨(f i.succ).val, ?_⟩, ?_, ?_⟩
            · have hle : (f i.succ).val ≤ ∑ j : Fin (n + 1), (f j.succ).val :=
                Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j.succ).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            · dsimp only; omega
            · funext j
              refine Fin.cases ?_ ?_ j
              · apply Fin.ext; simp [Nat.min_eq_left (show (f 0).val ≤ s by omega)]
              · intro i; simp
          · rintro ⟨k, hk, g, hg, rfl⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hmin : min k s = k := Nat.min_eq_left (by omega)
            omega
        rw [hEq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k hk => ?_
          refine Finset.card_image_of_injective _ fun g₁ g₂ heq => ?_
          funext i
          have := congrFun heq i.succ
          simp only [Fin.cons_succ, Fin.mk.injEq] at this
          exact Fin.ext this
        · intro k₁ hk₁ k₂ hk₂ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          simp only [Finset.mem_image] at hf₁ hf₂
          obtain ⟨g₁, _, rfl⟩ := hf₁
          obtain ⟨g₂, _, heq⟩ := hf₂
          have h0 := congrFun heq 0
          simp only [Fin.cons_zero, Fin.mk.injEq] at h0
          have hk₁' : k₁ ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk₁)
          have hk₂' : k₂ ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)
          rw [Nat.min_eq_left hk₁', Nat.min_eq_left hk₂'] at h0
          exact hne h0.symm
      rw [hpart]
      have hsum_eq :
          ∑ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card =
            ∑ j ∈ Finset.range (s + 1), (j + n).choose n := by
        have h1 : ∀ k ∈ Finset.range (s + 1), (unbComp (n + 1) (s - k)).card = (s - k + n).choose n :=
          fun k _ => card_unbComp n (s - k)
        rw [Finset.sum_congr rfl h1]
        have hrev := Finset.sum_range_reflect (fun j => (j + n).choose n) (s + 1)
        simpa [Nat.succ_sub_succ] using hrev
      rw [hsum_eq]
      clear hpart hsum_eq
      induction s with
      | zero => simp
      | succ s ih =>
          rw [Finset.sum_range_succ, ih,
            show s + 1 + (n + 1) = (s + n + 1) + 1 by omega,
            show s + (n + 1) = s + n + 1 by omega,
            show s + 1 + n = s + n + 1 by omega,
            add_comm, ← Nat.choose_succ_succ]

/-- Cardinality of compositions of `s` into `n + 1` parts with all parts in `S` at least `w`. -/
private theorem card_unbComp_ge_on (n w s : ℕ) (S : Finset (Fin (n + 1))) :
    ((unbComp (n + 1) s).filter (fun f => ∀ i ∈ S, w ≤ (f i).val)).card =
      if w * S.card ≤ s then (s - w * S.card + n).choose n else 0 := by
  split_ifs with hle
  · rw [← card_unbComp n (s - w * S.card)]
    refine Finset.card_bij
      (fun f hf => fun i : Fin (n + 1) =>
        ⟨if i ∈ S then (f i).val - w else (f i).val, by
          simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          have hsum_S : w * S.card ≤ ∑ j ∈ S, (f j).val := by
            calc w * S.card = ∑ _ ∈ S, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ j ∈ S, (f j).val := Finset.sum_le_sum fun j hj => hf.2 j hj
          have hsum_split := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
            (fun j : Fin (n + 1) => (f j).val)).symm
          have hfilt : Finset.univ.filter (· ∈ S) = S := by ext x; simp
          rw [hfilt, hf.1] at hsum_split
          split_ifs with hi
          · have h2 : ∑ j ∈ S, ((f j).val - w) = (∑ j ∈ S, (f j).val) - w * S.card := by
              have := Finset.sum_add_distrib (s := S) (f := fun j => (f j).val - w) (g := fun _ => w)
              have hEq : ∑ j ∈ S, ((f j).val - w + w) = ∑ j ∈ S, (f j).val :=
                Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hf.2 j hj)
              rw [hEq, Finset.sum_const, smul_eq_mul, mul_comm] at this
              omega
            have h3 : (f i).val - w ≤ ∑ j ∈ S, ((f j).val - w) :=
              Finset.single_le_sum (f := fun j => (f j).val - w) (fun _ _ => Nat.zero_le _) hi
            omega
          · have h1 : (f i).val ≤ ∑ j ∈ Finset.univ.filter (fun x => x ∉ S), (f j).val :=
              Finset.single_le_sum (f := fun j => (f j).val) (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            omega⟩)
      ?_ ?_ ?_
    · intro f hf
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have h1 : ∑ i : Fin (n + 1), (if i ∈ S then (f i).val - w else (f i).val) +
          ∑ i : Fin (n + 1), (if i ∈ S then w else 0) =
          ∑ i : Fin (n + 1), (f i).val := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · exact Nat.sub_add_cancel (hf.2 i hi)
        · omega
      have h2 : ∑ i : Fin (n + 1), (if i ∈ S then w else 0) = w * S.card := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h2, hf.1] at h1
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext i
      have hi := congrArg (fun x : Fin (s - w * S.card + 1) => x.val) (congrFun heq i)
      dsimp only at hi
      by_cases hS : i ∈ S
      · simp only [hS, ite_true] at hi
        have h1 := hf₁.2 i hS
        have h2 := hf₂.2 i hS
        exact Fin.ext (by omega)
      · simp only [hS, ite_false] at hi
        exact Fin.ext hi
    · intro g hg
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => ⟨if i ∈ S then (g i).val + w else (g i).val, ?_⟩, ?_, ?_⟩
      · have hgi : (g i).val ≤ s - w * S.card := by
          have := Finset.single_le_sum (f := fun j : Fin (n + 1) => (g j).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        split_ifs with hi
        · have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hwle : w ≤ w * S.card := Nat.le_mul_of_pos_right w hcard
          omega
        · omega
      · simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun i hi => by simp [hi]⟩
        have h1 : ∑ i : Fin (n + 1), (if i ∈ S then (g i).val + w else (g i).val) =
            ∑ i : Fin (n + 1), (g i).val + ∑ i : Fin (n + 1), (if i ∈ S then w else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        have h2 : ∑ i : Fin (n + 1), (if i ∈ S then w else 0) = w * S.card := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h1, hg, h2]
        omega
      · funext i
        apply Fin.ext
        dsimp only
        split_ifs <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hge
    simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h1 : w * S.card ≤ ∑ i ∈ S, (f i).val := by
      calc w * S.card = ∑ _ ∈ S, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S, (f i).val := Finset.sum_le_sum fun i hi => hge i hi
    have h2 : ∑ i ∈ S, (f i).val ≤ ∑ i : Fin (n + 1), (f i).val :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega

/-- **Exact inclusion-exclusion formula** for bounded weak compositions
`|{f : Fin (n + 1) → Fin w | ∑ i, f i = s}|`. -/
theorem card_bounded_comp_ie (n w s : ℕ) :
    ((Finset.univ.filter (fun f : Fin (n + 1) → Fin w => ∑ i, (f i).val = s)).card : ℤ) =
      ∑ j ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
          (if w * j ≤ s then ((s - w * j + n).choose n : ℤ) else 0) := by
  have hbij :
      (Finset.univ.filter (fun f : Fin (n + 1) → Fin w => ∑ i, (f i).val = s)).card =
      ((unbComp (n + 1) s).filter (fun f => ∀ i : Fin (n + 1), (f i).val < w)).card := by
    refine Finset.card_bij
      (fun f hf => fun i => ⟨(f i).val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hle := Finset.single_le_sum (f := fun j : Fin (n + 1) => (f j).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩)
      ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and, hf, true_and]
      intro i; exact (f i).isLt
    · intro f₁ _ f₂ _ heq
      funext i
      exact Fin.ext (congrArg (fun x : Fin (s + 1) => x.val) (congrFun heq i))
    · intro g hg
      simp only [unbComp, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => ⟨(g i).val, hg.2 i⟩, ?_, ?_⟩
      · simp [hg.1]
      · funext i; exact Fin.ext rfl
  rw [hbij]
  -- Express indicator `∀ i, f i < w` as `∏ i, (-1_{f i ≥ w} + 1)`, then expand over subsets `S`.
  have hind : ∀ f ∈ unbComp (n + 1) s,
      (if ∀ i : Fin (n + 1), (f i).val < w then (1 : ℤ) else 0) =
        ∏ i : Fin (n + 1), (-(if w ≤ (f i).val then (1 : ℤ) else 0) + 1) := by
    intro f _
    by_cases h : ∀ i : Fin (n + 1), (f i).val < w
    · rw [if_pos h]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      have hge : ¬ (w ≤ (f i).val) := by have := h i; omega
      simp [hge]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      simp [hi₀]
  have h1 : (((unbComp (n + 1) s).filter (fun f => ∀ i : Fin (n + 1), (f i).val < w)).card : ℤ) =
      ∑ f ∈ unbComp (n + 1) s,
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
          (-1 : ℤ) ^ S.card * ∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hc : ((if ∀ i : Fin (n + 1), (f i).val < w then 1 else 0 : ℕ) : ℤ) =
        if ∀ i : Fin (n + 1), (f i).val < w then (1 : ℤ) else 0 := by split_ifs <;> rfl
    rw [hc, hind f hf, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, Finset.prod_neg]
    ring
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        ∑ f ∈ unbComp (n + 1) s,
          (-1 : ℤ) ^ S.card * ∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
        (-1 : ℤ) ^ S.card *
          (if w * S.card ≤ s then ((s - w * S.card + n).choose n : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hprod : ∀ f ∈ unbComp (n + 1) s,
        (∏ i ∈ S, (if w ≤ (f i).val then (1 : ℤ) else 0)) =
          if ∀ i ∈ S, w ≤ (f i).val then (1 : ℤ) else 0 := by
      intro f _
      by_cases h : ∀ i ∈ S, w ≤ (f i).val
      · rw [if_pos h]; exact Finset.prod_eq_one fun i hi => by simp [h i hi]
      · rw [if_neg h]; push Not at h; obtain ⟨i, hi, hlt⟩ := h
        exact Finset.prod_eq_zero hi (by simp [show ¬ w ≤ (f i).val by omega])
    rw [Finset.sum_congr rfl hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := card_unbComp_ge_on n w s S
    rw [hc]
    split_ifs <;> simp
  rw [h2]
  have hpart : (Finset.univ : Finset (Fin (n + 1))).powerset =
      (Finset.range (n + 2)).biUnion (fun j => (Finset.univ : Finset (Fin (n + 1))).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard j,
        (-1 : ℤ) ^ S.card * (if w * S.card ≤ s then ((s - w * S.card + n).choose n : ℤ) else 0) =
        (-1 : ℤ) ^ j * (if w * j ≤ s then ((s - w * j + n).choose n : ℤ) else 0) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private theorem sum_range_11 (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Finset.sum_range_succ]

/-- Exact Wave 2 WOTS+C digit-tuple count `|A(20, 64, 660)|`. -/
theorem card_wots_tuples_exact :
    (Finset.univ.filter (fun f : Fin 20 → Fin 64 => ∑ i, (f i).val = 660)).card =
      5975499113246168898441896884886260 := by
  have h := card_bounded_comp_ie 19 64 660
  have htrunc :
      (∑ j ∈ Finset.range 21,
        (-1 : ℤ) ^ j * ((20 : ℕ).choose j : ℤ) *
          (if 64 * j ≤ 660 then ((660 - 64 * j + 19).choose 19 : ℤ) else 0)) =
      ∑ j ∈ Finset.range 11,
        (-1 : ℤ) ^ j * (((20 : ℕ).descFactorial j / j.factorial : ℕ) : ℤ) *
          (((660 - 64 * j + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) := by
    rw [show (21 : ℕ) = 11 + 10 by rfl, Finset.sum_range_add]
    have hzero :
        ∑ x ∈ Finset.range 10,
          (-1 : ℤ) ^ (11 + x) * ((20 : ℕ).choose (11 + x) : ℤ) *
            (if 64 * (11 + x) ≤ 660 then ((660 - 64 * (11 + x) + 19).choose 19 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hgt : ¬ (64 * (11 + x) ≤ 660) := by omega
      simp [hgt]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : 64 * j ≤ 660 := by have := Finset.mem_range.mp hj; omega
    simp only [hle, ite_true, Nat.choose_eq_descFactorial_div_factorial]
  rw [htrunc, sum_range_11] at h
  have hval :
      ((-1 : ℤ) ^ 0 * (((20 : ℕ).descFactorial 0 / (0 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 0 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 1 * (((20 : ℕ).descFactorial 1 / (1 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 1 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 2 * (((20 : ℕ).descFactorial 2 / (2 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 2 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 3 * (((20 : ℕ).descFactorial 3 / (3 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 3 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 4 * (((20 : ℕ).descFactorial 4 / (4 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 4 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 5 * (((20 : ℕ).descFactorial 5 / (5 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 5 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 6 * (((20 : ℕ).descFactorial 6 / (6 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 6 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 7 * (((20 : ℕ).descFactorial 7 / (7 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 7 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 8 * (((20 : ℕ).descFactorial 8 / (8 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 8 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 9 * (((20 : ℕ).descFactorial 9 / (9 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 9 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ) +
        (-1 : ℤ) ^ 10 * (((20 : ℕ).descFactorial 10 / (10 : ℕ).factorial : ℕ) : ℤ) *
          (((660 - 64 * 10 + 19).descFactorial 19 / (19 : ℕ).factorial : ℕ) : ℤ)) =
      (5975499113246168898441896884886260 : ℤ) := by decide
  rw [hval] at h
  exact_mod_cast h

/-! ### 3. Bijection from `BitVec 256` to WOTS+C `(digits, b0Lo, b0Hi, upper128)` -/

private def wotsPack (digs : Fin 20 → BitVec 6) (b0 b1 : BitVec 4) (hi : BitVec 128) : BitVec 256 :=
  let w0 : BitVec 64 := leCat (leCatVec (fun i : Fin 10 => digs ⟨i.val, by omega⟩)) b0
  let w1 : BitVec 64 := leCat (leCatVec (fun i : Fin 10 => digs ⟨10 + i.val, by omega⟩)) b1
  leCat (leCat w0 w1) hi

private def equivWots : BitVec 256 ≃ (Fin 20 → BitVec 6) × BitVec 4 × BitVec 4 × BitVec 128 where
  toFun d := (wotsDigit d, wotsB0Lo d, wotsB0Hi d, d.extractLsb' 128 128)
  invFun p := wotsPack p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv d := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wotsPack, getLsbD_leCat]
    by_cases h128 : i < 128
    · rw [if_pos h128]
      by_cases h64 : i < 64
      · rw [if_pos h64]
        by_cases h60 : i < 60
        · rw [if_pos h60, getLsbD_leCatVec]
          have hlt : i < 10 * 6 := by omega
          rw [dif_pos hlt]
          simp only [wotsDigit, show i / 6 < 10 by omega, ite_true, BitVec.getLsbD_extractLsb',
            show i % 6 < 6 by omega, decide_true, Bool.true_and,
            show 6 * (i / 6) + i % 6 = i by omega]
        · rw [if_neg h60]
          simp only [wotsB0Lo, BitVec.getLsbD_extractLsb', show i - 60 < 4 by omega, decide_true,
            Bool.true_and, show 60 + (i - 60) = i by omega]
      · rw [if_neg h64]
        by_cases h60 : i - 64 < 60
        · rw [if_pos h60, getLsbD_leCatVec]
          have hlt : i - 64 < 10 * 6 := by omega
          rw [dif_pos hlt]
          simp only [wotsDigit, show ¬ (10 + (i - 64) / 6 < 10) by omega, ite_false,
            BitVec.getLsbD_extractLsb', show (i - 64) % 6 < 6 by omega, decide_true, Bool.true_and,
            show 10 + (i - 64) / 6 - 10 = (i - 64) / 6 by omega,
            show 64 + 6 * ((i - 64) / 6) + (i - 64) % 6 = i by omega]
        · rw [if_neg h60]
          simp only [wotsB0Hi, BitVec.getLsbD_extractLsb', show i - 64 - 60 < 4 by omega,
            decide_true, Bool.true_and, show 124 + (i - 64 - 60) = i by omega]
    · rw [if_neg h128]
      simp only [BitVec.getLsbD_extractLsb', show i - 128 < 128 by omega, decide_true,
        Bool.true_and, show 128 + (i - 128) = i by omega]
  right_inv p := by
    rcases p with ⟨digs, b0, b1, hi⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext j
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsDigit, wotsPack]
      split_ifs with hj
      · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, getLsbD_leCat,
          show 6 * j.val + k < 128 by omega, show 6 * j.val + k < 64 by omega,
          show 6 * j.val + k < 60 by omega, ite_true, getLsbD_leCatVec, dite_true]
        have hdiv : (6 * j.val + k) / 6 = j.val := by omega
        have hmod : (6 * j.val + k) % 6 = k := by omega
        simp only [hdiv, hmod]
      · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, getLsbD_leCat,
          show 64 + 6 * (j.val - 10) + k < 128 by omega,
          show ¬ (64 + 6 * (j.val - 10) + k < 64) by omega,
          show 64 + 6 * (j.val - 10) + k - 64 < 60 by omega, ite_true, ite_false,
          getLsbD_leCatVec, dite_true]
        have hdiv : 10 + (64 + 6 * (j.val - 10) + k - 64) / 6 = j.val := by omega
        have hmod : (64 + 6 * (j.val - 10) + k - 64) % 6 = k := by omega
        simp only [hdiv, hmod]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsB0Lo, wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show 60 + k < 128 by omega, show 60 + k < 64 by omega,
        show ¬ (60 + k < 60) by omega, ite_true, ite_false, show 60 + k - 60 = k by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsB0Hi, wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show 124 + k < 128 by omega,
        show ¬ (124 + k < 64) by omega, show ¬ (124 + k - 64 < 60) by omega, ite_true, ite_false,
        show 124 + k - 64 - 60 = k by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [wotsPack, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        getLsbD_leCat, show ¬ (128 + k < 128) by omega, ite_false,
        show 128 + k - 128 = k by omega]

private theorem foldl_finRange_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have h1 : ∀ (l : List (Fin n)) (init : ℕ),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [ih, Nat.add_assoc]
  rw [h1, Nat.zero_add]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  rw [← hto, List.sum_toFinset _ hnd]

theorem card_wotsDigestGood :
    (Finset.univ.filter (fun d : BitVec 256 => wotsDigestGood d = true)).card =
      5975499113246168898441896884886260 * 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  let e : {d : BitVec 256 // wotsDigestGood d = true} ≃
      {f : Fin 20 → Fin 64 // ∑ i, (f i).val = 660} × BitVec 128 := {
    toFun := fun ⟨d, hd⟩ =>
      (⟨fun i => ⟨(wotsDigit d i).toNat, (wotsDigit d i).isLt⟩, by
        unfold wotsDigestGood wotsB0Zero wotsDigitSum WOTS_TARGET_SUM at hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        dsimp only
        rw [← foldl_finRange_eq_sum]
        exact hd.2⟩,
       d.extractLsb' 128 128)
    invFun := fun ⟨⟨f, hf⟩, hi⟩ =>
      ⟨equivWots.symm (fun i => BitVec.ofNat 6 (f i).val, 0#4, 0#4, hi), by
        let digs : Fin 20 → BitVec 6 := fun i => BitVec.ofNat 6 (f i).val
        let d := equivWots.symm (digs, 0#4, 0#4, hi)
        have he : equivWots d = (digs, 0#4, 0#4, hi) := equivWots.apply_symm_apply _
        have hd_digs : wotsDigit d = digs := congrArg Prod.fst he
        have hd_b0 : wotsB0Lo d = 0#4 := congrArg (fun x => x.2.1) he
        have hd_b1 : wotsB0Hi d = 0#4 := congrArg (fun x => x.2.2.1) he
        change wotsDigestGood d = true
        unfold wotsDigestGood wotsB0Zero wotsDigitSum WOTS_TARGET_SUM
        rw [hd_b0, hd_b1, foldl_finRange_eq_sum, hd_digs]
        have hdig : ∀ i : Fin 20, (digs i).toNat = (f i).val := fun i => by
          change (BitVec.ofNat 6 (f i).val).toNat = (f i).val
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f i).isLt]
        simp_rw [hdig]
        rw [hf]
        rfl⟩
    left_inv := fun ⟨d, hd⟩ => by
      apply Subtype.ext
      unfold wotsDigestGood wotsB0Zero at hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have hdigs : (fun i : Fin 20 => BitVec.ofNat 6 (wotsDigit d i).toNat) = wotsDigit d := by
        funext i
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wotsDigit d i).isLt])
      dsimp only
      have htuple : (fun i : Fin 20 => BitVec.ofNat 6 (wotsDigit d i).toNat, 0#4, 0#4,
          d.extractLsb' 128 128) = equivWots d := by
        simp only [equivWots, Equiv.coe_fn_mk, hdigs, hd.1.1, hd.1.2]
      rw [htuple]
      exact equivWots.symm_apply_apply d
    right_inv := fun ⟨⟨f, hf⟩, hi⟩ => by
      let digs : Fin 20 → BitVec 6 := fun i => BitVec.ofNat 6 (f i).val
      let d := equivWots.symm (digs, 0#4, 0#4, hi)
      have he : equivWots d = (digs, 0#4, 0#4, hi) := equivWots.apply_symm_apply _
      have hd_digs : wotsDigit d = digs := congrArg Prod.fst he
      have hd_hi : d.extractLsb' 128 128 = hi := congrArg (fun x => x.2.2.2) he
      refine Prod.ext (Subtype.ext ?_) hd_hi
      funext i
      apply Fin.ext
      dsimp only
      change (wotsDigit d i).toNat = (f i).val
      rw [hd_digs]
      change (BitVec.ofNat 6 (f i).val).toNat = (f i).val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f i).isLt]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, card_wots_tuples_exact]; simp

private theorem wots_rate_le_one : ((7 : ℝ≥0) / 400000 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem goodProb_wotsDigestGood_ge :
    (((7 : ℝ≥0) / 400000 : ℝ≥0) : ℝ≥0∞) ≤ goodProb wotsDigestGood := by
  unfold goodProb
  rw [probEvent_uniformSample]
  have hcard : Fintype.card (BitVec 256) = 2 ^ 256 := by simp
  rw [card_wotsDigestGood, hcard]
  have hnum : 7 * 2 ^ 128 ≤ 5975499113246168898441896884886260 * 400000 := by norm_num
  have hnum' : ((7 : ℝ≥0∞) * 2 ^ (128 : ℕ)) ≤
      (5975499113246168898441896884886260 : ℝ≥0∞) * 400000 := by
    exact_mod_cast hnum
  have h256 : (2 : ℝ≥0∞) ^ (256 : ℕ) = 2 ^ (128 : ℕ) * 2 ^ (128 : ℕ) := by rw [← pow_add]
  rw [ENNReal.coe_div (by norm_num)]
  simp only [ENNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h256, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
    mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simpa [mul_comm] using hnum'

theorem badProb_wotsDigestGood_le_nnreal :
    badProb wotsDigestGood ≤ ((1 - (7 : ℝ≥0) / 400000 : ℝ≥0) : ℝ≥0∞) :=
  badProb_le_of_goodProb_ge wots_rate_le_one goodProb_wotsDigestGood_ge

theorem badProb_wotsDigestGood_le_ofReal :
    badProb wotsDigestGood ≤ ENNReal.ofReal (1 - 7 / 400000) := by
  have h := badProb_le_ofReal_of_nnreal wots_rate_le_one badProb_wotsDigestGood_le_nnreal
  simpa using h

end ShrincsGolfCandidate.W2.Prob
