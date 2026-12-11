import ShrincsGolfCandidate.S2795.WotsProof
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod

/-! # How many counter answers the signer takes or skips (`BudVSkip.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow cntRow_eq)
open scoped BigOperators

/-- The words of `k` digits below `w` with sum `s`. -/
def wF (w : Nat) : Nat → Nat → Finset (List Nat)
  | 0, s => if s = 0 then {[]} else ∅
  | k + 1, s => (Finset.range w).biUnion fun d => if d ≤ s then (wF w k (s - d)).image (d :: ·) else ∅

theorem mem_wF (w : Nat) : ∀ k s v, v ∈ wF w k s ↔ HalfOK w k s v
  | 0, s, v => by
    rw [wF, HalfOK]
    split_ifs with h
    · rw [Finset.mem_singleton]; constructor
      · rintro rfl; simp [h]
      · rintro ⟨h1, -, -⟩; exact List.length_eq_zero_iff.mp h1
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨h1, -, h3⟩
      rw [List.length_eq_zero_iff.mp h1] at h3; exact h h3.symm
  | k + 1, s, v => by
    rw [wF, Finset.mem_biUnion]
    constructor
    · rintro ⟨d, hd, hv⟩
      split_ifs at hv with h
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨h1, h2, h3⟩ := (mem_wF w k _ t).mp ht
        refine ⟨by simp [h1], fun x hx => ?_, by rw [List.sum_cons, h3]; omega⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_range.mp hd
        · exact h2 x hx
      · simp at hv
    · rintro ⟨h1, h2, h3⟩
      cases v with
      | nil => simp at h1
      | cons d t =>
        rw [List.sum_cons] at h3
        refine ⟨d, Finset.mem_range.mpr (h2 d (by simp)), ?_⟩
        rw [if_pos (by omega)]
        refine Finset.mem_image_of_mem _ ((mem_wF w k _ t).mpr ⟨by simpa using h1, fun x hx => h2 x (by simp [hx]), by omega⟩)

/-- Words with exactly `j` digits `u`, the largest one. -/
def wG (u j k s : Nat) : Nat := ((wF (u + 1) k s).filter fun v => v.count u = j).card

theorem wG_succ (u j k s : Nat) : wG u j (k + 1) s =
    (∑ d ∈ Finset.range u, if d ≤ s then wG u j k (s - d) else 0) + if u ≤ s then (if j = 0 then 0 else wG u (j - 1) k (s - u)) else 0 := by
  rw [wG, wF, Finset.filter_biUnion, Finset.card_biUnion]
  · rw [Finset.sum_range_succ]
    have key : ∀ d, (Finset.filter (fun v : List Nat => v.count u = j) (if d ≤ s then (wF (u + 1) k (s - d)).image (d :: ·) else ∅)).card =
        if d ≤ s then ((wF (u + 1) k (s - d)).filter fun v => (d :: v).count u = j).card else 0 := by
      intro d
      split_ifs
      · rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
      · rfl
    simp only [key]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd := Finset.mem_range.mp hd
      simp only [wG, List.count_cons_of_ne (show d ≠ u by omega)]
    · have e : ∀ v : List Nat, (u :: v).count u = v.count u + 1 := fun v => List.count_cons_self
      simp only [wG, e]
      split_ifs with h1 h2
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; omega
      · exact congrArg Finset.card (Finset.filter_congr fun v _ => by omega)
      · rfl
  · intro d _ d' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    have h := (Finset.mem_filter.mp hv).1
    have h' := (Finset.mem_filter.mp hv').1
    split_ifs at h with h1
    · split_ifs at h' with h2
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨t', -, e⟩ := Finset.mem_image.mp h'
        exact hne (List.cons.inj e).1.symm
      · exact Finset.notMem_empty _ h'
    · exact Finset.notMem_empty _ h

theorem wG_eq (u : Nat) : ∀ k j s, wG u j k s = if j * u ≤ s then k.choose j * cntW u (k - j) (s - j * u) else 0
  | 0, j, s => by
    rw [wG, wF]
    cases j with
    | zero => by_cases h : s = 0 <;> simp [h, cntW, Finset.filter_singleton]
    | succ j => by_cases h : s = 0 <;> simp [h, Finset.filter_singleton]
  | k + 1, 0, s => by
    rw [wG_succ]
    simp only [wG_eq u k, Nat.zero_mul, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero, ite_self, Nat.add_zero, cntW]
  | k + 1, j + 1, s => by
    rw [wG_succ]
    simp only [wG_eq u k, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, Nat.succ_mul, Nat.choose_succ_succ, Nat.add_sub_add_right]
    by_cases hs : j * u + u ≤ s
    · rw [if_pos hs, if_pos (by omega), if_pos (by omega), Nat.add_mul, Nat.add_comm, show s - u - j * u = s - (j * u + u) by omega]
      congr 1
      by_cases hk : j + 1 ≤ k
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [show j + 1 + m - j = m + 1 by omega, cntW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d ≤ s - (j * u + u)
        · rw [if_pos hd, if_pos (by omega), if_pos (by omega), show j + 1 + m - (j + 1) = m by omega,
            show s - d - (j * u + u) = s - (j * u + u) - d by omega]
        · rw [if_neg hd, Nat.mul_zero]
          split_ifs <;> first | rfl | omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [if_neg hs, Finset.sum_eq_zero, Nat.zero_add]
      · split_ifs <;> first | rfl | omega
      · intro d _; split_ifs <;> first | rfl | omega

/-- The sheet's number of words with at most 2 largest digits, from rows of `cntW`. -/
theorem skip_rows : ∀ l < 4, ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 = N_SKIP l := by
  decide +kernel

theorem row_getD {w : Nat} (hw : 0 < w) (V k s : Nat) (hs : s ≤ V) : (cntRow w V k).getD s 0 = cntW w k s := by
  rw [cntRow_eq hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]; simp

theorem skipOK_iff (l : Nat) (v : List Nat) : skipOK l v = true ↔ v.count (htW l - 1) ≤ 2 := by
  unfold skipOK startsOf; exact decide_eq_true_iff

theorem words_skip {l : Nat} (hl : l < 4) : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = N_SKIP l := by
  have hw : 2 ≤ htW l ∧ 2 * (htW l - 1) ≤ htV l := by interval_cases l <;> decide
  have e : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = ∑ j ∈ Finset.range 3, wG (htW l - 1) j (htL l) (htV l) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => v.count (htW l - 1)) (t := Finset.range 3)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [wG, Nat.sub_add_cancel (by omega), Finset.filter_filter]
      exact congrArg Finset.card (Finset.filter_congr fun v _ => by rw [skipOK_iff]; omega)
    · intro v hv
      have := (skipOK_iff l v).mp (Finset.mem_filter.mp hv).2
      simp only [Finset.coe_range, Set.mem_Iio]; omega
  rw [e, ← skip_rows l hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have : j * (htW l - 1) ≤ 2 * (htW l - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [wG_eq, if_pos (by omega), row_getD (by omega) _ _ _ (by omega)]

/-- Word numbers that the signer takes. -/
theorem ranks_skip {l : Nat} (hl : l < 4) : ((Finset.range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true).card = N_SKIP l := by
  rw [← words_skip hl]
  have hb := unrankWots_bij hl
  refine Finset.card_bij (fun r _ => unrankWots l r) (fun r hr => ?_) (fun r hr r' hr' h => ?_) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (hb.1 (Finset.mem_range.mp h1)), h2⟩
  · exact hb.2.1 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_range.mp (Finset.mem_filter.mp hr').1) h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr, rfl⟩ := hb.2.2 ((mem_wF _ _ _ _).mp h1)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h2⟩, rfl⟩

/-! ### Counter answers -/

theorem hWotsX_eq (u : BitVec 256) : hWotsX u = u.toNat % 2 ^ 144 := by rw [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- An event that reads only the low 144 bits. -/
theorem card_low (P : Nat → Prop) [DecidablePred P] (N : Nat) (hN : N ≤ 2 ^ 144) (hP : ∀ x, P x → x < N) :
    (Finset.univ.filter fun u : BitVec 256 => P (hWotsX u)).card = ((Finset.range N).filter P).card * 2 ^ 112 := by
  rw [← Finset.card_range (2 ^ 112), ← Finset.card_product]
  refine Finset.card_bij' (fun u _ => (u.toNat % 2 ^ 144, u.toNat / 2 ^ 144)) (fun y _ => BitVec.ofNat 256 (y.1 + 2 ^ 144 * y.2)) ?_ ?_ ?_ ?_
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    rw [hWotsX_eq] at h
    have hlt := u.isLt
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨hP _ h, h⟩, ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hlt
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h
    have hx : x < 2 ^ 144 := by omega
    have hlt : x + 2 ^ 144 * y < 2 ^ 256 := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hWotsX_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    exact h.1.2
  · intro u _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_add_div, Nat.mod_eq_of_lt u.isLt]
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h
    have hx : x < 2 ^ 144 := by omega
    have hlt : x + 2 ^ 144 * y < 2 ^ 256 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Prod.mk.injEq]
    omega

/-- Values below `K * T * N` with carry `t` whose word number satisfies `p`. -/
theorem card_carry {K T N t : Nat} (ht : t < T) (p : Nat → Prop) [DecidablePred p] :
    ((Finset.range (K * T * N)).filter fun x => x / N % T = t ∧ p (x % N)).card = K * ((Finset.range N).filter p).card := by
  conv_rhs => rw [← Finset.card_range K, ← Finset.card_product]
  refine Finset.card_bij' (fun x _ => (x / N / T, x % N)) (fun y _ => (y.1 * T + t) * N + y.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hN, hx.2.2⟩
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul hN]; exact hx.1
  · rintro ⟨k, r⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h
    obtain ⟨hk, hr, hp⟩ := h
    have e : ((k * T + t) * N + r) / N = k * T + t := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.div_lt_iff_lt_mul (by omega), e]
      calc k * T + t < k * T + T := by omega
        _ = (k + 1) * T := by ring
        _ ≤ K * T := Nat.mul_le_mul_right _ hk
    · rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; exact hp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    dsimp only
    conv_lhs => rw [← hx.2.1, Nat.mul_comm (x / N / T), Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]
  · rintro ⟨k, r⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h
    obtain ⟨hk, hr, hp⟩ := h
    have e : ((k * T + t) * N + r) / N = k * T + t := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    simp only [e, Prod.mk.injEq]
    refine ⟨?_, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]

theorem card_low_carry {K T N t : Nat} (hN : K * T * N ≤ 2 ^ 144) (ht : t < T) (p : Nat → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : BitVec 256 => hWotsX u < K * T * N ∧ hWotsX u / N % T = t ∧ p (hWotsX u % N)).card =
      K * ((Finset.range N).filter p).card * 2 ^ 112 := by
  rw [card_low (fun x => x < K * T * N ∧ x / N % T = t ∧ p (x % N)) _ hN fun x hx => hx.1, ← card_carry ht p]
  congr 2
  ext x; simp only [Finset.mem_filter, Finset.mem_range]; tauto

theorem carry_room : ∀ l < 4, K_HIT_144 * htCarryT l * N_HTX l ≤ 2 ^ 144 := by decide +kernel

theorem target_iff (l t : Nat) (u : BitVec 256) (v : List Nat) : decodeHWotsTarget l t u = some v ↔
    hWotsX u < K_HIT_144 * htCarryT l * N_HTX l ∧ hWotsX u / N_HTX l % htCarryT l = t ∧ unrankWots l (hWotsX u % N_HTX l) = v := by
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  split_ifs with h
  · dsimp only; split_ifs with h' <;> simp [h, h']
  · simp [h]

theorem target_ok {l t : Nat} (hl : l < 4) {u : BitVec 256} {v : List Nat} (h : decodeHWotsTarget l t u = some v) : WotsOK l v := by
  obtain ⟨h1, -, rfl⟩ := (target_iff l t u v).mp h
  exact unrankWots_ok hl (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1))

/-- Answers that decode, for the signer's carry, to a word with property `p`. -/
theorem card_target {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) (p : List Nat → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v).card =
      K_HIT_144 * ((Finset.range (N_HTX l)).filter fun r => p (unrankWots l r)).card * 2 ^ 112 := by
  rw [← card_low_carry (carry_room l hl) ht fun r => p (unrankWots l r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  simp only [target_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, h2, rfl⟩, h3⟩

end ShrincsGolfCandidate.S2795.Budgets.SignV
