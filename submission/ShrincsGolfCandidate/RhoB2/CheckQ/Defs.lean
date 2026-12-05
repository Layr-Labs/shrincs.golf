import ShrincsGolfCandidate.RhoB2.PairBound
import ShrincsGolfCandidate.RhoB2.PairLayerSpec
import ShrincsGolfCandidate.RhoB2.CheckQ.Core

/-!
# RHO-B2 · Finite `q ≤ 37` check definitions and soundness bridges (`9L5` Butterfly DP)

Imports the pure computational definitions from `CheckQ.Core` and provides sound bridge lemmas
into the `ℚ` invariants used by `PairLayerSpec` and `PairBound`.
-/

namespace ShrincsGolfCandidate.RhoB2.CheckQ

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.RhoB2
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Fable.T1.PairDP

/-! ### List / dot / `mget` / `stepW30` helpers -/

private theorem getD_map_range {α : Type} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem sum_range_shift (N : ℕ) (g : ℕ → ℚ) :
    (∑ i ∈ range N, g (i + 1)) = ∑ v ∈ Ico 1 (N + 1), g v := by
  rw [← Nat.Ico_zero_eq_range]
  have h := Finset.sum_Ico_add' g 0 N 1
  simp only [Nat.zero_add] at h
  exact h

private theorem B96_pos : 0 < B96 := by unfold B96; norm_num
private theorem B96sq_pos : 0 < B96sq := by unfold B96sq; norm_num

private theorem dot11_eq (row : List ℕ) (hrow : row.length ≤ 11) (W : List ℕ) (hW : W.length = 12)
    (g : ℕ → ℚ) (hg : ∀ v, v ≤ 11 → (W.getD v 0 : ℚ) = g v) :
    ((dot row (W.drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, ((row.getD (v - 1) 0 : ℕ) : ℚ) * g v := by
  have hd : (W.drop 1).length = 11 := by rw [List.length_drop, hW]
  rw [dot_eq_range row (W.drop 1) 11 (by omega) hrow]
  push_cast
  have hshift : (∑ i ∈ range 11, ((row.getD i 0 : ℕ) : ℚ) * ((W.drop 1).getD i 0 : ℚ)) =
      ∑ v ∈ Ico 1 12, ((row.getD (v - 1) 0 : ℕ) : ℚ) * ((W.getD v 0 : ℕ) : ℚ) := by
    rw [show (12 : ℕ) = 11 + 1 by omega, ← sum_range_shift 11]
    apply Finset.sum_congr rfl; intro i _
    rw [getD_drop, Nat.add_comm 1 i]
    simp
  rw [hshift]
  apply Finset.sum_congr rfl; intro v hv
  have hv' := Finset.mem_Ico.mp hv
  rw [hg v (by omega)]

private theorem dot2_11_Ico (K : List (List ℕ)) (N1 N2 : ℕ)
    (hmat : MatSize K N1 N2) (h1 : N1 ≤ 8) (h2 : N2 ≤ 8)
    (W : List (List ℕ)) (hW : Sq 9 W) (M : ℕ → ℕ → ℚ)
    (hM : ∀ p r, p ≤ 8 → r ≤ 8 → ((W.getD p []).getD r 0 : ℚ) = M p r) :
    ((dot2_11 K W : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
        (((K.getD (p - 1) []).getD (r - 1) 0 : ℕ) : ℚ) * M p r := by
  rw [dot2_11_eq K W N1 N2 hmat.1 hmat.2 hW h1 h2]
  push_cast
  have hpad : (∑ p ∈ range N1, ∑ r ∈ range N2,
      ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ)) =
      ∑ p ∈ range 8, ∑ r ∈ range 8,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ) := by
    trans ∑ p ∈ range N1, ∑ r ∈ range 8,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ)
    · apply Finset.sum_congr rfl; intro p hp
      have hp' := Finset.mem_range.mp hp
      apply Finset.sum_subset (Finset.range_subset_range.mpr h2)
      intro r hr hnr
      have hr' := Finset.mem_range.mp hr
      have hge : N2 ≤ r := by by_contra hlt; exact hnr (Finset.mem_range.mpr (by omega))
      have hrlen := hmat.2 p hp'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    · apply Finset.sum_subset (Finset.range_subset_range.mpr h1)
      intro p hp hnp
      have hp' := Finset.mem_range.mp hp
      have hge : N1 ≤ p := by by_contra hlt; exact hnp (Finset.mem_range.mpr (by omega))
      apply Finset.sum_eq_zero; intro r _
      rw [List.getD_eq_getElem?_getD (l := K), List.getElem?_eq_none (by rw [hmat.1]; exact hge)]
      simp
  rw [hpad, show (9 : ℕ) = 8 + 1 by omega, ← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  rw [← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro r hr
  have hr' := Finset.mem_range.mp hr
  have heq : ((W.getD (p + 1) []).getD (r + 1) 0 : ℚ) = M (p + 1) (r + 1) :=
    hM (p + 1) (r + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [heq]

private theorem dot2_10_Ico (K : List (List ℕ)) (N : ℕ)
    (hmat : MatSize K N N) (hN : N ≤ 8)
    (W : List (List ℕ)) (hW : Sq 9 W) (M : ℕ → ℕ → ℚ)
    (hM : ∀ p r, p ≤ 8 → r ≤ 8 → ((W.getD p []).getD r 0 : ℚ) = M p r) :
    ((dot2_10 K W : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
        (((K.getD (p - 1) []).getD r 0 : ℕ) : ℚ) * M p r := by
  rw [dot2_10_eq K W N N hmat.1 hmat.2 hW hN (by omega)]
  push_cast
  have hpad : (∑ p ∈ range N, ∑ r ∈ range N,
      ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ)) =
      ∑ p ∈ range 8, ∑ r ∈ range 9,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ) := by
    trans ∑ p ∈ range N, ∑ r ∈ range 9,
        ((K.getD p []).getD r 0 : ℚ) * ((W.getD (p + 1) []).getD r 0 : ℚ)
    · apply Finset.sum_congr rfl; intro p hp
      have hp' := Finset.mem_range.mp hp
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro r hr hnr
      have hr' := Finset.mem_range.mp hr
      have hge : N ≤ r := by by_contra hlt; exact hnr (Finset.mem_range.mpr (by omega))
      have hrlen := hmat.2 p hp'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    · apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
      intro p hp hnp
      have hp' := Finset.mem_range.mp hp
      have hge : N ≤ p := by by_contra hlt; exact hnp (Finset.mem_range.mpr (by omega))
      apply Finset.sum_eq_zero; intro r _
      rw [List.getD_eq_getElem?_getD (l := K), List.getElem?_eq_none (by rw [hmat.1]; exact hge)]
      simp
  rw [hpad, show (9 : ℕ) = 8 + 1 by omega, ← sum_range_shift 8]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  apply Finset.sum_congr rfl; intro r hr
  have hr' := Finset.mem_range.mp hr
  have heq : ((W.getD (p + 1) []).getD r 0 : ℚ) = M (p + 1) r :=
    hM (p + 1) r (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [heq]

private theorem dotS1Td_Ico (s1 : List ℕ) (N : ℕ) (hs1 : s1.length = N) (hN : N ≤ 7)
    (Wts Wtd : List (List ℕ)) (hWts : Sq 9 Wts) (hWtd : Sq 9 Wtd) (Mts Mtd : ℕ → ℕ → ℚ)
    (hMts : ∀ p r, p ≤ 8 → r ≤ 8 → ((Wts.getD p []).getD r 0 : ℚ) = Mts p r)
    (hMtd : ∀ p r, p ≤ 8 → r ≤ 8 → ((Wtd.getD p []).getD r 0 : ℚ) = Mtd p r) :
    ((dotS1Td s1 Wts Wtd : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 8, ((s1.getD (p - 1) 0 : ℕ) : ℚ) * (Mts p 0 + 3 * Mtd p 0) := by
  rw [dotS1Td_eq s1 Wts Wtd N hs1 hWts.1 hWtd.1 (by omega)]
  push_cast
  have hpad : (∑ j ∈ range N, ((s1.getD j 0 : ℕ) : ℚ) *
      (((Wts.getD (j + 1) []).getD 0 0 : ℚ) + 3 * ((Wtd.getD (j + 1) []).getD 0 0 : ℚ))) =
      ∑ j ∈ range 7, ((s1.getD j 0 : ℕ) : ℚ) *
        (((Wts.getD (j + 1) []).getD 0 0 : ℚ) + 3 * ((Wtd.getD (j + 1) []).getD 0 0 : ℚ)) := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
    intro j hj hnj
    have hj' := Finset.mem_range.mp hj
    have hge : N ≤ j := by by_contra hlt; exact hnj (Finset.mem_range.mpr (by omega))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp
  rw [hpad, show (8 : ℕ) = 7 + 1 by omega, ← sum_range_shift 7]
  apply Finset.sum_congr rfl; intro p hp
  have hp' := Finset.mem_range.mp hp
  have e1 := hMts (p + 1) 0 (by omega) (by omega)
  have e2 := hMtd (p + 1) 0 (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [e1, e2]

private theorem sat_numerators (q : ℕ) {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}
    (hSt : StValidShape Vs Vts Vtd VtdSat) :
    let gs := vfun11 Vs
    let gts := mfun8 Vts
    let gtdSat := mfun8 VtdSat
    let w1sat := wins (step1 31) q 7 Vs
    let w2tss := wins (step2 30) q 7 Vts
    let w2tdss := wins (step2 30) q 7 VtdSat
    (((w1sat.headD []).headD 0 : ℕ) : ℚ) = (op1 31)^[q] gs 0 ∧
    ((((w2tss.headD []).headD []).headD 0 : ℕ) : ℚ) = (op2 30)^[q] gts 0 0 ∧
    ((((w2tdss.headD []).headD []).headD 0 : ℕ) : ℚ) = (op2 30)^[q] gtdSat 0 0 := by
  have hw1 : (wins (step1 31) q 7 Vs).headD [] = iter (step1 31) q Vs := by
    rw [List.headD_eq_getD, getD_wins (step1 31) [] q 7 Vs 0 (by omega)]; rfl
  have hw2 : (wins (step2 30) q 7 Vts).headD [] = iter (step2 30) q Vts := by
    rw [List.headD_eq_getD, getD_wins (step2 30) [] q 7 Vts 0 (by omega)]; rfl
  have hw3 : (wins (step2 30) q 7 VtdSat).headD [] = iter (step2 30) q VtdSat := by
    rw [List.headD_eq_getD, getD_wins (step2 30) [] q 7 VtdSat 0 (by omega)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hw1, List.headD_eq_getD, ← vfun11_eq _ (by omega : 0 ≤ 11),
      vfun11_iter_step1 31 Vs hSt.vs_len q 0]
    norm_num
  · rw [hw2, List.headD_eq_getD, List.headD_eq_getD, ← mfun8_eq _ (by omega) (by omega),
      mfun8_iter_step2 30 hSt.vts_sq q 0 0]
    norm_num
  · rw [hw3, List.headD_eq_getD, List.headD_eq_getD, ← mfun8_eq _ (by omega) (by omega),
      mfun8_iter_step2 30 hSt.vtdSat_sq q 0 0]
    norm_num

/-! ### `mget` / `stepW30` bridges -/

theorem mget_cast (M : List (List ℕ)) (a b : ℕ) : (mget M a b : ℚ) = mfun8 M a b := rfl

theorem Sq_stepW30 (M : List (List ℕ)) : Sq 9 (stepW30 M) := by
  refine ⟨by simp [stepW30], fun i hi => ?_⟩
  unfold stepW30 at hi
  simp only [List.mem_map] at hi
  rcases hi with ⟨a, _, rfl⟩
  simp

theorem mfun8_stepW30 (M : List (List ℕ)) (c1 c2 : ℕ) :
    mfun8 (stepW30 M) c1 c2 = worst30Op (mfun8 M) c1 c2 := by
  have h1 : min c1 8 < 9 := by omega
  have h2 : min c2 8 < 9 := by omega
  unfold mfun8 stepW30
  rw [getD_map_range 9 (min c1 8) _ [] h1]
  dsimp only
  rw [getD_map_range 9 (min c2 8) _ 0 h2]
  simp only [Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold worst30Op
  have ha0 : min (min c1 8) 8 = min c1 8 := by omega
  have hb0 : min (min c2 8) 8 = min c2 8 := by omega
  have ha1 : min (min c1 8 + 1) 8 = min (c1 + 1) 8 := by omega
  have hb1 : min (min c2 8 + 1) 8 = min (c2 + 1) 8 := by omega
  change max (max ((mget M (min c1 8 + 1) (min c2 8) : ℚ) + 31 * (mget M (min c1 8) (min c2 8) : ℚ))
      ((mget M (min c1 8) (min c2 8 + 1) : ℚ) + 31 * (mget M (min c1 8) (min c2 8) : ℚ)))
      (32 * (mget M (min c1 8) (min c2 8) : ℚ)) =
    max (max (mfun8 M (c1 + 1) c2 + 31 * mfun8 M c1 c2) (mfun8 M c1 (c2 + 1) + 31 * mfun8 M c1 c2))
      (32 * mfun8 M c1 c2)
  simp only [mget_cast, mfun8, ha0, hb0, ha1, hb1]

theorem mfun8_iter_stepW30 (M : List (List ℕ)) :
    ∀ m c1 c2, mfun8 (iter stepW30 m M) c1 c2 = worst30Op^[m] (mfun8 M) c1 c2
  | 0, c1, c2 => rfl
  | m + 1, c1, c2 => by
      rw [iter_eq_iterate, Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← iter_eq_iterate]
      have ih : mfun8 (iter stepW30 m M) = worst30Op^[m] (mfun8 M) :=
        funext fun x => funext fun y => mfun8_iter_stepW30 M m x y
      rw [mfun8_stepW30, ih]

/-! ### Boolean → `ℚ` soundness bridges -/

theorem checkChainFrom_all (q : ℕ) : ∀ (k : ℕ) (st : DPState),
    checkChainFrom q k st = true →
    ∀ m < k, chkStepScale q ((stepDP q)^[m] st) = true ∧ chkState q ((stepDP q)^[m] st) = true
  | 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, st, h, m, hm => by
      unfold checkChainFrom at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨hs, hst⟩, hrec⟩
      cases m with
      | zero => exact ⟨hs, hst⟩
      | succ m =>
          rw [Function.iterate_succ_apply]
          exact checkChainFrom_all q k (stepDP q st) hrec m (by omega)

theorem checkQ_step_ok {q : ℕ} (hq : checkQ q = true) {m : ℕ} (hm : m < 9) :
    chkStepScale q ((stepDP q)^[m] initSt) = true ∧ chkState q ((stepDP q)^[m] initSt) = true :=
  checkChainFrom_all q 9 initSt hq m hm

theorem mono1Upto_of_chkM1 {B : ℕ} {Vs : List ℕ} (h : chkM1 B Vs = true) :
    Mono1Upto B (vfun11 Vs) := by
  intro c hc
  by_cases hc11 : c < 11
  · have hmem : c ∈ List.range (min B 11) := List.mem_range.2 (by omega)
    have hnat := of_decide_eq_true (List.all_eq_true.1 h c hmem)
    rw [vfun11_eq _ (by omega : c ≤ 11), vfun11_eq _ (by omega : c + 1 ≤ 11)]
    exact_mod_cast hnat
  · unfold vfun11
    rw [show min c 11 = 11 by omega, show min (c + 1) 11 = 11 by omega]

theorem mono2Upto_of_chkM2 {B : ℕ} {M : List (List ℕ)} (hSym : Symm2 (mfun8 M))
    (h : chkM2 B M = true) : Mono2Upto B (mfun8 M) := by
  have h1 : ∀ a b, a + b < B → mfun8 M a b ≤ mfun8 M (a + 1) b := by
    intro a b hab
    by_cases ha : a < 8
    · set b' := min b 8
      have hmemA : a ∈ List.range (min B 8) := List.mem_range.2 (by omega)
      have hmemB : b' ∈ List.range (min (B - a) 9) := List.mem_range.2 (by omega)
      have hnat := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h a hmemA) b' hmemB)
      have hq : (mget M a b' : ℚ) ≤ (mget M (a + 1) b' : ℚ) := by exact_mod_cast hnat
      simpa only [mget_cast, mfun8, min_eq_left (by omega : b' ≤ 8), b', min_idem] using hq
    · unfold mfun8
      rw [show min a 8 = 8 by omega, show min (a + 1) 8 = 8 by omega]
  refine ⟨h1, fun a b hab => ?_⟩
  rw [hSym a b, hSym a (b + 1)]
  exact h1 b a (by omega)

theorem skew2Upto_of_chkSkew2 {B : ℕ} {M : List (List ℕ)} (h : chkSkew2 B M = true) :
    Skew2Upto B (mfun8 M) := by
  intro a b hab
  set a' := min a 8
  set b' := min b 8
  have hmemA : a' ∈ List.range (min B 9) := List.mem_range.2 (by omega)
  have hmemB : b' ∈ List.range (min (B - a') 9) := List.mem_range.2 (by omega)
  have hnat := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h a' hmemA) b' hmemB)
  have hq : 2 * (mget M a' b' : ℚ) ≤ (mget M (a' + 1) b' : ℚ) + (mget M a' (b' + 1) : ℚ) := by
    exact_mod_cast hnat
  have ha0 : min a' 8 = min a 8 := by omega
  have hb0 : min b' 8 = min b 8 := by omega
  have ha1 : min (a' + 1) 8 = min (a + 1) 8 := by omega
  have hb1 : min (b' + 1) 8 = min (b + 1) 8 := by omega
  simpa only [mget_cast, mfun8, ha0, hb0, ha1, hb1] using hq

theorem worst30_of_chkWorst30Pair {q : ℕ} {Vts Vtd : List (List ℕ)} (hSq : Sq 9 Vtd)
    (hSqS : Sq 9 Vts) (h : chkWorst30Pair q Vts Vtd = true)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h71 : n1 ≤ 7) (h2 : 1 ≤ n2) (h72 : n2 ≤ 7) (hnq : n1 + n2 ≤ q) :
    ∀ p r, 1 ≤ p → p ≤ min n1 n2 → 1 ≤ r → r ≤ max n1 n2 →
      (worst30Op^[q - (n1 + n2)] (mfun8 Vts)) p r +
        3 * (worst30Op^[q - (n1 + n2)] (mfun8 Vtd)) p r ≤
      ((op2 30)^[q - (n1 + n2)] (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y)) p r := by
  intro p r hp1 hp2 hr1 hr2
  set rem := n1 + n2
  set m := q - rem
  have hrem2 : 2 ≤ rem := by omega
  have hrem14 : rem ≤ min q 14 := by omega
  have hmemRem : rem ∈ List.range' 2 (min q 14 - 1) :=
    List.mem_range'.2 ⟨rem - 2, by omega, by omega⟩
  have hp7 : p ≤ 7 := by omega
  have hr7 : r ≤ 7 := by omega
  have hpr : p + r ≤ rem := by omega
  have hmemP : p ∈ List.range' 1 7 := List.mem_range'.2 ⟨p - 1, by omega, by omega⟩
  have hmemR : r ∈ List.range' 1 7 := List.mem_range'.2 ⟨r - 1, by omega, by omega⟩
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h rem hmemRem) p hmemP) r hmemR
  rw [if_pos hpr] at h0
  have hnat := of_decide_eq_true h0
  have hq : (mget (iter stepW30 m Vts) p r : ℚ) + 3 * (mget (iter stepW30 m Vtd) p r : ℚ) ≤
      (mget (iter (step2 30) m (addMat3 Vts Vtd)) p r : ℚ) := by
    exact_mod_cast hnat
  have hadd : mfun8 (addMat3 Vts Vtd) = fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y :=
    funext fun x => funext fun y => mfun8_addMat3 hSqS hSq x y
  rw [mget_cast, mget_cast, mget_cast, mfun8_iter_stepW30, mfun8_iter_stepW30,
    mfun8_iter_step2 30 (Sq_addMat3 hSqS hSq), hadd] at hq
  exact hq

theorem oneATdW30_of_chk {q : ℕ} {Vts VtdSat : List (List ℕ)} (hSqTs : Sq 9 Vts)
    (hSqTd : Sq 9 VtdSat) (h : chkOneATdW30 q Vts VtdSat = true)
    {n1 : ℕ} (hn1 : 1 ≤ n1) (h71 : n1 ≤ 7) (hq8 : n1 + 8 ≤ q) :
    ∀ p, 1 ≤ p → p ≤ n1 →
      (worst30Op^[q - n1] (mfun8 Vts)) p 0 + 3 * (worst30Op^[q - n1] (mfun8 VtdSat)) p 0 ≤
        ((op2 30)^[q - n1] (mfun8 Vts)) p 0 + 3 * ((op2 30)^[q - n1] (mfun8 VtdSat)) p 0 := by
  intro p hp1 hpn
  have hmemN : n1 ∈ List.range' 1 7 := List.mem_range'.2 ⟨n1 - 1, by omega, by omega⟩
  have h0 := List.all_eq_true.1 h n1 hmemN
  rw [if_pos hq8] at h0
  have hmemP : p ∈ List.range' 1 n1 := List.mem_range'.2 ⟨p - 1, by omega, by omega⟩
  have hnat := of_decide_eq_true (List.all_eq_true.1 h0 p hmemP)
  have hq : (mget (iter stepW30 (q - n1) Vts) p 0 : ℚ) +
      3 * (mget (iter stepW30 (q - n1) VtdSat) p 0 : ℚ) ≤
      (mget (iter (step2 30) (q - n1) Vts) p 0 : ℚ) +
        3 * (mget (iter (step2 30) (q - n1) VtdSat) p 0 : ℚ) := by
    exact_mod_cast hnat
  rw [mget_cast, mget_cast, mget_cast, mget_cast, mfun8_iter_stepW30, mfun8_iter_stepW30,
    mfun8_iter_step2 30 hSqTs, mfun8_iter_step2 30 hSqTd] at hq
  norm_num at hq ⊢
  exact hq

theorem oneATs10_of_chk {VtdSat : List (List ℕ)} (hSq : Sq 9 VtdSat)
    (h : chkOneATs10 VtdSat = true) :
    32 * (op2 30)^[8] (mfun8 VtdSat) 1 0 ≤ (op2 30)^[9] (mfun8 VtdSat) 1 0 := by
  have hnat := of_decide_eq_true h
  have hq : 32 * (mget (iter (step2 30) 8 VtdSat) 1 0 : ℚ) ≤
      (mget (iter (step2 30) 9 VtdSat) 1 0 : ℚ) := by exact_mod_cast hnat
  rw [mget_cast, mget_cast, mfun8_iter_step2 30 hSq, mfun8_iter_step2 30 hSq] at hq
  norm_num at hq ⊢
  exact hq

/-! ### `chkStepScale = true` ⇒ non-saturation bounds for `stepLayer_*_ge` -/

section ScaleBridges

variable {q : ℕ} {Vs : List ℕ} {Vts Vtd VtdSat : List (List ℕ)}

private theorem div_le_scale_of_nat {num den : ℕ} {x d : ℚ} (hd : 0 < d) (hnum : x = (num : ℚ))
    (hden : d = (den : ℚ)) (hle : num ≤ SCALE_DP * den) : x / d ≤ (SCALE_DP : ℚ) := by
  rw [hnum, hden, div_le_iff₀ (hden ▸ hd)]
  exact_mod_cast hle

theorem fSame_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (hnq : n ≤ q) :
    fSame (q - n) n (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ n * scB96 * 128 ^ (q - n)) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.1.1.1.1.1
  have hmem : n ∈ List.range' 1 10 := List.mem_range'.2 ⟨n - 1, by omega, by omega⟩
  have h0 := List.all_eq_true.1 hok n hmem
  rw [if_pos hnq] at h0
  have hnat := of_decide_eq_true h0
  have hw1 : (wins (step1 127) q 14 Vs).getD n [] = iter (step1 127) (q - n) Vs :=
    getD_wins _ _ _ _ _ n (by omega)
  have hw1_len : ((wins (step1 127) q 14 Vs).getD n []).length = 12 := by
    rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - n)
  have hS2 : ((dot (tkD180_S2_4.getD n []) (((wins (step1 127) q 14 Vs).getD n []).drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[q - n] (vfun11 Vs) v := by
    refine dot11_eq _ (by rw [hSh.S2_row n hn1 hn10]; omega) _ hw1_len _ (fun v hv => ?_)
    rw [hw1, ← vfun11_eq _ hv, vfun11_iter_step1 127 Vs hSt.vs_len (q - n) v]
    norm_num
  have hmat_ts := hSh.SJts_mat n hn1 hn10
  have hmat_td := hSh.SJtd_mat n hn1 hn10
  have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD n []) := by
    rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - n)
  have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD n []) := by
    rw [getD_wins _ _ _ _ _ n (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - n)
  have hSJts : ((dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJts n p r * (op2 126)^[q - n] (mfun8 Vts) p r := by
    refine dot2_11_Ico _ _ _ hmat_ts (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_ts _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 126 hSt.vts_sq (q - n) p r]
    norm_num
  have hSJtd : ((dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kSJtd n p r * (op2 126)^[q - n] (mfun8 Vtd) p r := by
    refine dot2_11_Ico _ _ _ hmat_td (by split_ifs <;> omega) (by split_ifs <;> omega) _ hws_td _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 126 hSt.vtd_sq (q - n) p r]
    norm_num
  have hnum : fSame (q - n) n (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) =
      ((dot (tkD180_S2_4.getD n []) (((wins (step1 127) q 14 Vs).getD n []).drop 1) +
        (dot2_11 (tkD180_SJts.getD n []) ((wins (step2 126) q 14 Vts).getD n []) +
          dot2_11 (tkD180_SJtd.getD n []) ((wins (step2 126) q 14 Vtd).getD n [])) : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_add, hS2, hSJts, hSJtd, fSame]
    simp only [kS2_4, kSJts, kSJtd, ← Finset.sum_add_distrib]
  have hden := (densVs_getD q n hn10).symm
  have hpos : (0 : ℚ) < 128 * 32 ^ n * scB96 * 128 ^ (q - n) := by have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fSatSame_le_scale_of_chk (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true) (hq : 11 ≤ q) :
    fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) / (32 * 32 ^ q) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.1.1.1.1.2
  have hnat : ((wins (step1 31) q 7 Vs).headD []).headD 0 +
      7 * (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
      24 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0 ≤
      SCALE_DP * (32 * (densFor q).2.2.2.2.2) := by
    simpa [hq] using hok
  obtain ⟨hs1, hsts, hstd⟩ := sat_numerators q hSt
  have hnum : fSatSame q (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) =
      ((((wins (step1 31) q 7 Vs).headD []).headD 0 +
        7 * (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
        24 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0 : ℕ) : ℚ) := by
    rw [fSatSame]; push_cast; rw [hs1, hsts, hstd]
  have hden : (32 * 32 ^ q : ℚ) = ((32 * (densFor q).2.2.2.2.2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, denSat_eq]; norm_num
  exact div_le_scale_of_nat (by positivity) hnum hden hnat

theorem fTwoTs_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q) :
    fTwoTs (q - (n1 + n2)) n1 n2 (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) /
      (128 * 32 ^ (n1 + n2) * scB96 ^ 2 * 128 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.1.1.1.2
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 hok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [hrem, if_pos hq] at h0
  have hnat := of_decide_eq_true h0
  set rem := n1 + n2
  have hw1 : (wins (step1 127) q 14 Vs).getD rem [] = iter (step1 127) (q - rem) Vs :=
    getD_wins _ _ _ _ _ rem (by omega)
  have hw1_len : ((wins (step1 127) q 14 Vs).getD rem []).length = 12 := by
    rw [hw1]; exact length_iter_step1 127 Vs hSt.vs_len (q - rem)
  have hM : ((dot ((tkD180_M_tri.getD i []).getD j [])
      (((wins (step1 127) q 14 Vs).getD rem []).drop 1) : ℕ) : ℚ) =
      ∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[q - rem] (vfun11 Vs) t := by
    have hmlen : ((tkD180_M_tri.getD i []).getD j []).length ≤ 11 := by
      rw [hSh.M_tri_cell i hi j hj]; omega
    refine (dot11_eq _ hmlen _ hw1_len ((op1 127)^[q - rem] (vfun11 Vs)) (fun t ht => ?_)).trans ?_
    · rw [hw1, ← vfun11_eq _ ht, vfun11_iter_step1 127 Vs hSt.vs_len (q - rem) t]
      norm_num
    · apply Finset.sum_congr rfl; intro t _; simp only [kM, kM_tri, if_pos h12, i, j]
  have hws_ts : Sq 9 ((wins (step2 126) q 14 Vts).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vts_sq (q - rem)
  have hws_td : Sq 9 ((wins (step2 126) q 14 Vtd).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 126 hSt.vtd_sq (q - rem)
  have hXts : ((dot2_11 ((tkD180_Xts_tri.getD i []).getD j [])
      ((wins (step2 126) q 14 Vts).getD rem []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXts n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vts) p r := by
    refine (dot2_11_Ico _ _ _ (hSh.Xts_tri_cell i hi j hj) (Nat.min_le_right _ _)
      (Nat.min_le_right _ _) _ hws_ts ((op2 126)^[q - rem] (mfun8 Vts)) ?_).trans ?_
    · intro p r hp hr
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vts_sq (q - rem) p r]
      norm_num
    · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
      simp only [kXts, kXts_tri, if_pos h12, i, j]
  have hXtd : ((dot2_11 ((tkD180_Xtd_tri.getD i []).getD j [])
      ((wins (step2 126) q 14 Vtd).getD rem []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9, kXtd n1 n2 p r * (op2 126)^[q - rem] (mfun8 Vtd) p r := by
    refine (dot2_11_Ico _ _ _ (hSh.Xtd_tri_cell i hi j hj) (Nat.min_le_right _ _)
      (Nat.min_le_right _ _) _ hws_td ((op2 126)^[q - rem] (mfun8 Vtd)) ?_).trans ?_
    · intro p r hp hr
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 126 hSt.vtd_sq (q - rem) p r]
      norm_num
    · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
      simp only [kXtd, kXtd_tri, if_pos h12, i, j]
  have hnum : fTwoTs (q - rem) n1 n2 (vfun11 Vs) (mfun8 Vts) (mfun8 Vtd) =
      ((dot ((tkD180_M_tri.getD i []).getD j []) (((wins (step1 127) q 14 Vs).getD rem []).drop 1) +
        (dot2_11 ((tkD180_Xts_tri.getD i []).getD j []) ((wins (step2 126) q 14 Vts).getD rem []) +
          dot2_11 ((tkD180_Xtd_tri.getD i []).getD j []) ((wins (step2 126) q 14 Vtd).getD rem [])) : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_add, hM, hXts, hXtd, fTwoTs]
    simp only [← Finset.sum_add_distrib]
  have hden := (densTs_getD q i j hi hj (by rw [hrem]; exact hq)).symm
  rw [hrem] at hden
  have hpos : (0 : ℚ) < 128 * 32 ^ rem * scB96 ^ 2 * 128 ^ (q - rem) := by
    have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fTwoTd_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q) :
    fTwoTd (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 *
        (32 ^ min (q - (n1 + n2)) 12 * 124 ^ (q - (n1 + n2) - min (q - (n1 + n2)) 12))) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.1.1.2
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 hok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [hrem, if_pos hq] at h0
  have hnat := of_decide_eq_true h0
  set rem := n1 + n2
  have hW : Sq 9 (addMat3 Vts Vtd) := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
  have hws : Sq 9 ((scanRemTd q 14 (addMat3 Vts Vtd)).getD rem []) :=
    Sq_getD_scanRemTd q 14 hW (by omega)
  have hP := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j)
    (hSh.P11_tri_cell i hi j hj) (by omega) (by omega) _ hws
    ((op2 30)^[min (q - rem) 12] ((op2 122)^[(q - rem) - min (q - rem) 12]
      (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y)))
    (fun p r hp hr => by
      rw [← mfun8_eq _ hp hr, mfun8_getD_scanRemTd q 14 hW (by omega) p r]
      have hadd : mfun8 (addMat3 Vts Vtd) = fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y :=
        funext fun x => funext fun y => mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
      rw [hadd])
  have hnum : fTwoTd (q - rem) n1 n2 (mfun8 Vts) (mfun8 Vtd) =
      ((dot2_11 ((tkD180_P11_tri.getD i []).getD j []) ((scanRemTd q 14 (addMat3 Vts Vtd)).getD rem []) : ℕ) : ℚ) := by
    rw [hP, fTwoTd]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
    simp only [kP11, kP11_tri, if_pos h12, i, j]
  have hden := (densTd_getD q i j hi hj (by rw [hrem]; exact hq)).symm
  rw [hrem] at hden
  have hpos : (0 : ℚ) < 4 * 32 ^ rem * scB96 ^ 2 *
      (32 ^ min (q - rem) 12 * 124 ^ (q - rem - min (q - rem) 12)) := by
    have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fTwoTdSat_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) (hq : n1 + n2 ≤ q) :
    fTwoTdSat (q - (n1 + n2)) n1 n2 (mfun8 Vts) (mfun8 Vtd) /
      (4 * 32 ^ (n1 + n2) * scB96 ^ 2 * 32 ^ (q - (n1 + n2))) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.1.2
  set i := n1 - 1; set j := n2 - n1
  have hi : i < 7 := by omega
  have hj : j < 7 - i := by omega
  have hrem : 2 * (i + 1) + j = n1 + n2 := by omega
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 hok i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [hrem, if_pos hq] at h0
  have hnat := of_decide_eq_true h0
  set rem := n1 + n2
  have hW : Sq 9 (addMat3 Vts Vtd) := Sq_addMat3 hSt.vts_sq hSt.vtd_sq
  have hws : Sq 9 ((wins (step2 30) q 14 (addMat3 Vts Vtd)).getD rem []) := by
    rw [getD_wins _ _ _ _ _ rem (by omega)]; exact Sq_iter_step2 30 hW (q - rem)
  have hP := dot2_11_Ico ((tkD180_P11_tri.getD i []).getD j []) (i + 1) (i + 1 + j)
    (hSh.P11_tri_cell i hi j hj) (by omega) (by omega) _ hws
    ((op2 30)^[q - rem] (fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y))
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ rem (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hW (q - rem) p r]
      have hadd : mfun8 (addMat3 Vts Vtd) = fun x y => mfun8 Vts x y + 3 * mfun8 Vtd x y :=
        funext fun x => funext fun y => mfun8_addMat3 hSt.vts_sq hSt.vtd_sq x y
      rw [hadd]; norm_num)
  have hnum : fTwoTdSat (q - rem) n1 n2 (mfun8 Vts) (mfun8 Vtd) =
      ((dot2_11 ((tkD180_P11_tri.getD i []).getD j [])
        ((wins (step2 30) q 14 (addMat3 Vts Vtd)).getD rem []) : ℕ) : ℚ) := by
    rw [hP, fTwoTdSat]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _
    simp only [kP11, kP11_tri, if_pos h12, i, j]
  have hden := (dens32_getD q i j hi hj (by rw [hrem]; exact hq)).symm
  rw [hrem] at hden
  have hpos : (0 : ℚ) < 4 * 32 ^ rem * scB96 ^ 2 * 32 ^ (q - rem) := by
    have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fOneATs_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q) :
    fOneATs (q - n1) n1 (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) /
      (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.1.2
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  have h0 := List.all_eq_true.1 hok i (List.mem_range.2 hi)
  rw [hi1, if_pos hq] at h0
  have hnat := of_decide_eq_true h0
  have hw1 : (wins (step1 31) q 7 Vs).getD n1 [] = iter (step1 31) (q - n1) Vs :=
    getD_wins _ _ _ _ _ n1 (by omega)
  have hw1_len : ((wins (step1 31) q 7 Vs).getD n1 []).length = 12 := by
    rw [hw1]; exact length_iter_step1 31 Vs hSt.vs_len (q - n1)
  have hS1a : ((dot (tkD180_S1a_1.getD n1 []) (((wins (step1 31) q 7 Vs).getD n1 []).drop 1) : ℕ) : ℚ) =
      ∑ v ∈ Ico 1 12, kS1a_1 n1 v * (op1 31)^[q - n1] (vfun11 Vs) v := by
    refine dot11_eq _ (by rw [hSh.S1a_row n1 h1 h7]; omega) _ hw1_len _ (fun v hv => ?_)
    rw [hw1, ← vfun11_eq _ hv, vfun11_iter_step1 31 Vs hSt.vs_len (q - n1) v]
    norm_num
  have hws_ts : Sq 9 ((wins (step2 30) q 7 Vts).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
  have hws_td : Sq 9 ((wins (step2 30) q 7 VtdSat).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
  have hXAs : ((dot2_10 (tkD180_XAs.getD n1 []) ((wins (step2 30) q 7 Vts).getD n1 []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAs n1 p r * (op2 30)^[q - n1] (mfun8 Vts) p r := by
    refine dot2_10_Ico _ _ (hSh.XAs_mat n1 h1 h7) (by omega) _ hws_ts _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
    norm_num
  have hXAd : ((dot2_10 (tkD180_XAd.getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 []) : ℕ) : ℚ) =
      ∑ p ∈ Ico 1 9, ∑ r ∈ range 9, kXAd n1 p r * (op2 30)^[q - n1] (mfun8 VtdSat) p r := by
    refine dot2_10_Ico _ _ (hSh.XAd_mat n1 h1 h7) (by omega) _ hws_td _ ?_
    intro p r hp hr
    rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
      mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
    norm_num
  have hnum : fOneATs (q - n1) n1 (vfun11 Vs) (mfun8 Vts) (mfun8 VtdSat) =
      ((dot (tkD180_S1a_1.getD n1 []) (((wins (step1 31) q 7 Vs).getD n1 []).drop 1) +
        (dot2_10 (tkD180_XAs.getD n1 []) ((wins (step2 30) q 7 Vts).getD n1 []) +
          dot2_10 (tkD180_XAd.getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 [])) : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_add, hS1a, hXAs, hXAd, fOneATs]
    simp only [kS1a_1, kXAs, kXAd, ← Finset.sum_add_distrib]
  have hden : (128 * 32 ^ n1 * scB96 * 32 ^ (q - n1) : ℚ) =
      ((128 * (densFor q).2.2.2.2.1.getD i 1 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, densB8_getD q i hi, hi1]; norm_num; ring
  have hpos : (0 : ℚ) < 128 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fOneATd_le_scale_of_chk (hSh : TKShape) (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true)
    {n1 : ℕ} (h1 : 1 ≤ n1) (h7 : n1 ≤ 7) (hq : n1 + 8 ≤ q) :
    fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) /
      (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1)) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.1.2
  set i := n1 - 1
  have hi : i < 7 := by omega
  have hi1 : i + 1 = n1 := by omega
  have h0 := List.all_eq_true.1 hok i (List.mem_range.2 hi)
  rw [hi1, if_pos hq] at h0
  have hnat := of_decide_eq_true h0
  have hws_ts : Sq 9 ((wins (step2 30) q 7 Vts).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vts_sq (q - n1)
  have hws_td : Sq 9 ((wins (step2 30) q 7 VtdSat).getD n1 []) := by
    rw [getD_wins _ _ _ _ _ n1 (by omega)]; exact Sq_iter_step2 30 hSt.vtdSat_sq (q - n1)
  have hS := dotS1Td_Ico (tkD180_S1_1.getD n1 []) n1 (hSh.S1_row n1 h1 h7) h7
    ((wins (step2 30) q 7 Vts).getD n1 []) ((wins (step2 30) q 7 VtdSat).getD n1 [])
    hws_ts hws_td ((op2 30)^[q - n1] (mfun8 Vts)) ((op2 30)^[q - n1] (mfun8 VtdSat))
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vts_sq (q - n1) p r]
      norm_num)
    (fun p r hp hr => by
      rw [getD_wins _ _ _ _ _ n1 (by omega), ← mfun8_eq _ hp hr,
        mfun8_iter_step2 30 hSt.vtdSat_sq (q - n1) p r]
      norm_num)
  have hnum : fOneATd (q - n1) n1 (mfun8 Vts) (mfun8 VtdSat) =
      ((dotS1Td (tkD180_S1_1.getD n1 []) ((wins (step2 30) q 7 Vts).getD n1 [])
        ((wins (step2 30) q 7 VtdSat).getD n1 []) : ℕ) : ℚ) := by
    rw [hS, fOneATd]
    apply Finset.sum_congr rfl; intro p _; simp only [kS1_1]
  have hden : (4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) : ℚ) =
      ((4 * (densFor q).2.2.2.2.1.getD i 1 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, densB8_getD q i hi, hi1]; norm_num; ring
  have hpos : (0 : ℚ) < 4 * 32 ^ n1 * scB96 * 32 ^ (q - n1) := by
    have := scB96_pos; positivity
  exact div_le_scale_of_nat hpos hnum hden hnat

theorem fSatDiff_le_scale_of_chk (hSt : StValidShape Vs Vts Vtd VtdSat)
    (hSc : chkStepScale q (Vs, Vts, Vtd, VtdSat) = true) (hq : 16 ≤ q) :
    fSatDiff q (mfun8 Vts) (mfun8 VtdSat) / (4 * 32 ^ q) ≤ (SCALE_DP : ℚ) := by
  unfold chkStepScale at hSc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hSc
  have hok := hSc.2
  have hnat : (((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
      3 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0 ≤
      SCALE_DP * (4 * (densFor q).2.2.2.2.2) := by
    simpa [hq] using hok
  obtain ⟨_, hsts, hstd⟩ := sat_numerators q hSt
  have hnum : fSatDiff q (mfun8 Vts) (mfun8 VtdSat) =
      (((((wins (step2 30) q 7 Vts).headD []).headD []).headD 0 +
        3 * (((wins (step2 30) q 7 VtdSat).headD []).headD []).headD 0 : ℕ) : ℚ) := by
    rw [fSatDiff]; push_cast; rw [hsts, hstd]
  have hden : (4 * 32 ^ q : ℚ) = ((4 * (densFor q).2.2.2.2.2 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, denSat_eq]; norm_num
  exact div_le_scale_of_nat (by positivity) hnum hden hnat

end ScaleBridges

end ShrincsGolfCandidate.RhoB2.CheckQ
