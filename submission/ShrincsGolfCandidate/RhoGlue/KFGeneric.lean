import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
import ShrincsGolfCandidate.RhoB2.PairTables

/-!
# RHO-GLUE-KF · generic reindexing: RHO-B1 list fold = RHO-B2 Finset fold (`9L5` Butterfly)

RHO-B1 (`KFold.lean`) builds the `9L5` transition kernels as lists (`bS1_1`, `bS2_4`, `bSJts`,
`bSJtd`, `bMtri`, `bXtsTri`, `bXtdTri`, `bXAs`, `bXAd`) using `scat1/scat2` over `jPairsN`, `xPairsN`,
and `xtermsGen`.  RHO-B2 (`PairTables.lean`) expresses the same fold as filtered `Finset` sums
(`foldSJ`, `foldM`, `foldX`, `foldXA`, weights `cfg1`, `cfg2`, `wTs`, `wTd`).

For an arbitrary table `T : KFold.Tab ℕ`, `kernelFold_of_build` shows that if the `natOps` list fold
of `T` equals `tkD180_S1_1 … tkD180_XAd` entry-wise (in fact list-for-list), then
`RhoB2.KernelFold T.f T.f2 T.j T.f3` holds.  All proofs are generic in `T` (variables only, no literal
evaluation).
-/

namespace ShrincsGolfCandidate.RhoGlue

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.RhoB2
  (cfg1 cfg2 wTs wTd foldSJ foldM foldX foldXA kS1_1 kS2_4 kSJts kSJtd kM_tri
    kXts_tri kXtd_tri kXAs kXAd KernelFold)

/-! ### 1. `natOps` normal forms -/

theorem natOps_zero : KFold.natOps.zero = 0 := rfl
theorem natOps_add (a b : ℕ) : KFold.natOps.add a b = a + b := rfl
theorem natOps_mul (a b : ℕ) : KFold.natOps.mul a b = a * b := rfl
theorem natOps_cst (c : ℕ) : KFold.natOps.cst c = c := rfl

theorem osum_nat' (l : List ℕ) : KFold.osum KFold.natOps l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show a + KFold.osum KFold.natOps l = (a :: l).sum
    rw [ih, List.sum_cons]

theorem selv_nat (p r : ℕ) (e : ℕ × ℕ × ℕ) :
    KFold.selv KFold.natOps p r e = if e.1 = p ∧ e.2.1 = r then e.2.2 else 0 := rfl

theorem cF_nat (g : ℕ → ℕ → ℕ) (n v : ℕ) :
    KFold.cF KFold.natOps g n v = if 1 ≤ v ∧ v ≤ n then cfg1 n v * g n v else 0 := rfl

theorem mult3_eq (n a b : ℕ) (h : a + b ≤ n) : KFold.mult3 n a b = n.choose a * (n - a).choose b := by
  unfold KFold.mult3
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n - a by omega)
  apply Nat.div_eq_of_eq_mul_left
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  rw [← h1, ← h2]
  ring

theorem wTd_mul_eq (d : ℕ) (hd : d < 5) : KFold.wTd d * 2 ^ (4 - d) = wTd d := by
  interval_cases d <;> rfl

/-! ### 2. Lists, `getD`, and scatter-add -/

theorem getD_replicate_self {α : Type} (k i : ℕ) (x : α) : (List.replicate k x).getD i x = x := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.replicate_succ] using ih i

theorem getD_replicate_lt {α : Type} (k i : ℕ) (x d : α) (hi : i < k) :
    (List.replicate k x).getD i d = x := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.replicate_succ] using ih i (by omega)

theorem getD_of_length_le {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      show l.getD i d = d
      exact ih i (by simp at h; omega)

theorem getD_range' {α : Type} (f : ℕ → α) (d : α) (a k i : ℕ) (hi : i < k) :
    ((List.range' a k).map f).getD i d = f (a + i) := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ, List.map_cons]
    cases i with
    | zero => simp
    | succ i =>
      show ((List.range' (a + 1) k).map f).getD i d = f (a + (i + 1))
      rw [ih (a + 1) i (by omega)]
      congr 1
      omega

theorem getD_range {α : Type} (f : ℕ → α) (d : α) (k i : ℕ) (hi : i < k) :
    ((List.range k).map f).getD i d = f i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hlen : ((List.range k).map f).length = k := by simp
    by_cases hik : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hik),
        ← List.getD_eq_getElem?_getD]
      exact ih i hik
    · have hieq : i = k := by omega
      subst hieq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
      rfl

theorem getD_head7 {α : Type} (x : α) (f : ℕ → α) (d : α) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 7) :
    (x :: (List.range' 1 7).map f).getD n d = f n := by
  interval_cases n <;> rfl

theorem getD_head10 {α : Type} (x : α) (f : ℕ → α) (d : α) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10) :
    (x :: (List.range' 1 10).map f).getD n d = f n := by
  interval_cases n <;> rfl

theorem getD_head2 {α : Type} (x y : α) (f : ℕ → α) (d : α) (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 10) :
    (x :: y :: (List.range' 2 9).map f).getD n d = f n := by
  interval_cases n <;> rfl

theorem zmat_len (k : ℕ) : (KFold.zmat KFold.natOps k).length = k := by
  simp [KFold.zmat]

theorem zmat_rowlen (k q : ℕ) (hq : q < k) : ((KFold.zmat KFold.natOps k).getD q []).length = k := by
  unfold KFold.zmat
  rw [getD_replicate_lt k q _ [] hq]
  simp [KFold.zrow]

theorem zmat_getD (k q s : ℕ) :
    ((KFold.zmat KFold.natOps k).getD q []).getD s 0 = 0 := by
  unfold KFold.zmat KFold.zrow
  change ((List.replicate k (List.replicate k 0)).getD q []).getD s 0 = 0
  by_cases hq : q < k
  · rw [getD_replicate_lt k q _ [] hq]
    exact getD_replicate_self k s 0
  · rw [getD_of_length_le (List.replicate k (List.replicate k 0)) q [] (by simp; omega)]
    rfl

theorem zrow_len (k : ℕ) : (KFold.zrow KFold.natOps k).length = k := by
  simp [KFold.zrow]

theorem zrow_get (k t : ℕ) : (KFold.zrow KFold.natOps k).getD t 0 = 0 :=
  getD_replicate_self k t 0

theorem addAt_length {R : Type} (o : KFold.Ops R) (i : ℕ) (a : R) (l : List R) :
    (KFold.addAt o i a l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      show (y :: KFold.addAt o i a ys).length = (y :: ys).length
      rw [List.length_cons, List.length_cons, ih]

theorem addAt_getD (i a : ℕ) (l : List ℕ) (t : ℕ) (ht : t < l.length) :
    (KFold.addAt KFold.natOps i a l).getD t 0 = l.getD t 0 + if i = t then a else 0 := by
  induction l generalizing i t with
  | nil => simp at ht
  | cons y ys ih =>
    cases i with
    | zero =>
      cases t with
      | zero => show y + a = y + if 0 = 0 then a else 0; simp
      | succ t => show ys.getD t 0 = ys.getD t 0 + if 0 = t + 1 then a else 0; simp
    | succ i =>
      cases t with
      | zero => show y = y + if i + 1 = 0 then a else 0; simp
      | succ t =>
        show (KFold.addAt KFold.natOps i a ys).getD t 0 = ys.getD t 0 + if i + 1 = t + 1 then a else 0
        rw [ih i t (by simp at ht; omega)]
        simp

theorem scat1_length {R : Type} (o : KFold.Ops R) (L : List (ℕ × R)) (m : List R) :
    (KFold.scat1 o m L).length = m.length := by
  induction L generalizing m with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (addAt_length o e.1 e.2 m)

theorem scat1_getD (L : List (ℕ × ℕ)) (m : List ℕ) (t : ℕ) (ht : t < m.length) :
    (KFold.scat1 KFold.natOps m L).getD t 0 = m.getD t 0 + (L.map fun e => if e.1 = t then e.2 else 0).sum := by
  induction L generalizing m with
  | nil => simp [KFold.scat1]
  | cons e es ih =>
    show (KFold.scat1 KFold.natOps (KFold.addAt KFold.natOps e.1 e.2 m) es).getD t 0 = _
    rw [ih _ (by rw [addAt_length]; exact ht), addAt_getD _ _ _ _ ht, List.map_cons, List.sum_cons,
      Nat.add_assoc]

theorem addAt2_length {R : Type} (o : KFold.Ops R) (p r : ℕ) (a : R) (m : List (List R)) :
    (KFold.addAt2 o p r a m).length = m.length := by
  induction m generalizing p with
  | nil => cases p <;> rfl
  | cons y ys ih =>
    cases p with
    | zero => rfl
    | succ p =>
      show (y :: KFold.addAt2 o p r a ys).length = (y :: ys).length
      rw [List.length_cons, List.length_cons, ih]

theorem addAt2_rowlen {R : Type} (o : KFold.Ops R) (p r : ℕ) (a : R) (m : List (List R)) (q : ℕ) :
    ((KFold.addAt2 o p r a m).getD q []).length = (m.getD q []).length := by
  induction m generalizing p q with
  | nil => cases p <;> rfl
  | cons y ys ih =>
    cases p with
    | zero =>
      cases q with
      | zero => exact addAt_length o r a y
      | succ q => rfl
    | succ p =>
      cases q with
      | zero => rfl
      | succ q => exact ih p q

theorem addAt2_getD (p r a : ℕ) (m : List (List ℕ)) (q s : ℕ) (hq : q < m.length)
    (hs : s < (m.getD q []).length) :
    ((KFold.addAt2 KFold.natOps p r a m).getD q []).getD s 0 =
      (m.getD q []).getD s 0 + if p = q ∧ r = s then a else 0 := by
  induction m generalizing p q with
  | nil => simp at hq
  | cons y ys ih =>
    cases p with
    | zero =>
      cases q with
      | zero =>
        show (KFold.addAt KFold.natOps r a y).getD s 0 = y.getD s 0 + if 0 = 0 ∧ r = s then a else 0
        rw [addAt_getD r a y s hs]
        simp
      | succ q =>
        show (ys.getD q []).getD s 0 = (ys.getD q []).getD s 0 + if 0 = q + 1 ∧ r = s then a else 0
        simp
    | succ p =>
      cases q with
      | zero =>
        show y.getD s 0 = y.getD s 0 + if p + 1 = 0 ∧ r = s then a else 0
        simp
      | succ q =>
        show ((KFold.addAt2 KFold.natOps p r a ys).getD q []).getD s 0 =
          (ys.getD q []).getD s 0 + if p + 1 = q + 1 ∧ r = s then a else 0
        rw [ih p q (by simp at hq; omega) hs]
        simp

theorem scat2_length {R : Type} (o : KFold.Ops R) (L : List (ℕ × ℕ × R)) (m : List (List R)) :
    (KFold.scat2 o m L).length = m.length := by
  induction L generalizing m with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (addAt2_length o e.1 e.2.1 e.2.2 m)

theorem scat2_rowlen {R : Type} (o : KFold.Ops R) (L : List (ℕ × ℕ × R)) (m : List (List R)) (q : ℕ) :
    ((KFold.scat2 o m L).getD q []).length = (m.getD q []).length := by
  induction L generalizing m with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (addAt2_rowlen o e.1 e.2.1 e.2.2 m q)

theorem scat2_getD (L : List (ℕ × ℕ × ℕ)) (m : List (List ℕ)) (q s : ℕ) (hq : q < m.length)
    (hs : s < (m.getD q []).length) :
    ((KFold.scat2 KFold.natOps m L).getD q []).getD s 0 =
      (m.getD q []).getD s 0 + (L.map fun e => if e.1 = q ∧ e.2.1 = s then e.2.2 else 0).sum := by
  induction L generalizing m with
  | nil => simp [KFold.scat2]
  | cons e es ih =>
    show ((KFold.scat2 KFold.natOps (KFold.addAt2 KFold.natOps e.1 e.2.1 e.2.2 m) es).getD q []).getD s 0 = _
    rw [ih _ (by rw [addAt2_length]; exact hq) (by rw [addAt2_rowlen]; exact hs),
      addAt2_getD _ _ _ _ _ _ hq hs, List.map_cons, List.sum_cons, Nat.add_assoc]

/-! ### 3. List sums as `Finset.range` / `Finset.Ico` sums -/

theorem lsum_range (k : ℕ) (g : ℕ → ℕ) : ((List.range k).map g).sum = ∑ i ∈ range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem lsum_range' (a k : ℕ) (g : ℕ → ℕ) :
    ((List.range' a k).map g).sum = ∑ i ∈ range k, g (a + i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', Nat.add_zero,
      Nat.add_comm (g a)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    omega

theorem lsum_range'_Ico (lo k : ℕ) (g : ℕ → ℕ) :
    ((List.range' lo k).map g).sum = ∑ x ∈ Finset.Ico lo (lo + k), g x := by
  rw [lsum_range', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem lsum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → ℕ) :
    ((l.flatMap f).map h).sum = (l.map fun a => ((f a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem lsum_range'_ind (lo k N : ℕ) (h : lo + k ≤ N) (g : ℕ → ℕ) :
    ((List.range' lo k).map g).sum = ∑ x ∈ range N, if lo ≤ x ∧ x < lo + k then g x else 0 := by
  rw [lsum_range', ← Finset.sum_filter]
  have e : (range N).filter (fun x => lo ≤ x ∧ x < lo + k) = Finset.Ico lo (lo + k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor <;> intro hx <;> omega
  rw [e, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem sum_range_ind (k N : ℕ) (h : k ≤ N) (g : ℕ → ℕ) :
    ∑ i ∈ range k, g i = ∑ x ∈ range N, if x < k then g x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> intro hx <;> omega

theorem sum_range_Ico_ite (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℕ) :
    (∑ v ∈ range (n + 1), if 1 ≤ v ∧ P v then F v else 0) =
      ∑ v ∈ Ico 1 (n + 1), if P v then F v else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hv1, hv2, hP⟩; exact ⟨⟨hv2, hv1⟩, hP⟩
  · rintro ⟨⟨hv1, hv2⟩, hP⟩; exact ⟨hv2, hv1, hP⟩

theorem ite_sum_zero {ι : Type} (c : Prop) [Decidable c] (s : Finset ι) (f : ι → ℕ) :
    (if c then ∑ y ∈ s, f y else 0) = ∑ y ∈ s, if c then f y else 0 := by
  by_cases h : c <;> simp [h]

theorem sum_comm3 (s1 s2 s3 : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s3, F a b d = ∑ d ∈ s3, ∑ a ∈ s1, ∑ b ∈ s2, F a b d :=
  calc ∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s3, F a b d = ∑ a ∈ s1, ∑ d ∈ s3, ∑ b ∈ s2, F a b d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_comm4 (s1 s2 s3 s4 : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, F a b c d = ∑ d ∈ s4, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, F a b c d :=
  calc ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, F a b c d
        = ∑ a ∈ s1, ∑ d ∈ s4, ∑ b ∈ s2, ∑ c ∈ s3, F a b c d :=
        Finset.sum_congr rfl fun a _ => sum_comm3 s2 s3 s4 (F a)
    _ = _ := Finset.sum_comm

theorem sum_comm5 (s1 s2 s3 s4 s5 : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ e ∈ s4, ∑ d ∈ s5, F a b c e d =
      ∑ d ∈ s5, ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ e ∈ s4, F a b c e d :=
  calc ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ e ∈ s4, ∑ d ∈ s5, F a b c e d
        = ∑ a ∈ s1, ∑ d ∈ s5, ∑ b ∈ s2, ∑ c ∈ s3, ∑ e ∈ s4, F a b c e d :=
        Finset.sum_congr rfl fun a _ => sum_comm4 s2 s3 s4 s5 (F a)
    _ = _ := Finset.sum_comm

/-! ### 4. The enumeration lists & per-entry kernel formulas -/

theorem sum_xPairsN (n : ℕ) (ψ : ℕ × ℕ → ℕ) :
    ((KFold.xPairsN n).map ψ).sum =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), if 1 ≤ v ∧ v + x ≤ n then ψ (v, x) else 0 := by
  unfold KFold.xPairsN
  rw [lsum_flatMap, lsum_range'_ind 1 n (n + 1) (by omega)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := Finset.mem_range.mp hv
  by_cases h1 : 1 ≤ v ∧ v < 1 + n
  · rw [if_pos h1, List.map_map, lsum_range, sum_range_ind (n - v + 1) (n + 1) (by omega)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg h1]
    symm
    exact Finset.sum_eq_zero fun x _ => by split_ifs <;> first | rfl | (exfalso; omega)

theorem sum_xPairsN_Ico (n : ℕ) (ψ : ℕ × ℕ → ℕ) :
    ((KFold.xPairsN n).map ψ).sum =
      ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ range (n + 1), if v + x ≤ n then ψ (v, x) else 0 := by
  rw [sum_xPairsN]
  have h : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), if 1 ≤ v ∧ v + x ≤ n then ψ (v, x) else 0) =
      ∑ v ∈ range (n + 1), if 1 ≤ v ∧ True then
        (∑ x ∈ range (n + 1), if v + x ≤ n then ψ (v, x) else 0) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 1 ≤ v
    · simp only [hv, true_and, and_true, ↓reduceIte]
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [h, sum_range_Ico_ite]
  exact Finset.sum_congr rfl fun _ _ => if_pos trivial

theorem sum_jPairsN (n : ℕ) (ψ : ℕ × ℕ → ℕ) :
    ((KFold.jPairsN n).map ψ).sum =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), if 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n then ψ (v, x) else 0 := by
  unfold KFold.jPairsN
  rw [lsum_flatMap, lsum_range'_ind 1 (n - 1) (n + 1) (by omega)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := Finset.mem_range.mp hv
  by_cases h1 : 1 ≤ v ∧ v < 1 + (n - 1)
  · rw [if_pos h1, List.map_map, lsum_range'_ind 1 (n - v) (n + 1) (by omega)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg h1]
    symm
    exact Finset.sum_eq_zero fun x _ => by split_ifs <;> first | rfl | (exfalso; omega)

theorem sum_jPairsN_Ico (n : ℕ) (ψ : ℕ × ℕ → ℕ) :
    ((KFold.jPairsN n).map ψ).sum =
      ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1), if v + x ≤ n then ψ (v, x) else 0 := by
  rw [sum_jPairsN]
  have h1 : (∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), if 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n then ψ (v, x) else 0) =
      ∑ v ∈ range (n + 1), if 1 ≤ v ∧ True then
        (∑ x ∈ range (n + 1), if 1 ≤ x ∧ v + x ≤ n then ψ (v, x) else 0) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 1 ≤ v
    · simp only [hv, true_and, and_true, ↓reduceIte]
    · simp only [hv, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [h1, sum_range_Ico_ite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [if_pos trivial, sum_range_Ico_ite]

theorem kJts_nat (T : KFold.Tab ℕ) (n v x : ℕ) (h : v + x ≤ n) :
    KFold.kJts KFold.natOps T n v x = cfg2 n v x * ∑ d ∈ range 5, wTs d * T.j n v x d := by
  unfold KFold.kJts
  rw [osum_nat', mult3_eq n v x h]
  show cfg2 n v x * ((List.range 3).map fun d => 2 ^ (4 - d) * T.j n v x d).sum = _
  congr 1
  rw [lsum_range, sum_range_ind 3 5 (by omega)]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold wTs
  split_ifs <;> simp

theorem kJtd_nat (T : KFold.Tab ℕ) (n v x : ℕ) (h : v + x ≤ n) :
    KFold.kJtd KFold.natOps T n v x = cfg2 n v x * ∑ d ∈ range 5, wTd d * T.j n v x d := by
  unfold KFold.kJtd
  rw [osum_nat', mult3_eq n v x h]
  have hsum : ((List.range 5).map fun d => KFold.wTd d * 2 ^ (4 - d) * T.j n v x d).sum =
      ∑ d ∈ range 5, wTd d * T.j n v x d := by
    rw [lsum_range]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [wTd_mul_eq d (Finset.mem_range.mp hd)]
  exact congrArg (cfg2 n v x * ·) hsum

theorem kX_nat (T : KFold.Tab ℕ) (d n v x : ℕ) (h : v + x ≤ n) :
    KFold.kX KFold.natOps T d n v x = cfg2 n v x * T.f3 n v x d := by
  unfold KFold.kX
  rw [mult3_eq n v x h]
  rfl

/-! ### 5. Entry by entry: RHO-B1 list fold = RHO-B2 Finset fold -/

theorem entry_S1_1 (T : KFold.Tab ℕ) (n v : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7) (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    ((KFold.bS1_1 KFold.natOps T).getD n []).getD (v - 1) 0 = cfg1 n v * T.f n v := by
  unfold KFold.bS1_1
  rw [getD_head7 _ _ _ n h1 h7, getD_range' _ _ 1 n (v - 1) (by omega),
    show 1 + (v - 1) = v by omega, cF_nat, if_pos ⟨hv1, hvn⟩]

theorem entry_S2_4 (T : KFold.Tab ℕ) (n v : ℕ) (h1 : 1 ≤ n) (h10 : n ≤ 10) (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    ((KFold.bS2_4 KFold.natOps T).getD n []).getD (v - 1) 0 = 4 * (cfg1 n v * T.f2 n v) := by
  unfold KFold.bS2_4
  rw [getD_head10 _ _ _ n h1 h10, getD_range' _ _ 1 n (v - 1) (by omega),
    show 1 + (v - 1) = v by omega]
  show 4 * KFold.cF KFold.natOps T.f2 n v = _
  rw [cF_nat, if_pos ⟨hv1, hvn⟩]

private theorem entry_SJ_scat_eq (k : ℕ → ℕ → ℕ) (n p r : ℕ) (h2 : 2 ≤ n)
    (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    ((KFold.scat2 KFold.natOps (KFold.zmat KFold.natOps (min (n - 1) 8))
      ((KFold.jPairsN n).map fun q => (min q.1 8 - 1, min q.2 8 - 1, k q.1 q.2))).getD (p - 1) []).getD
        (r - 1) 0 =
      ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
        if v + x ≤ n ∧ min v 8 = p ∧ min x 8 = r then k v x else 0 := by
  set lim := min (n - 1) 8
  by_cases hlim : p - 1 < lim ∧ r - 1 < lim
  · rw [scat2_getD _ _ (p - 1) (r - 1) (by rw [zmat_len]; exact hlim.1)
        (by rw [zmat_rowlen _ _ hlim.1]; exact hlim.2),
      zmat_getD, Nat.zero_add, List.map_map, sum_jPairsN_Ico]
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun x hx => ?_
    have hv1 := (Finset.mem_Ico.mp hv).1
    have hx1 := (Finset.mem_Ico.mp hx).1
    simp only [Function.comp_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hzero_lhs : ((KFold.scat2 KFold.natOps (KFold.zmat KFold.natOps lim)
        ((KFold.jPairsN n).map fun q => (min q.1 8 - 1, min q.2 8 - 1, k q.1 q.2))).getD (p - 1) []).getD
          (r - 1) 0 = 0 := by
      by_cases hp_lt : p - 1 < lim
      · have hr_ge : lim ≤ r - 1 := by omega
        exact getD_of_length_le _ (r - 1) 0 (by rw [scat2_rowlen, zmat_rowlen _ _ hp_lt]; exact hr_ge)
      · have hp_ge : lim ≤ p - 1 := by omega
        rw [getD_of_length_le _ (p - 1) [] (by rw [scat2_length, zmat_len]; exact hp_ge)]
        rfl
    rw [hzero_lhs]
    symm
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun x hx => ?_
    have hv1 := (Finset.mem_Ico.mp hv).1
    have hx1 := (Finset.mem_Ico.mp hx).1
    rw [if_neg]
    intro ⟨hvx, hvp, hxr⟩
    omega

theorem entry_SJts (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h10 : n ≤ 10)
    (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    (((KFold.bSJts KFold.natOps T).getD n []).getD (p - 1) []).getD (r - 1) 0 =
      foldSJ wTs T.j n p r := by
  by_cases hn1 : n = 1
  · subst hn1
    have hL : (((KFold.bSJts KFold.natOps T).getD 1 []).getD (p - 1) []).getD (r - 1) 0 = 0 := rfl
    rw [hL]
    symm
    unfold foldSJ
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun x hx => ?_
    have hv1 := (Finset.mem_Ico.mp hv).1
    have hx1 := (Finset.mem_Ico.mp hx).1
    rw [if_neg]; omega
  · have h2 : 2 ≤ n := by omega
    unfold KFold.bSJts
    rw [getD_head2 _ _ _ _ n h2 h10, entry_SJ_scat_eq (KFold.kJts KFold.natOps T n) n p r h2 hp1 hr1]
    unfold foldSJ
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hcond
    · exact kJts_nat T n v x hcond.1
    · rfl

theorem entry_SJtd (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h10 : n ≤ 10)
    (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    (((KFold.bSJtd KFold.natOps T).getD n []).getD (p - 1) []).getD (r - 1) 0 =
      foldSJ wTd T.j n p r := by
  by_cases hn1 : n = 1
  · subst hn1
    have hL : (((KFold.bSJtd KFold.natOps T).getD 1 []).getD (p - 1) []).getD (r - 1) 0 = 0 := rfl
    rw [hL]
    symm
    unfold foldSJ
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun x hx => ?_
    have hv1 := (Finset.mem_Ico.mp hv).1
    have hx1 := (Finset.mem_Ico.mp hx).1
    rw [if_neg]; omega
  · have h2 : 2 ≤ n := by omega
    unfold KFold.bSJtd
    rw [getD_head2 _ _ _ _ n h2 h10, entry_SJ_scat_eq (KFold.kJtd KFold.natOps T n) n p r h2 hp1 hr1]
    unfold foldSJ
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hcond
    · exact kJtd_nat T n v x hcond.1
    · rfl

theorem entry_M_tri (T : KFold.Tab ℕ) (n1 n2 t : ℕ) (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    (h12 : n1 ≤ n2) (h27 : n2 ≤ 7) (ht1 : 1 ≤ t) :
    (((KFold.bMtri KFold.natOps T).getD (n1 - 1) []).getD (n2 - n1) []).getD (t - 1) 0 =
      foldM T.f n1 n2 t := by
  unfold KFold.bMtri
  rw [getD_range' _ _ 1 7 (n1 - 1) (by omega), show 1 + (n1 - 1) = n1 by omega,
    getD_range' _ _ n1 (8 - n1) (n2 - n1) (by omega), show n1 + (n2 - n1) = n2 by omega]
  unfold KFold.bMcell
  by_cases ht_lim : t - 1 < min (n1 + n2) 11
  · rw [scat1_getD _ _ (t - 1) (by rw [zrow_len]; exact ht_lim), zrow_get, Nat.zero_add,
      lsum_flatMap, lsum_range'_Ico, show 1 + n1 = n1 + 1 by omega]
    unfold foldM
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v1 hv1 => ?_
    have hv1' := Finset.mem_Ico.mp hv1
    rw [List.map_map, lsum_range'_Ico, show 1 + n2 = n2 + 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v2 hv2 => ?_
    have hv2' := Finset.mem_Ico.mp hv2
    simp only [Function.comp_apply, natOps_mul, natOps_cst, cF_nat]
    have hv1_ok : 1 ≤ v1 ∧ v1 ≤ n1 := ⟨hv1'.1, by omega⟩
    have hv2_ok : 1 ≤ v2 ∧ v2 ≤ n2 := ⟨hv2'.1, by omega⟩
    rw [if_pos hv1_ok, if_pos hv2_ok]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [getD_of_length_le _ (t - 1) 0 (by rw [scat1_length, zrow_len]; omega)]
    symm
    unfold foldM
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun v1 hv1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun v2 hv2 => ?_
    have hv1' := Finset.mem_Ico.mp hv1
    have hv2' := Finset.mem_Ico.mp hv2
    rw [if_neg (by omega), mul_zero]

/-- Five-fold sum form of `xtermsGen` over `ds` and weight `w`. -/
theorem xtermsGen_sum (T : KFold.Tab ℕ) (ds : List ℕ) (w : ℕ → ℕ) (n1 n2 p r : ℕ) :
    ((KFold.xtermsGen KFold.natOps ds w (KFold.kXL KFold.natOps T) n1 n2).map
        (KFold.selv KFold.natOps p r)).sum =
      ((ds.map fun d => w d *
        ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p + 1 ∧ min (x1 + v2) 8 = r + 1 then
            (cfg2 n1 v1 x1 * T.f3 n1 v1 x1 d) * (cfg2 n2 v2 x2 * T.f3 n2 v2 x2 d)
          else 0).sum) := by
  unfold KFold.xtermsGen
  rw [lsum_flatMap]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  unfold KFold.xprod KFold.kXL
  rw [lsum_flatMap, List.map_map, sum_xPairsN_Ico]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun x1 _ => ?_
  have hv1' := Finset.mem_Ico.mp hv1
  by_cases hA : v1 + x1 ≤ n1
  · rw [if_pos hA, Function.comp_apply, List.map_map, List.map_map, sum_xPairsN_Ico]
    refine Finset.sum_congr rfl fun v2 hv2 => Finset.sum_congr rfl fun x2 _ => ?_
    have hv2' := Finset.mem_Ico.mp hv2
    simp only [Function.comp_apply, selv_nat, natOps_mul, natOps_cst]
    by_cases hB : v2 + x2 ≤ n2
    · rw [if_pos hB, kX_nat T d n1 v1 x1 hA, kX_nat T d n2 v2 x2 hB]
      have heq : (min (v1 + x2) 8 - 1 = p ∧ min (v2 + x1) 8 - 1 = r) ↔
          (v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p + 1 ∧ min (x1 + v2) 8 = r + 1) := by
        rw [Nat.add_comm x1 v2]
        have := hv1'.1
        have := hv2'.1
        omega
      by_cases hc : v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p + 1 ∧ min (x1 + v2) 8 = r + 1
      · rw [if_pos (heq.mpr hc), if_pos hc]; ring
      · rw [if_neg (fun h => hc (heq.mp h)), if_neg hc]; simp
    · rw [if_neg hB, if_neg (fun h => hB h.2.1), mul_zero]
  · rw [if_neg hA]
    symm
    refine Finset.sum_eq_zero fun v2 _ => Finset.sum_eq_zero fun x2 _ => ?_
    rw [if_neg (fun h => hA h.1), mul_zero]

private theorem entry_X_cell_gen (T : KFold.Tab ℕ) (ds : List ℕ) (w' w : ℕ → ℕ)
    (k : ℕ) (hds : ds = List.range k) (hk : k ≤ 5)
    (hw : ∀ d < 5, (if d < k then w' d else 0) = w d)
    (n1 n2 p r : ℕ) (h1 : 1 ≤ n1) (_h12 : n1 ≤ n2) (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    ((KFold.bXcellGenL KFold.natOps ds w' (KFold.kXL KFold.natOps T) n1 n2).getD (p - 1) []).getD
        (r - 1) 0 =
      foldX w T.f3 n1 n2 p r := by
  unfold KFold.bXcellGenL
  dsimp only
  set lim := min (n1 + n2 - 1) 8
  by_cases hlim : p - 1 < lim ∧ r - 1 < lim
  · rw [getD_range _ _ lim (p - 1) hlim.1, getD_range _ _ lim (r - 1) hlim.2, osum_nat',
      xtermsGen_sum, hds, lsum_range, sum_range_ind k 5 hk]
    unfold foldX
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd5 := Finset.mem_range.mp hd
    rw [← hw d hd5]
    by_cases hdk : d < k
    · rw [if_pos hdk, if_pos hdk]
      congr 1
      refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun x1 _ =>
        Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun x2 _ => ?_
      rw [show (p - 1) + 1 = p by omega, show (r - 1) + 1 = r by omega]
    · rw [if_neg hdk, if_neg hdk, zero_mul]
  · have hzero : ((List.range lim |>.map fun p' => List.range lim |>.map fun r' =>
        KFold.osum KFold.natOps
          ((KFold.xtermsGen KFold.natOps ds w' (KFold.kXL KFold.natOps T) n1 n2).map
            (KFold.selv KFold.natOps p' r'))).getD (p - 1) []).getD (r - 1) 0 = 0 := by
      by_cases hp_lt : p - 1 < lim
      · rw [getD_range _ _ lim (p - 1) hp_lt]
        exact getD_of_length_le _ (r - 1) 0 (by simp; omega)
      · rw [getD_of_length_le _ (p - 1) [] (by simp; omega)]
        rfl
    rw [hzero]
    symm
    unfold foldX
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun v1 hv1 => Finset.sum_eq_zero fun x1 _ =>
      Finset.sum_eq_zero fun v2 hv2 => Finset.sum_eq_zero fun x2 _ => ?_
    have hv1' := (Finset.mem_Ico.mp hv1).1
    have hv2' := (Finset.mem_Ico.mp hv2).1
    rw [if_neg]
    intro ⟨h1x, h2x, hvp, hxr⟩
    omega

theorem entry_Xts_tri (T : KFold.Tab ℕ) (n1 n2 p r : ℕ) (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    (h12 : n1 ≤ n2) (h27 : n2 ≤ 7) (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    ((((KFold.bXtsTri KFold.natOps T).getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD
        (r - 1) 0 =
      foldX wTs T.f3 n1 n2 p r := by
  unfold KFold.bXtsTri
  rw [getD_range' _ _ 1 7 (n1 - 1) (by omega), show 1 + (n1 - 1) = n1 by omega]
  unfold KFold.bXtsRowL KFold.bXrowGenL
  rw [getD_range' _ _ n1 (8 - n1) (n2 - n1) (by omega), show n1 + (n2 - n1) = n2 by omega]
  exact entry_X_cell_gen T (List.range 3) (fun d => 2 ^ (4 - d)) wTs 3 rfl (by omega)
    (fun d _ => rfl) n1 n2 p r h1 h12 hp1 hr1

theorem entry_Xtd_tri (T : KFold.Tab ℕ) (n1 n2 p r : ℕ) (h1 : 1 ≤ n1) (h7 : n1 ≤ 7)
    (h12 : n1 ≤ n2) (h27 : n2 ≤ 7) (hp1 : 1 ≤ p) (hr1 : 1 ≤ r) :
    ((((KFold.bXtdTri KFold.natOps T).getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD
        (r - 1) 0 =
      foldX wTd T.f3 n1 n2 p r := by
  unfold KFold.bXtdTri
  rw [getD_range' _ _ 1 7 (n1 - 1) (by omega), show 1 + (n1 - 1) = n1 by omega]
  unfold KFold.bXtdRowL KFold.bXrowGenL
  rw [getD_range' _ _ n1 (8 - n1) (n2 - n1) (by omega), show n1 + (n2 - n1) = n2 by omega]
  exact entry_X_cell_gen T (List.range 5) (fun d => KFold.wTd d * 2 ^ (4 - d)) wTd 5 rfl le_rfl
    (fun d hd => by rw [if_pos hd, wTd_mul_eq d hd]) n1 n2 p r h1 h12 hp1 hr1

private theorem entry_XA_scat_eq (T : KFold.Tab ℕ) (ds : List ℕ) (w' w : ℕ → ℕ)
    (k : ℕ) (hds : ds = List.range k) (hk : k ≤ 5)
    (hw : ∀ d < 5, (if d < k then w' d else 0) = w d)
    (n p r : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hrn : r < n) :
    ((KFold.scat2 KFold.natOps (KFold.zmat KFold.natOps n)
      (ds.flatMap fun d => (KFold.xPairsN n).map fun a =>
        (min a.1 8 - 1, min a.2 8, w' d * KFold.kX KFold.natOps T d n a.1 a.2))).getD
          (p - 1) []).getD r 0 =
      foldXA w T.f3 n p r := by
  rw [scat2_getD _ _ (p - 1) r (by rw [zmat_len]; omega)
      (by rw [zmat_rowlen _ _ (by omega)]; exact hrn),
    zmat_getD, Nat.zero_add, lsum_flatMap, hds, lsum_range, sum_range_ind k 5 hk]
  have hinner : ∀ d : ℕ, ((List.map (fun e => if e.1 = p - 1 ∧ e.2.1 = r then e.2.2 else 0)
      ((KFold.xPairsN n).map fun a =>
        (min a.1 8 - 1, min a.2 8, w' d * KFold.kX KFold.natOps T d n a.1 a.2))).sum) =
      w' d * (cfg2 n p r * T.f3 n p r d) := by
    intro d
    rw [List.map_map, sum_xPairsN]
    simp only [Function.comp_def]
    have hp_mem : p ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
    have hr_mem : r ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
    have hstep : ∀ v ∈ range (n + 1), ∀ x ∈ range (n + 1),
        (if 1 ≤ v ∧ v + x ≤ n then
          (if min v 8 - 1 = p - 1 ∧ min x 8 = r then w' d * KFold.kX KFold.natOps T d n v x else 0)
        else 0) =
        if v = p then (if x = r then
          (if p + r ≤ n then w' d * (cfg2 n p r * T.f3 n p r d) else 0) else 0) else 0 := by
      intro v hv x hx
      have hv_lt := Finset.mem_range.mp hv
      have hx_lt := Finset.mem_range.mp hx
      by_cases h1v : 1 ≤ v ∧ v + x ≤ n
      · rw [if_pos h1v]
        have heq : (min v 8 - 1 = p - 1 ∧ min x 8 = r) ↔ (v = p ∧ x = r) := by omega
        by_cases hpr : v = p ∧ x = r
        · obtain ⟨rfl, rfl⟩ := hpr
          rw [if_pos (heq.mpr ⟨rfl, rfl⟩), if_pos rfl, if_pos rfl, if_pos h1v.2,
            kX_nat T d n v x h1v.2]
        · rw [if_neg (fun h => hpr (heq.mp h))]
          by_cases hvp : v = p
          · rw [if_pos hvp, if_neg (fun hxr => hpr ⟨hvp, hxr⟩)]
          · rw [if_neg hvp]
      · rw [if_neg h1v]
        by_cases hvp : v = p
        · by_cases hxr : x = r
          · subst hvp; subst hxr
            rw [if_pos rfl, if_pos rfl, if_neg (by omega)]
          · rw [if_pos hvp, if_neg hxr]
        · rw [if_neg hvp]
    rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun x hx => hstep v hv x hx]
    have hsum1 : ∀ v, (∑ x ∈ range (n + 1), if v = p then if x = r then
        (if p + r ≤ n then w' d * (cfg2 n p r * T.f3 n p r d) else 0) else 0 else 0) =
        if v = p then (if p + r ≤ n then w' d * (cfg2 n p r * T.f3 n p r d) else 0) else 0 := by
      intro v
      by_cases hvp : v = p
      · simp [hvp, Finset.sum_ite_eq', hr_mem]
      · simp [hvp]
    simp_rw [hsum1, Finset.sum_ite_eq', if_pos hp_mem]
    by_cases hpr : p + r ≤ n
    · rw [if_pos hpr]
    · rw [if_neg hpr]
      have hch : (n - p).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [cfg2, hch]
  unfold foldXA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd5 := Finset.mem_range.mp hd
  rw [← hw d hd5]
  by_cases hdk : d < k
  · rw [if_pos hdk, if_pos hdk, hinner d]
    ring
  · rw [if_neg hdk, if_neg hdk, zero_mul, mul_zero]

theorem entry_XAs (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hrn : r < n) :
    (((KFold.bXAs KFold.natOps T).getD n []).getD (p - 1) []).getD r 0 = foldXA wTs T.f3 n p r := by
  unfold KFold.bXAs
  rw [getD_head7 _ _ _ n h1 h7]
  exact entry_XA_scat_eq T (List.range 3) (fun d => 2 ^ (4 - d)) wTs 3 rfl (by omega)
    (fun d _ => rfl) n p r h1 h7 hp1 hpn hrn

theorem entry_XAd (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hrn : r < n) :
    (((KFold.bXAd KFold.natOps T).getD n []).getD (p - 1) []).getD r 0 = foldXA wTd T.f3 n p r := by
  unfold KFold.bXAd
  rw [getD_head7 _ _ _ n h1 h7]
  exact entry_XA_scat_eq T (List.range 5) (fun d => KFold.wTd d * 2 ^ (4 - d)) wTd 5 rfl le_rfl
    (fun d hd => by rw [if_pos hd, wTd_mul_eq d hd]) n p r h1 h7 hp1 hpn hrn

/-! ### 6. The generic glue theorem -/

/-- **KernelFold from the list fold.** If the `natOps` list fold of a table `T` (`bS1_1 … bXAd`)
equals the Fable T1 kernel lists `tkD180_*` field by field, then `RhoB2.KernelFold T.f T.f2 T.j T.f3`
holds, each inequality being an equality. -/
theorem kernelFold_of_build (T : KFold.Tab ℕ)
    (hS1 : KFold.bS1_1 KFold.natOps T = tkD180_S1_1)
    (hS2 : KFold.bS2_4 KFold.natOps T = tkD180_S2_4)
    (hSJts : KFold.bSJts KFold.natOps T = tkD180_SJts)
    (hSJtd : KFold.bSJtd KFold.natOps T = tkD180_SJtd)
    (hM : KFold.bMtri KFold.natOps T = tkD180_M_tri)
    (hXts : KFold.bXtsTri KFold.natOps T = tkD180_Xts_tri)
    (hXtd : KFold.bXtdTri KFold.natOps T = tkD180_Xtd_tri)
    (hXAs : KFold.bXAs KFold.natOps T = tkD180_XAs)
    (hXAd : KFold.bXAd KFold.natOps T = tkD180_XAd) :
    KernelFold T.f T.f2 T.j T.f3 where
  hS1 n hn1 hn7 v hv1 hvn := by
    unfold kS1_1
    rw [← hS1, entry_S1_1 T n v hn1 hn7 hv1 hvn]
  hS2 n hn1 hn10 v hv1 hvn := by
    unfold kS2_4
    rw [← hS2, entry_S2_4 T n v hn1 hn10 hv1 hvn]
  hSJts n hn1 hn10 p hp1 _ r hr1 _ := by
    unfold kSJts
    rw [← hSJts, entry_SJts T n p r hn1 hn10 hp1 hr1]
  hSJtd n hn1 hn10 p hp1 _ r hr1 _ := by
    unfold kSJtd
    rw [← hSJtd, entry_SJtd T n p r hn1 hn10 hp1 hr1]
  hM n1 hn1 hn17 n2 hn12 hn27 t ht1 _ := by
    unfold kM_tri
    rw [← hM, entry_M_tri T n1 n2 t hn1 hn17 hn12 hn27 ht1]
  hXts n1 hn1 hn17 n2 hn12 hn27 p hp1 _ r hr1 _ := by
    unfold kXts_tri
    rw [← hXts, entry_Xts_tri T n1 n2 p r hn1 hn17 hn12 hn27 hp1 hr1]
  hXtd n1 hn1 hn17 n2 hn12 hn27 p hp1 _ r hr1 _ := by
    unfold kXtd_tri
    rw [← hXtd, entry_Xtd_tri T n1 n2 p r hn1 hn17 hn12 hn27 hp1 hr1]
  hXAs n hn1 hn7 p hp1 hpn r hrn := by
    unfold kXAs
    rw [← hXAs, entry_XAs T n p r hn1 hn7 hp1 hpn hrn]
  hXAd n hn1 hn7 p hp1 hpn r hrn := by
    unfold kXAd
    rw [← hXAd, entry_XAd T n p r hn1 hn7 hp1 hpn hrn]

end ShrincsGolfCandidate.RhoGlue
