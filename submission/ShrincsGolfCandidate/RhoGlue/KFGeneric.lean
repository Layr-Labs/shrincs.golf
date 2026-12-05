import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
import ShrincsGolfCandidate.RhoB2.PairTables

/-!
# RHO-GLUE-KF · generic reindexing: RHO-B1 list fold = RHO-B2 Finset fold

RHO-B1 (`KFold.lean`) builds the `pair_exact.py` kernels as lists (`bS1 … bXB`, scatter-adds `scat1/scat2`
over the enumeration lists `jPairsN`, `xPairsN`, `xterms`).  RHO-B2 (`PairTables.lean`) states the same fold
as filtered `Finset.range` sums (`foldSJ, foldM, foldX, foldXA, foldXB`, weights `cfg1`, `cfg2`, `kXd`).

For an arbitrary table `T : Tab ℕ` and an arbitrary `K : TK` with `K.mc2 = 6`, this file proves
`kernelFold_of_build`: if the `natOps` fold of `T` equals the kernel lists of `K` field by field, then
`KernelFold K T.f T.f2 T.j T.f3`.  Every entry is shown EQUAL to the RHO-B2 fold.  All proofs are generic in
the table (variables only, no literal evaluation): scatter-add = filtered list sum, list sums over `range`,
`range'`, `flatMap` = `Finset` sums, `mult3 n a b = C(n,a) C(n-a,b)`, and `Finset.sum_comm` to move the
`d`-sum of `foldX`/`foldXA`/`foldXB` outermost.
-/

namespace ShrincsGolfCandidate.RhoGlue

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.RhoB2 (cfg1 cfg2 kXd foldSJ foldM foldX foldXA foldXB KernelFold)

/-! ### 1. `natOps` normal forms -/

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

theorem kJ_nat (T : KFold.Tab ℕ) (n v x : ℕ) (h : v + x ≤ n) :
    KFold.kJ KFold.natOps T n v x = cfg2 n v x * ∑ d ∈ range 6, 2 ^ (5 - d) * T.j n v x d := by
  unfold KFold.kJ
  rw [osum_nat', mult3_eq n v x h]
  have hl : ∀ (g : ℕ → ℕ), ((List.range 6).map g).sum = ∑ d ∈ range 6, g d := by
    intro g; simp [List.sum_range_succ, Finset.sum_range_succ]
  rw [hl]
  rfl

theorem kX_nat (T : KFold.Tab ℕ) (d n v x : ℕ) (h : v + x ≤ n) :
    KFold.kX KFold.natOps T d n v x = cfg2 n v x * T.f3 n v x d := by
  unfold KFold.kX
  rw [mult3_eq n v x h]
  rfl

/-! ### 2. Lists, `getD`, and scatter-add -/

theorem getD_replicate_self {α : Type} (k i : ℕ) (x : α) : (List.replicate k x).getD i x = x := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.replicate_succ] using ih i

theorem getD_head {α : Type} (x : α) (f : ℕ → α) (d : α) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10) :
    (x :: (List.range' 1 10).map f).getD n d = f n := by
  interval_cases n <;> rfl

theorem getD_range8 {α : Type} (f : ℕ → α) (d : α) (i : ℕ) (h : i < 8) :
    ((List.range 8).map f).getD i d = f i := by
  interval_cases i <;> rfl

theorem getD_range12 {α : Type} (f : ℕ → α) (d : α) (i : ℕ) (h : i < 12) :
    ((List.range 12).map f).getD i d = f i := by
  interval_cases i <;> rfl

theorem bM_getD {R : Type} (o : KFold.Ops R) (T : KFold.Tab R) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10) :
    (KFold.bM o T).getD n [] = KFold.bMrow o T n := by
  interval_cases n <;> rfl

theorem bX_getD {R : Type} (o : KFold.Ops R) (T : KFold.Tab R) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10) :
    (KFold.bX o T).getD n [] = KFold.bXrow o T n := by
  interval_cases n <;> rfl

theorem zmat_len : (KFold.zmat KFold.natOps 8).length = 8 := rfl

theorem zmat_row (q : ℕ) (hq : q < 8) : (KFold.zmat KFold.natOps 8).getD q [] = List.replicate 8 0 := by
  interval_cases q <;> rfl

theorem zrow_len : (KFold.zrow KFold.natOps 12).length = 12 := rfl

theorem zrow_get (t : ℕ) : (KFold.zrow KFold.natOps 12).getD t 0 = 0 := getD_replicate_self 12 t 0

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

/-! ### 3. List sums as `Finset.range` sums -/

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

/-! ### 4. The enumeration lists -/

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

/-! ### 5. Entry by entry: RHO-B1 list fold = RHO-B2 Finset fold -/

theorem entry_S1 (T : KFold.Tab ℕ) (n v : ℕ) (h1 : 1 ≤ n) (h1' : n ≤ 10) (hv : v < 12) :
    ((KFold.bS1 KFold.natOps T).getD n []).getD v 0 = KFold.cF KFold.natOps T.f n v := by
  unfold KFold.bS1
  rw [getD_head _ _ _ n h1 h1', getD_range12 _ _ v hv]

theorem entry_S2 (T : KFold.Tab ℕ) (n v : ℕ) (h1 : 1 ≤ n) (h1' : n ≤ 10) (hv : v < 12) :
    ((KFold.bS2 KFold.natOps T).getD n []).getD v 0 = KFold.cF KFold.natOps T.f2 n v := by
  unfold KFold.bS2
  rw [getD_head _ _ _ n h1 h1', getD_range12 _ _ v hv]

theorem entry_SJ (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h1' : n ≤ 10) (hp : p < 8) (hr : r < 8) :
    (((KFold.bSJ KFold.natOps T).getD n []).getD p []).getD r 0 = foldSJ T.j 7 n p r := by
  unfold KFold.bSJ
  rw [getD_head _ _ _ n h1 h1',
    scat2_getD _ _ p r (by rw [zmat_len]; exact hp) (by rw [zmat_row p hp]; simpa using hr),
    zmat_row p hp, getD_replicate_self, Nat.zero_add, List.map_map, sum_jPairsN]
  unfold foldSJ
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | exact kJ_nat T n v x (by omega)

theorem entry_M (T : KFold.Tab ℕ) (n1 n2 t : ℕ) (h1 : 1 ≤ n1) (h1' : n1 ≤ 10) (h2 : 1 ≤ n2) (h2' : n2 ≤ 10)
    (ht : t < 12) :
    (((KFold.bM KFold.natOps T).getD n1 []).getD n2 []).getD t 0 = foldM T.f n1 n2 t := by
  rw [bM_getD _ _ n1 h1 h1']
  unfold KFold.bMrow
  rw [getD_head _ _ _ n2 h2 h2', scat1_getD _ _ t (by rw [zrow_len]; exact ht), zrow_get, Nat.zero_add,
    lsum_flatMap, lsum_range]
  unfold foldM
  refine Finset.sum_congr rfl fun v1 hv1 => ?_
  have hv1' := Finset.mem_range.mp hv1
  rw [List.map_map, lsum_range]
  refine Finset.sum_congr rfl fun v2 hv2 => ?_
  have hv2' := Finset.mem_range.mp hv2
  simp only [Function.comp_apply, natOps_mul, cF_nat]
  split_ifs <;> first | rfl | (exfalso; omega) | simp

/-- The `X` cell of the list fold as a five-fold `Finset` sum (`d` outermost). -/
theorem xterms_sum (T : KFold.Tab ℕ) (n1 n2 p r : ℕ) :
    ((KFold.xterms KFold.natOps (KFold.kXL KFold.natOps T) n1 n2).map (KFold.selv KFold.natOps p r)).sum =
      ∑ d ∈ range 6, ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
        ∑ x2 ∈ range (n2 + 1),
          if 1 ≤ v1 ∧ v1 + x1 ≤ n1 then (if 1 ≤ v2 ∧ v2 + x2 ≤ n2 then
            (if min (v1 + x2) 7 = p ∧ min (v2 + x1) 7 = r then
              2 ^ (5 - d) * KFold.kX KFold.natOps T d n1 v1 x1 * KFold.kX KFold.natOps T d n2 v2 x2
            else 0) else 0) else 0 := by
  unfold KFold.xterms
  rw [lsum_flatMap, lsum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold KFold.xprod KFold.kXL
  rw [lsum_flatMap, List.map_map, sum_xPairsN]
  refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun x1 _ => ?_
  by_cases hA : 1 ≤ v1 ∧ v1 + x1 ≤ n1
  · rw [if_pos hA]
    simp only [if_pos hA, Function.comp_apply]
    rw [List.map_map, List.map_map, sum_xPairsN]
    refine Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun x2 _ => ?_
    simp only [Function.comp_apply, selv_nat, natOps_mul, natOps_cst]
  · rw [if_neg hA]
    simp only [if_neg hA, Finset.sum_const_zero]

theorem entry_X (T : KFold.Tab ℕ) (n1 n2 p r : ℕ) (h1 : 1 ≤ n1) (h1' : n1 ≤ 10) (h2 : 1 ≤ n2) (h2' : n2 ≤ 10)
    (hp : p < 8) (hr : r < 8) :
    ((((KFold.bX KFold.natOps T).getD n1 []).getD n2 []).getD p []).getD r 0 = foldX T.f3 7 n1 n2 p r := by
  rw [bX_getD _ _ n1 h1 h1']
  unfold KFold.bXrow KFold.bXrowL
  rw [getD_head _ _ _ n2 h2 h2']
  unfold KFold.bXcellL
  rw [getD_range8 _ _ p hp, getD_range8 _ _ r hr, osum_nat', xterms_sum]
  unfold foldX
  simp only [ite_sum_zero]
  refine Eq.trans ?_ (sum_comm5 _ _ _ _ _ _).symm
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun x1 _ =>
    Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun x2 _ => ?_
  unfold kXd
  rw [Nat.add_comm x1 v2]
  split_ifs <;> first
    | rfl
    | (rw [kX_nat T d n1 v1 x1 (by omega), kX_nat T d n2 v2 x2 (by omega)]; ring)
    | simp

theorem entry_XA (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h1' : n ≤ 10) (hp : p < 8) (hr : r < 8) :
    (((KFold.bXA KFold.natOps T).getD n []).getD p []).getD r 0 = foldXA T.f3 7 n p r := by
  unfold KFold.bXA
  rw [getD_head _ _ _ n h1 h1',
    scat2_getD _ _ p r (by rw [zmat_len]; exact hp) (by rw [zmat_row p hp]; simpa using hr),
    zmat_row p hp, getD_replicate_self, Nat.zero_add, lsum_flatMap, lsum_range]
  simp only [List.map_map, sum_xPairsN]
  unfold foldXA
  simp only [ite_sum_zero]
  refine Eq.trans ?_ (sum_comm3 _ _ _ _).symm
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, natOps_mul, natOps_cst]
  unfold kXd
  split_ifs <;> first
    | rfl
    | (rw [kX_nat T d n v x (by omega)])

theorem entry_XB (T : KFold.Tab ℕ) (n p r : ℕ) (h1 : 1 ≤ n) (h1' : n ≤ 10) (hp : p < 8) (hr : r < 8) :
    (((KFold.bXB KFold.natOps T).getD n []).getD p []).getD r 0 = foldXB T.f3 7 n p r := by
  unfold KFold.bXB
  rw [getD_head _ _ _ n h1 h1',
    scat2_getD _ _ p r (by rw [zmat_len]; exact hp) (by rw [zmat_row p hp]; simpa using hr),
    zmat_row p hp, getD_replicate_self, Nat.zero_add, lsum_flatMap, lsum_range]
  simp only [List.map_map, sum_xPairsN]
  unfold foldXB
  simp only [ite_sum_zero]
  refine Eq.trans ?_ (sum_comm3 _ _ _ _).symm
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, natOps_mul, natOps_cst]
  unfold kXd
  split_ifs <;> first
    | rfl
    | (rw [kX_nat T d n v x (by omega)])

/-! ### 6. The generic glue theorem -/

/-- **KernelFold from the list fold.** If the `natOps` list fold of a table `T` (RHO-B1 `bS1 … bXB`) equals
the kernel lists of `K` (with `K.mc2 = 6`), then RHO-B2's `KernelFold K T.f T.f2 T.j T.f3` holds, each
inequality being an equality. -/
theorem kernelFold_of_build (T : KFold.Tab ℕ) (K : TK) (hmc : K.mc2 = 6)
    (hS1 : KFold.bS1 KFold.natOps T = K.S1) (hS2 : KFold.bS2 KFold.natOps T = K.S2)
    (hSJ : KFold.bSJ KFold.natOps T = K.SJ) (hM : KFold.bM KFold.natOps T = K.M)
    (hX : KFold.bX KFold.natOps T = K.X) (hXA : KFold.bXA KFold.natOps T = K.XA)
    (hXB : KFold.bXB KFold.natOps T = K.XB) :
    KernelFold K T.f T.f2 T.j T.f3 where
  S1 := by
    intro n hn h1 v hv hv1 hvn
    rw [← hS1, entry_S1 T n v h1 (by omega) hv, cF_nat, if_pos ⟨hv1, hvn⟩]
  S2 := by
    intro n hn h1 v hv hv1 hvn
    rw [← hS2, entry_S2 T n v h1 (by omega) hv, cF_nat, if_pos ⟨hv1, hvn⟩]
  SJ := by
    intro n hn h1 p hp r hr
    rw [hmc] at hp hr ⊢
    show foldSJ T.j 7 n p r ≤ _
    rw [← hSJ, entry_SJ T n p r h1 (by omega) (by omega) (by omega)]
  M := by
    intro n1 hn1 h1 n2 hn2 h2 t ht
    rw [← hM, entry_M T n1 n2 t h1 (by omega) h2 (by omega) ht]
  X := by
    intro n1 hn1 h1 n2 hn2 h2 p hp r hr
    rw [hmc] at hp hr ⊢
    show foldX T.f3 7 n1 n2 p r ≤ _
    rw [← hX, entry_X T n1 n2 p r h1 (by omega) h2 (by omega) (by omega) (by omega)]
  XA := by
    intro n hn h1 p hp r hr
    rw [hmc] at hp hr ⊢
    show foldXA T.f3 7 n p r ≤ _
    rw [← hXA, entry_XA T n p r h1 (by omega) (by omega) (by omega)]
  XB := by
    intro n hn h1 p hp r hr
    rw [hmc] at hp hr ⊢
    show foldXB T.f3 7 n p r ≤ _
    rw [← hXB, entry_XB T n p r h1 (by omega) (by omega) (by omega)]

end ShrincsGolfCandidate.RhoGlue
