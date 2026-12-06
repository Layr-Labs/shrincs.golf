import ShrincsGolfCandidate.RhoB2.PairSymmetry
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables
-- Build-order edge only (memory): chain `OccLayer2899 → OccEval_D180 → PairD180`, so no two of these
-- (peaks ~14 / ~7.5 / ~9 GiB) ever compile at the same time. Nothing from it is used here.
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccEval_D180

/-!
# RHO-B2 · specialisation to Fable T1's concrete `9L5` Butterfly kernels (`K96_v3443`)

1. Exports `exactPairCover_le_tkD180` (`TKSound`) and `exactPairCover_le_tkD180_tables`
   (`TablesSound` + `KernelFold`) over `Fin 32` and `Fin 6`.
2. Defines the clamped Fable T1 tables (`fUb_D180`, `f2Ub_D180`, `jUb_D180`, `f3Ub_D180`,
   default `SCALE_96 = 2^96` outside the certified prefix ranges) and proves `kernelFold_D180`
   purely by `decide` (no `native_decide`; no `Bgs4` declaration is used, the `OccEval_D180` import only
   orders the build), yielding `exactPairCover_le_D180`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

section Interface

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

theorem exactPairCover_le_tkD180 (hT : TKSound dig) (q : ℕ) :
    exactPairCover dig 16 q ≤ (pairNum q : ℝ) / (pairDen q : ℝ) :=
  exactPairCover_le_dp dig hT q

/-- D180 from RHO-B1's tables (scale `2^96`). -/
theorem exactPairCover_le_tkD180_tables (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig 96 fUb f2Ub JUb F3Ub) (hKF : KernelFold fUb f2Ub JUb F3Ub) (q : ℕ) :
    exactPairCover dig 16 q ≤ (pairNum q : ℝ) / (pairDen q : ℝ) :=
  exactPairCover_le_of_tables dig fUb f2Ub JUb F3Ub hTS hKF q

end Interface

/-! ### Clamped Fable T1 lookup tables (`SCALE_96 = 2^96` default) -/

section ConcreteTables

def fUb_D180 (n v : ℕ) : ℕ := (fUbD180.getD n []).getD v SCALE_96

def f2Ub_D180 (n v : ℕ) : ℕ := (f2UbD180.getD n []).getD v SCALE_96

private def lookup4 (tbl : List (ℕ × ℕ × ℕ × List ℕ)) (n a b d : ℕ) : ℕ :=
  match tbl.find? (fun e => e.1 == n && e.2.1 == a && e.2.2.1 == b) with
  | some e => e.2.2.2.getD d SCALE_96
  | none => SCALE_96

def jUb_D180 (n v1 v2 d : ℕ) : ℕ := lookup4 jUbD180 n v1 v2 d

def f3Ub_D180 (n v x d : ℕ) : ℕ := lookup4 f3UbD180 n v x d

/-! ### Fast pure-`List` fold equivalence for `KernelFold` -/

private def sumRangeN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, g => sumRangeN n g + g n

private theorem sum_range_eq_sumRangeN (n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range n, g i = sumRangeN n g := by
  induction n with
  | zero => simp [sumRangeN]
  | succ k ih => rw [Finset.sum_range_succ, ih, sumRangeN]

private theorem sum_range_eq_list (n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range n, g i = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih,
        List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem sum_Ico1_eq_list (n : ℕ) (g : ℕ → ℕ) :
    ∑ v ∈ Ico 1 (n + 1), g v = ((List.range n).map (fun i => g (i + 1))).sum := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1]
  exact sum_range_eq_list n (fun i => g (i + 1))

private theorem sum_range_sub_eq (n v : ℕ) (g : ℕ → ℕ) :
    (∑ x ∈ range (n + 1), if v + x ≤ n then g x else 0) =
      ((List.range (n + 1 - v)).map g).sum := by
  rw [← sum_range_eq_list, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [mem_filter, mem_range]; omega

private theorem sum_Ico1_sub_eq (n v : ℕ) (g : ℕ → ℕ) :
    (∑ x ∈ Ico 1 (n + 1), if v + x ≤ n then g x else 0) =
      ((List.range (n - v)).map (fun x0 => g (x0 + 1))).sum := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1]
  rw [← sum_range_eq_list, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [mem_filter, mem_range]; omega

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_mul_left {α : Type*} (c : ℕ) (l : List α) (g : α → ℕ) :
    c * (l.map g).sum = (l.map fun a => c * g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

private def addAt (len : ℕ) (a : List ℕ) (iv : ℕ × ℕ) : List ℕ :=
  if iv.1 < len then a.set iv.1 (a.getD iv.1 0 + iv.2) else a

private theorem foldl_len_inv {α : Type*} (len : ℕ) (xs : List α)
    (step : List ℕ → α → List ℕ)
    (hinv : ∀ a x, a.length = len → (step a x).length = len) :
    ∀ acc, acc.length = len → (xs.foldl step acc).length = len := by
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih => intro acc h; exact ih (step acc x) (hinv acc x h)

private theorem foldl_grid_inv {α : Type*} (len : ℕ) (xs : List α)
    (step : List ℕ → α → List ℕ) (Δ : α → ℕ → ℕ)
    (hinv : ∀ (a : List ℕ) (x : α), a.length = len →
      (step a x).length = len ∧ ∀ j < len, (step a x).getD j 0 = a.getD j 0 + Δ x j) :
    ∀ (acc : List ℕ), acc.length = len →
      (xs.foldl step acc).length = len ∧
        ∀ j < len, (xs.foldl step acc).getD j 0 = acc.getD j 0 + (xs.map (fun x => Δ x j)).sum := by
  induction xs with
  | nil => intro acc hacc; exact ⟨hacc, fun j _ => by simp⟩
  | cons x xs ih =>
      intro acc hacc
      obtain ⟨hl, hg⟩ := hinv acc x hacc
      obtain ⟨hl', hg'⟩ := ih (step acc x) hl
      refine ⟨hl', fun j hj => ?_⟩
      rw [List.foldl_cons, hg' j hj, hg j hj, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem step_addAt_inv {α : Type*} (len : ℕ) (g : α → ℕ × ℕ) :
    ∀ (a : List ℕ) (x : α), a.length = len →
      (addAt len a (g x)).length = len ∧
        ∀ j < len, (addAt len a (g x)).getD j 0 = a.getD j 0 + if (g x).1 = j then (g x).2 else 0 := by
  intro a x ha
  unfold addAt
  refine ⟨by split_ifs <;> simp [ha], fun j hj => ?_⟩
  have hja : j < a.length := ha.symm ▸ hj
  by_cases h1 : (g x).1 < len
  · have h1a : (g x).1 < a.length := ha.symm ▸ h1
    rw [if_pos h1]
    by_cases h2 : (g x).1 = j
    · subst h2; simp [h1a]
    · rw [if_neg h2, Nat.add_zero]
      simp [hja, List.getElem_set_ne h2]
  · rw [if_neg h1, if_neg (by omega), Nat.add_zero]

private def gridSJ (w : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).foldl (fun acc v0 =>
    let v := v0 + 1
    (List.range (n - v)).foldl (fun acc1 x0 =>
      let x := x0 + 1
      let val := cfg2 n v x * sumRangeN 5 (fun d => w d * jUb_D180 n v x d)
      let idx := (min v 8 - 1) * 8 + (min x 8 - 1)
      addAt 64 acc1 (idx, val)) acc)
    (List.replicate 64 0)

private theorem gridSJ_eq (w : ℕ → ℕ) (n p r : ℕ)
    (hp1 : 1 ≤ p) (hp8 : p ≤ 8) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    foldSJ w jUb_D180 n p r = (gridSJ w n).getD ((p - 1) * 8 + (r - 1)) 0 := by
  let j := (p - 1) * 8 + (r - 1)
  have hj : j < 64 := by omega
  have hinner : ∀ (a : List ℕ) (v0 : ℕ), a.length = 64 →
      ((List.range (n - (v0 + 1))).foldl (fun acc1 x0 =>
        let x := x0 + 1
        let val := cfg2 n (v0 + 1) x * sumRangeN 5 (fun d => w d * jUb_D180 n (v0 + 1) x d)
        let idx := (min (v0 + 1) 8 - 1) * 8 + (min x 8 - 1)
        addAt 64 acc1 (idx, val)) a).length = 64 ∧
      ∀ k < 64,
        ((List.range (n - (v0 + 1))).foldl (fun acc1 x0 =>
          let x := x0 + 1
          let val := cfg2 n (v0 + 1) x * sumRangeN 5 (fun d => w d * jUb_D180 n (v0 + 1) x d)
          let idx := (min (v0 + 1) 8 - 1) * 8 + (min x 8 - 1)
          addAt 64 acc1 (idx, val)) a).getD k 0 =
        a.getD k 0 + ((List.range (n - (v0 + 1))).map (fun x0 =>
          if (min (v0 + 1) 8 - 1) * 8 + (min (x0 + 1) 8 - 1) = k then
            cfg2 n (v0 + 1) (x0 + 1) * sumRangeN 5 (fun d => w d * jUb_D180 n (v0 + 1) (x0 + 1) d)
          else 0)).sum :=
    fun a v0 ha => foldl_grid_inv 64 _ _ _ (step_addAt_inv 64 _) a ha
  have houter := foldl_grid_inv 64 (List.range n) _ _ hinner (List.replicate 64 0) (List.length_replicate)
  have hg := houter.2 j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some,
    Nat.zero_add] at hg
  change foldSJ w jUb_D180 n p r = (gridSJ w n).getD j 0
  unfold gridSJ
  rw [List.getD_eq_getElem?_getD, hg]
  unfold foldSJ
  rw [sum_Ico1_eq_list]
  refine congrArg List.sum (List.map_congr_left fun v0 _ => ?_)
  have hsum := sum_Ico1_sub_eq n (v0 + 1) (fun x =>
    if min (v0 + 1) 8 = p ∧ min x 8 = r then
      cfg2 n (v0 + 1) x * ∑ d ∈ range 5, w d * jUb_D180 n (v0 + 1) x d
    else 0)
  have hite :
      (∑ x ∈ Ico 1 (n + 1), if (v0 + 1) + x ≤ n ∧ min (v0 + 1) 8 = p ∧ min x 8 = r then
        cfg2 n (v0 + 1) x * ∑ d ∈ range 5, w d * jUb_D180 n (v0 + 1) x d else 0) =
      ∑ x ∈ Ico 1 (n + 1), if (v0 + 1) + x ≤ n then
        if min (v0 + 1) 8 = p ∧ min x 8 = r then
          cfg2 n (v0 + 1) x * ∑ d ∈ range 5, w d * jUb_D180 n (v0 + 1) x d else 0
      else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : (v0 + 1) + x ≤ n <;> simp [h1]
  rw [hite, hsum]
  refine congrArg List.sum (List.map_congr_left fun x0 _ => ?_)
  have hidx : (min (v0 + 1) 8 - 1) * 8 + (min (x0 + 1) 8 - 1) = j ↔
      min (v0 + 1) 8 = p ∧ min (x0 + 1) 8 = r := by
    dsimp only [j]; omega
  simp only [hidx, sum_range_eq_sumRangeN]

private def gridM (n1 n2 : ℕ) : List ℕ :=
  (List.range n1).foldl (fun acc v10 =>
    let v1 := v10 + 1
    let c1 := cfg1 n1 v1 * fUb_D180 n1 v1
    (List.range n2).foldl (fun acc1 v20 =>
      let v2 := v20 + 1
      let idx := min (v1 + v2) 11 - 1
      addAt 11 acc1 (idx, 4 * (c1 * (cfg1 n2 v2 * fUb_D180 n2 v2)))) acc)
    (List.replicate 11 0)

private theorem gridM_eq (n1 n2 t : ℕ) (ht1 : 1 ≤ t) (ht11 : t ≤ 11) :
    foldM fUb_D180 n1 n2 t = (gridM n1 n2).getD (t - 1) 0 := by
  have ht : t - 1 < 11 := by omega
  have hinner : ∀ (a : List ℕ) (v10 : ℕ), a.length = 11 →
      ((List.range n2).foldl (fun acc1 v20 =>
        let v2 := v20 + 1
        let idx := min ((v10 + 1) + v2) 11 - 1
        addAt 11 acc1 (idx, 4 * (cfg1 n1 (v10 + 1) * fUb_D180 n1 (v10 + 1) *
          (cfg1 n2 v2 * fUb_D180 n2 v2)))) a).length = 11 ∧
      ∀ k < 11,
        ((List.range n2).foldl (fun acc1 v20 =>
          let v2 := v20 + 1
          let idx := min ((v10 + 1) + v2) 11 - 1
          addAt 11 acc1 (idx, 4 * (cfg1 n1 (v10 + 1) * fUb_D180 n1 (v10 + 1) *
            (cfg1 n2 v2 * fUb_D180 n2 v2)))) a).getD k 0 =
        a.getD k 0 + ((List.range n2).map (fun v20 =>
          if min ((v10 + 1) + (v20 + 1)) 11 - 1 = k then
            4 * ((cfg1 n1 (v10 + 1) * fUb_D180 n1 (v10 + 1)) *
              (cfg1 n2 (v20 + 1) * fUb_D180 n2 (v20 + 1)))
          else 0)).sum :=
    fun a v10 ha => foldl_grid_inv 11 _ _ _ (step_addAt_inv 11 _) a ha
  have houter := foldl_grid_inv 11 (List.range n1) _ _ hinner (List.replicate 11 0) (List.length_replicate)
  have hg := houter.2 (t - 1) ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos ht, Option.getD_some,
    Nat.zero_add] at hg
  unfold gridM
  rw [List.getD_eq_getElem?_getD, hg]
  unfold foldM
  rw [sum_Ico1_eq_list, sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun v10 _ => ?_)
  rw [sum_Ico1_eq_list, sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun v20 _ => ?_)
  have hidx : min ((v10 + 1) + (v20 + 1)) 11 - 1 = t - 1 ↔ min ((v10 + 1) + (v20 + 1)) 11 = t := by
    omega
  simp only [hidx]
  split_ifs <;> simp

private def addAtIf (len : ℕ) (c : Bool) (a : List ℕ) (iv : ℕ × ℕ) : List ℕ :=
  if c then addAt len a iv else a

private theorem step_addAtIf_inv {α : Type*} (len : ℕ) (cond : α → Bool) (g : α → ℕ × ℕ) :
    ∀ (a : List ℕ) (x : α), a.length = len →
      (addAtIf len (cond x) a (g x)).length = len ∧
        ∀ j < len, (addAtIf len (cond x) a (g x)).getD j 0 =
          a.getD j 0 + if cond x = true ∧ (g x).1 = j then (g x).2 else 0 := by
  intro a x ha
  unfold addAtIf
  by_cases hc : cond x = true
  · simp only [hc, ↓reduceIte, true_and]
    exact step_addAt_inv len g a x ha
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, false_and, Nat.add_zero]
    exact ⟨ha, fun _ _ => trivial⟩

private def rowF3 (n d : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun v0 =>
    let v := v0 + 1
    (List.range (n + 1 - v)).map fun x => (v, x, cfg2 n v x * f3Ub_D180 n v x d)

private def rowX (w : ℕ → ℕ) (n1 n2 p : ℕ) : List ℕ :=
  (List.range 5).foldl (fun acc d =>
    let wd := w d
    if wd == 0 then acc else
    let r1 := rowF3 n1 d
    let r2 := rowF3 n2 d
    r1.foldl (fun acc1 t1 =>
      let wa1 := wd * t1.2.2
      r2.foldl (fun acc2 t2 =>
        addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2 (min (t1.2.1 + t2.1) 8 - 1, wa1 * t2.2.2))
        acc1) acc)
    (List.replicate 8 0)

private theorem rowX_length (w : ℕ → ℕ) (n1 n2 p : ℕ) : (rowX w n1 n2 p).length = 8 := by
  refine foldl_len_inv 8 (List.range 5) _ (fun acc d ha => ?_) (List.replicate 8 0) List.length_replicate
  dsimp only
  split_ifs
  · exact ha
  · refine foldl_len_inv 8 (rowF3 n1 d) _ (fun acc1 t1 ha1 => ?_) acc ha
    refine foldl_len_inv 8 (rowF3 n2 d) _ (fun acc2 t2 ha2 => ?_) acc1 ha1
    exact (step_addAtIf_inv 8 (fun t2 => min (t1.1 + t2.2.1) 8 == p)
      (fun t2 => (min (t1.2.1 + t2.1) 8 - 1, w d * t1.2.2 * t2.2.2)) acc2 t2 ha2).1

private theorem rowX_eq (w : ℕ → ℕ) (n1 n2 p r : ℕ) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    foldX w f3Ub_D180 n1 n2 p r = (rowX w n1 n2 p).getD (r - 1) 0 := by
  have hr : r - 1 < 8 := by omega
  have hr2 : ∀ (wd : ℕ) (r2 : List (ℕ × ℕ × ℕ)) (a : List ℕ) (t1 : ℕ × ℕ × ℕ), a.length = 8 →
      (r2.foldl (fun acc2 t2 =>
        addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
          (min (t1.2.1 + t2.1) 8 - 1, (wd * t1.2.2) * t2.2.2)) a).length = 8 ∧
      ∀ k < 8,
        (r2.foldl (fun acc2 t2 =>
          addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
            (min (t1.2.1 + t2.1) 8 - 1, (wd * t1.2.2) * t2.2.2)) a).getD k 0 =
        a.getD k 0 + (r2.map (fun t2 =>
          if (min (t1.1 + t2.2.1) 8 == p) = true ∧ min (t1.2.1 + t2.1) 8 - 1 = k then
            (wd * t1.2.2) * t2.2.2 else 0)).sum :=
    fun wd r2 a t1 ha => foldl_grid_inv 8 r2 _ _
      (step_addAtIf_inv 8 (fun t2 => min (t1.1 + t2.2.1) 8 == p) _) a ha
  have hr1' : ∀ (wd : ℕ) (r1 r2 : List (ℕ × ℕ × ℕ)) (a : List ℕ), a.length = 8 →
      (r1.foldl (fun acc1 t1 =>
        r2.foldl (fun acc2 t2 =>
          addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
            (min (t1.2.1 + t2.1) 8 - 1, (wd * t1.2.2) * t2.2.2)) acc1) a).length = 8 ∧
      ∀ k < 8,
        (r1.foldl (fun acc1 t1 =>
          r2.foldl (fun acc2 t2 =>
            addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
              (min (t1.2.1 + t2.1) 8 - 1, (wd * t1.2.2) * t2.2.2)) acc1) a).getD k 0 =
        a.getD k 0 + (r1.map (fun t1 => (r2.map (fun t2 =>
          if (min (t1.1 + t2.2.1) 8 == p) = true ∧ min (t1.2.1 + t2.1) 8 - 1 = k then
            (wd * t1.2.2) * t2.2.2 else 0)).sum)).sum :=
    fun wd r1 r2 => foldl_grid_inv 8 r1 _ _ (hr2 wd r2)
  have hstep : ∀ (a : List ℕ) (d : ℕ), a.length = 8 →
      ((if w d == 0 then a else (rowF3 n1 d).foldl (fun acc1 t1 =>
        (rowF3 n2 d).foldl (fun acc2 t2 =>
          addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
            (min (t1.2.1 + t2.1) 8 - 1, (w d * t1.2.2) * t2.2.2)) acc1) a)).length = 8 ∧
      ∀ k < 8,
        ((if w d == 0 then a else (rowF3 n1 d).foldl (fun acc1 t1 =>
          (rowF3 n2 d).foldl (fun acc2 t2 =>
            addAtIf 8 (min (t1.1 + t2.2.1) 8 == p) acc2
              (min (t1.2.1 + t2.1) 8 - 1, (w d * t1.2.2) * t2.2.2)) acc1) a)).getD k 0 =
        a.getD k 0 + ((rowF3 n1 d).map (fun t1 => ((rowF3 n2 d).map (fun t2 =>
          if (min (t1.1 + t2.2.1) 8 == p) = true ∧ min (t1.2.1 + t2.1) 8 - 1 = k then
            (w d * t1.2.2) * t2.2.2 else 0)).sum)).sum := by
    intro a d ha
    by_cases hwd : w d = 0
    · have hbeq : (w d == 0) = true := beq_iff_eq.mpr hwd
      simp only [hbeq, ↓reduceIte, ha, true_and]
      intro k _
      simp [hwd]
    · have hbeq : (w d == 0) = false := beq_false_of_ne hwd
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hr1' (w d) (rowF3 n1 d) (rowF3 n2 d) a ha
  have houter := foldl_grid_inv 8 (List.range 5) _ _ hstep (List.replicate 8 0) List.length_replicate
  have hg := houter.2 (r - 1) hr
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hr, Option.getD_some,
    Nat.zero_add] at hg
  unfold rowX
  rw [List.getD_eq_getElem?_getD, hg]
  unfold foldX
  rw [sum_range_eq_list]
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  unfold rowF3
  rw [sum_map_flatMap]
  simp only [sum_map_flatMap]
  rw [sum_Ico1_eq_list, sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun v10 _ => ?_)
  have hsx1 := sum_range_sub_eq n1 (v10 + 1) (fun x1 =>
    ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
      if v2 + x2 ≤ n2 ∧ min ((v10 + 1) + x2) 8 = p ∧ min (x1 + v2) 8 = r then
        (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
          (cfg2 n2 v2 x2 * f3Ub_D180 n2 v2 x2 d)
      else 0)
  have hx1_ite :
      (∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        if (v10 + 1) + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min ((v10 + 1) + x2) 8 = p ∧ min (x1 + v2) 8 = r then
          (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
            (cfg2 n2 v2 x2 * f3Ub_D180 n2 v2 x2 d)
        else 0) =
      ∑ x1 ∈ range (n1 + 1), if (v10 + 1) + x1 ≤ n1 then
        ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if v2 + x2 ≤ n2 ∧ min ((v10 + 1) + x2) 8 = p ∧ min (x1 + v2) 8 = r then
            (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
              (cfg2 n2 v2 x2 * f3Ub_D180 n2 v2 x2 d)
          else 0
      else 0 := by
    refine Finset.sum_congr rfl fun x1 _ => ?_
    by_cases hx1 : (v10 + 1) + x1 ≤ n1 <;> simp [hx1]
  rw [hx1_ite, hsx1, sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x1 _ => ?_)
  simp only [Function.comp_apply]
  rw [sum_Ico1_eq_list, sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun v20 _ => ?_)
  have hsx2 := sum_range_sub_eq n2 (v20 + 1) (fun x2 =>
    if min ((v10 + 1) + x2) 8 = p ∧ min (x1 + (v20 + 1)) 8 = r then
      (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
        (cfg2 n2 (v20 + 1) x2 * f3Ub_D180 n2 (v20 + 1) x2 d)
    else 0)
  have hx2_ite :
      (∑ x2 ∈ range (n2 + 1),
        if (v20 + 1) + x2 ≤ n2 ∧ min ((v10 + 1) + x2) 8 = p ∧ min (x1 + (v20 + 1)) 8 = r then
          (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
            (cfg2 n2 (v20 + 1) x2 * f3Ub_D180 n2 (v20 + 1) x2 d)
        else 0) =
      ∑ x2 ∈ range (n2 + 1), if (v20 + 1) + x2 ≤ n2 then
        if min ((v10 + 1) + x2) 8 = p ∧ min (x1 + (v20 + 1)) 8 = r then
          (cfg2 n1 (v10 + 1) x1 * f3Ub_D180 n1 (v10 + 1) x1 d) *
            (cfg2 n2 (v20 + 1) x2 * f3Ub_D180 n2 (v20 + 1) x2 d)
        else 0
      else 0 := by
    refine Finset.sum_congr rfl fun x2 _ => ?_
    by_cases h2 : (v20 + 1) + x2 ≤ n2 <;> simp [h2]
  rw [hx2_ite, hsx2, sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x2 _ => ?_)
  simp only [Function.comp_apply]
  have hidx1 : (min (v10 + 1 + x2) 8 == p) = true ↔ min (v10 + 1 + x2) 8 = p := beq_iff_eq
  have hidx2 : min (x1 + (v20 + 1)) 8 - 1 = r - 1 ↔ min (x1 + (v20 + 1)) 8 = r := by omega
  simp only [hidx1, hidx2]
  split_ifs
  · ring
  · simp

private def chkS1_D180 : Bool :=
  (List.range' 1 7).all fun n =>
    (List.range' 1 n).all fun v =>
      cfg1 n v * fUb_D180 n v ≤ (tkD180_S1_1.getD n []).getD (v - 1) 0

private def chkS2_D180 : Bool :=
  (List.range' 1 10).all fun n =>
    (List.range' 1 n).all fun v =>
      4 * (cfg1 n v * f2Ub_D180 n v) ≤ (tkD180_S2_4.getD n []).getD (v - 1) 0

private def chkSJ_D180 (w : ℕ → ℕ) (tbl : List (List (List ℕ))) : Bool :=
  (List.range' 1 10).all fun n =>
    let g := gridSJ w n
    let row := tbl.getD n []
    (List.range' 1 8).all fun p =>
      let rp := row.getD (p - 1) []
      (List.range' 1 8).all fun r =>
        g.getD ((p - 1) * 8 + (r - 1)) 0 ≤ rp.getD (r - 1) 0

private def chkM_D180 : Bool :=
  (List.range' 1 7).all fun n1 =>
    (List.range' n1 (8 - n1)).all fun n2 =>
      let g := gridM n1 n2
      let row := (tkD180_M_tri.getD (n1 - 1) []).getD (n2 - n1) []
      (List.range' 1 11).all fun t =>
        g.getD (t - 1) 0 ≤ row.getD (t - 1) 0

private def listAllLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => decide (x ≤ y) && listAllLe xs ys

private theorem listAllLe_true : ∀ (xs ys : List ℕ),
    listAllLe xs ys = true → ∀ j < xs.length, xs.getD j 0 ≤ ys.getD j 0
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [listAllLe] at h
  | x :: xs, y :: ys, h, 0, _ => by
      simp only [listAllLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  | x :: xs, y :: ys, h, j + 1, hj => by
      simp only [listAllLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact listAllLe_true xs ys h.2 j (by simpa using hj)

private def padRow8 (row : List ℕ) : List ℕ :=
  (List.range 8).map fun r0 => row.getD r0 0

private theorem padRow8_length (row : List ℕ) : (padRow8 row).length = 8 := by simp [padRow8]

private theorem padRow8_getD (row : List ℕ) (r : ℕ) (hr : r < 8) :
    (padRow8 row).getD r 0 = row.getD r 0 := by
  simp [padRow8, List.getD_eq_getElem?_getD, hr]

private def chkX_D180 (w : ℕ → ℕ) (tbl : List (List (List (List ℕ)))) : Bool :=
  (List.range' 1 7).all fun n1 =>
    (List.range' n1 (8 - n1)).all fun n2 =>
      let mat := (tbl.getD (n1 - 1) []).getD (n2 - n1) []
      (List.range' 1 8).all fun p =>
        listAllLe (rowX w n1 n2 p) (padRow8 (mat.getD (p - 1) []))

private def chkXA_D180 (w : ℕ → ℕ) (tbl : List (List (List ℕ))) : Bool :=
  (List.range' 1 7).all fun n =>
    let mat := tbl.getD n []
    (List.range' 1 n).all fun p =>
      let rp := mat.getD (p - 1) []
      (List.range n).all fun r =>
        cfg2 n p r * sumRangeN 5 (fun d => w d * f3Ub_D180 n p r d) ≤ rp.getD r 0

private theorem chkS1_ok : chkS1_D180 = true := by decide +kernel
private theorem chkS2_ok : chkS2_D180 = true := by decide +kernel
private theorem chkSJts_ok : chkSJ_D180 wTs tkD180_SJts = true := by decide +kernel
private theorem chkSJtd_ok : chkSJ_D180 wTd tkD180_SJtd = true := by decide +kernel
private theorem chkM_ok : chkM_D180 = true := by decide +kernel
private theorem chkXts_ok : chkX_D180 wTs tkD180_Xts_tri = true := by decide +kernel
private theorem chkXtd_ok : chkX_D180 wTd tkD180_Xtd_tri = true := by decide +kernel
private theorem chkXAs_ok : chkXA_D180 wTs tkD180_XAs = true := by decide +kernel
private theorem chkXAd_ok : chkXA_D180 wTd tkD180_XAd = true := by decide +kernel

private theorem mem_range'_1 {s len x : ℕ} (hs : s ≤ x) (hx : x < s + len) :
    x ∈ List.range' s len :=
  List.mem_range'.2 ⟨x - s, by omega, by omega⟩

/-- **RHO-B2 obligation 2 for `9L5` D180 (`K96_v3443`)**: the Fable T1 kernels dominate the
folded `BgsRhoTables` tables (`kernelFold_D180`, verified by `decide`). -/
theorem kernelFold_D180 : KernelFold fUb_D180 f2Ub_D180 jUb_D180 f3Ub_D180 where
  hS1 n hn1 hn7 v hv1 hvn := by
    have h := List.all_eq_true.1 (List.all_eq_true.1 chkS1_ok n
      (mem_range'_1 hn1 (by omega))) v (mem_range'_1 hv1 (by omega))
    unfold kS1_1; exact_mod_cast of_decide_eq_true h
  hS2 n hn1 hn10 v hv1 hvn := by
    have h := List.all_eq_true.1 (List.all_eq_true.1 chkS2_ok n
      (mem_range'_1 hn1 (by omega))) v (mem_range'_1 hv1 (by omega))
    unfold kS2_4; exact_mod_cast of_decide_eq_true h
  hSJts n hn1 hn10 p hp1 hp8 r hr1 hr8 := by
    rw [gridSJ_eq wTs n p r hp1 hp8 hr1 hr8]
    have h1 := List.all_eq_true.1 chkSJts_ok n (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 p (mem_range'_1 hp1 (by omega))
    have h3 := List.all_eq_true.1 h2 r (mem_range'_1 hr1 (by omega))
    unfold kSJts; exact_mod_cast of_decide_eq_true h3
  hSJtd n hn1 hn10 p hp1 hp8 r hr1 hr8 := by
    rw [gridSJ_eq wTd n p r hp1 hp8 hr1 hr8]
    have h1 := List.all_eq_true.1 chkSJtd_ok n (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 p (mem_range'_1 hp1 (by omega))
    have h3 := List.all_eq_true.1 h2 r (mem_range'_1 hr1 (by omega))
    unfold kSJtd; exact_mod_cast of_decide_eq_true h3
  hM n1 hn1 hn17 n2 hn12 hn27 t ht1 ht11 := by
    rw [gridM_eq n1 n2 t ht1 ht11]
    have h1 := List.all_eq_true.1 chkM_ok n1 (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 n2 (mem_range'_1 hn12 (by omega))
    have h3 := List.all_eq_true.1 h2 t (mem_range'_1 ht1 (by omega))
    unfold kM_tri; exact_mod_cast of_decide_eq_true h3
  hXts n1 hn1 hn17 n2 hn12 hn27 p hp1 hp8 r hr1 hr8 := by
    rw [rowX_eq wTs n1 n2 p r hr1 hr8]
    have h1 := List.all_eq_true.1 chkXts_ok n1 (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 n2 (mem_range'_1 hn12 (by omega))
    have h3 := List.all_eq_true.1 h2 p (mem_range'_1 hp1 (by omega))
    have hj : r - 1 < (rowX wTs n1 n2 p).length := by rw [rowX_length]; omega
    have hcell := listAllLe_true _ _ h3 (r - 1) hj
    rw [padRow8_getD _ (r - 1) (by omega)] at hcell
    unfold kXts_tri; exact_mod_cast hcell
  hXtd n1 hn1 hn17 n2 hn12 hn27 p hp1 hp8 r hr1 hr8 := by
    rw [rowX_eq wTd n1 n2 p r hr1 hr8]
    have h1 := List.all_eq_true.1 chkXtd_ok n1 (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 n2 (mem_range'_1 hn12 (by omega))
    have h3 := List.all_eq_true.1 h2 p (mem_range'_1 hp1 (by omega))
    have hj : r - 1 < (rowX wTd n1 n2 p).length := by rw [rowX_length]; omega
    have hcell := listAllLe_true _ _ h3 (r - 1) hj
    rw [padRow8_getD _ (r - 1) (by omega)] at hcell
    unfold kXtd_tri; exact_mod_cast hcell
  hXAs n hn1 hn7 p hp1 hpn r hrn := by
    have h1 := List.all_eq_true.1 chkXAs_ok n (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 p (mem_range'_1 hp1 (by omega))
    have h3 := List.all_eq_true.1 h2 r (List.mem_range.2 hrn)
    have hnat : foldXA wTs f3Ub_D180 n p r = cfg2 n p r * sumRangeN 5 (fun d => wTs d * f3Ub_D180 n p r d) := by
      unfold foldXA; rw [sum_range_eq_sumRangeN]
    rw [hnat]
    unfold kXAs; exact_mod_cast of_decide_eq_true h3
  hXAd n hn1 hn7 p hp1 hpn r hrn := by
    have h1 := List.all_eq_true.1 chkXAd_ok n (mem_range'_1 hn1 (by omega))
    have h2 := List.all_eq_true.1 h1 p (mem_range'_1 hp1 (by omega))
    have h3 := List.all_eq_true.1 h2 r (List.mem_range.2 hrn)
    have hnat : foldXA wTd f3Ub_D180 n p r = cfg2 n p r * sumRangeN 5 (fun d => wTd d * f3Ub_D180 n p r d) := by
      unfold foldXA; rw [sum_range_eq_sumRangeN]
    rw [hnat]
    unfold kXAd; exact_mod_cast of_decide_eq_true h3

/-- D180 from canonical-leaf `TablesSound` for Fable T1's clamped tables. -/
theorem exactPairCover_le_D180 {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (hTS : TablesSound dig 96 fUb_D180 f2Ub_D180 jUb_D180 f3Ub_D180) (q : ℕ) :
    exactPairCover dig 16 q ≤ (pairNum q : ℝ) / (pairDen q : ℝ) :=
  exactPairCover_le_tkD180_tables dig fUb_D180 f2Ub_D180 jUb_D180 f3Ub_D180 hTS kernelFold_D180 q

end ConcreteTables

end ShrincsGolfCandidate.RhoB2
