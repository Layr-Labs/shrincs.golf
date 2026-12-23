import ShrincsGolfCandidate.Match.PairedGrossCenter
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. The three scalar prices reuse the
-- existing single-owner trial laws, including their order counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (RanksAt drawsAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

def singleE : Fin 256 ≃ RanksAt 0 where
  toFun := singleRank
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _)

theorem one_rate (r : ℕ) (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (g : Marks q → ℚ) :
    umean (Fin q → Atom) (fun v => rate rear s o a 0 v * g (nextAt r a 0 v)) =
      stage r rear (energy s rear) 0 o g a := by
  conv_rhs => rw [zero_stage, ← umean_equiv singleE, commute]
  refine umean_congr fun v => ?_
  rw [rate,mass,← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [show singleE z = singleRank z from rfl,one_rank]
  change (if middle rear (s,o) a ((0,z),v) then (1:ℚ) else 0) * g (nextAt r a 0 v) =
    (if middle rear (s,o) a ((0,z),v) then g (nextAt r a 0 v) else 0)
  split <;> simp

def oneCost (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :=
  umean (Pack q) fun v => ask rear s o a 0 v * g (takeAt rear a v 0)

theorem one_stage (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    oneCost rear s o a g =
      umean (Bits q) fun h =>
        let z := if rear then o else h
        stage 2 rear (energy s rear) 0 z (fun b => g (readAt rear z b)) a := by
  rw [oneCost, ← umean_equiv (openPick q), umean_prod]
  refine umean_congr fun h => ?_
  dsimp only
  rw [← one_rate]
  refine umean_congr fun v => ?_
  have E := read_take (r := 2) (by decide) rear o a 0 (openPick q (h,v))
  rw [← E]
  rfl

theorem one_front (s : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    oneCost false s o a g = drawsAt a (fun _ => 0) false (energy s false) 0
      (fun i p => g ⟨p 0,i⟩) := by
  rw [one_stage,← front_stage (n := 2) (by decide)]
  rfl

theorem one_rear (s : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    oneCost true s o a g = drawsAt a o true (energy s true) 0
      (fun _ p => g ⟨p 0,0⟩) := by
  rw [one_stage]
  refine Eq.trans ?_ (rear_stage 2 (by decide) a (energy s true) 0 o (fun p => g ⟨p 0,0⟩))
  exact umean_const (Bits q) (stage 2 true (energy s true) 0 o
    (fun t => g ⟨Live.population t 0,0⟩) a)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Residual transfers leave the direct
-- count unchanged. A round with no local rank test has the exact
-- binomial hit law, even above the trial-table cutoff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset Function
open Pair54.Row.Live (Pop)
open Pair54.Row.Live.High.Cache.Paired (freeQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem transfer_first (r : Fin 15) (hr : r.val < 14) (c : Fin 4) (f : ℕ → ℚ) :
    Live.transfer r c (fun p => f (p 0)) = (fun p => f (p 0)) := by
  funext p
  have H (j : Fin 4) : (Live.traffic r c j : ℚ) * f (Live.addClass p j 0) =
      (Live.traffic r c j : ℚ) * f (p 0) := by
    by_cases h : j = 0
    · subst j
      have E : Live.traffic r c 0 = 0 := by unfold Live.traffic; split_ifs <;> rfl
      rw [E, Nat.cast_zero, zero_mul, zero_mul]
    simp [Live.addClass,h]
  rw [Live.transfer]
  simp only [H,← sum_mul, ← Nat.cast_sum]
  change ((Live.load (Live.traffic r c) : ℚ) * f (p 0)) / _ = _
  rw [Live.traffic_load hr]
  push_cast
  field_simp

theorem propagate_first (r : Fin 15) (hr : r.val < 14) (p : Pop) (f : ℕ → ℚ) :
    Live.propagate r p (fun u => f (u 0)) = fun u => f (u 0) := by
  rw [Live.propagate, iterate_fixed (transfer_first r hr 2 f),
    iterate_fixed (transfer_first r hr 3 f)]

theorem average_first (p : Pop) (f : ℕ → ℚ) :
    Live.average (Live.High.hits 2) 8 (fun u => f (u 0)) p =
      (7*f (p 0) + f (p 0 + 1))/8 := by
  have E : Live.High.hits 2 0 = 1 ∧ Live.High.hits 2 1 = 0 ∧
      Live.High.hits 2 2 = 0 ∧ Live.High.hits 2 3 = 7 := by decide
  rw [Live.average,Fin.sum_univ_four]
  norm_num [E.1,E.2.1,E.2.2.1,E.2.2.2,Live.addClass,Nat.add_comm 1,show (3 : Fin 4) ≠ 0 by decide]
  <;> ring

theorem repeated_first (n : ℕ) (f : ℕ → ℚ) :
    (Live.average (Live.High.hits 2) 8)^[n] (fun u => f (u 0)) =
      fun p => bin n (fun j => f (p 0+j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    funext p
    rw [average_first p (fun z => bin n (fun j => f (z+j))),bin]
    rw [show (fun j => f (p 0+1+j)) = (fun j => f (p 0+(j+1))) from
      funext fun j => congrArg f (by omega)]

theorem free_first (p : Pop) (f : ℕ → ℚ) :
    freeQ (fun u => f (u 0)) p = bin (p 0 + p 1) f := by
  rw [freeQ, propagate_first 2 (by decide), repeated_first]
  simp

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Single-owner scalar rates at each
-- retained order count, reduced to the existing trial coefficients.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
  (frontProb rearProb oddQ evenQ front_bound rear_bound opposite binomial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {q : ℕ}

def rawRate (q : ℕ) (rear : Bool) (s : Fin 2) (j : ℕ) (p : Pop) (g : Prefix → ℚ) :=
  if rear then
    oddQ q (energy s false) 0 (fun u => g ⟨u 0,0⟩) j p
  else
    evenQ q (energy s false) 0 (fun i u => g ⟨u 0,i⟩) p

theorem one_le_raw (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) (hg : ∀ i, 0 ≤ g i) :
    oneCost rear s o a g ≤ rawRate q rear s (count8 o a) (population a) g := by
  cases rear
  · rw [one_front]
    exact front_bound a (fun _ => 0) _ (fun i p => hg ⟨p 0,i⟩) (order_range s false) (.inl rfl)
  · rw [one_rear, flip_energy]
    exact rear_bound (e := energy s false) (f := 0) a o (fun p => g ⟨p 0,0⟩) (fun p => hg ⟨p 0,0⟩) (order_range s false) (.inl rfl)

def cash (rear : Bool) (s : Fin 2) (x a b : ℕ) (g : Prefix → ℚ) :=
  let n := a+b
  let e := energy s false
  if a = 0 ∧ b < 8 then 0
  else if rear then
    if n ≤ 12 then ∑ i ∈ range (n+1), rearProb e 0 x (a-x) b i * g ⟨i,0⟩
    else bin n fun i => g ⟨i,0⟩
  else
    if n ≤ 12 then ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i),
      frontProb e 0 a b i j * g ⟨i+j,i⟩
    else bin n fun i => binomial (fun j => g ⟨i,j⟩) i 0

theorem raw_eq (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) :
    rawRate q rear s (count8 o a) (population a) g =
      cash rear s (count8 o a) (population a 0) (population a 1) g := by
  have E := Live.High.Cache.Paired.two_cards a o true
  have H : ¬count8 o a > population a 0 := by unfold count8; omega
  have N : ¬Live.load (population a) ≠ q := not_not.mpr (Live.population_load a)
  have E₁ (i : ℕ) := propagate_first 2 (by decide) (population a) (fun n => g ⟨n,i⟩)
  have E₂ := free_first (population a) (fun n => g ⟨n,0⟩)
  have E₃ := free_first (population a) (fun n => binomial (fun j => g ⟨n,j⟩) n 0)
  cases rear <;>
    simp only [rawRate,cash,oddQ,evenQ,Bool.false_eq_true,if_false,if_true,
      N,H,false_or,E₁,E₂,E₃]
    <;> rfl

theorem one_le_cash (rear : Bool) (s : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) (hg : ∀ i, 0 ≤ g i) :
    oneCost rear s o a g ≤
      cash rear s (count8 o a) (population a 0) (population a 1) g := by
  rw [← raw_eq]
  exact one_le_raw rear s o a g hg

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. At a common owner and leaf, take both
-- target ranks against one set of direct visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (RanksAt drawsAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

theorem two_rate (r : ℕ) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (g : Marks q → ℚ) :
    umean (Fin q → Atom) (fun v =>
      rate rear s o a 0 v * rate rear t o a 0 v * g (nextAt r a 0 v)) =
      stage r rear (energy s rear) (energy t rear) o g a := by
  conv_rhs => rw [zero_stage, ← umean_equiv (ranksPair t rear), commute]
  refine umean_congr fun v => ?_
  rw [rate, rate, ← mass_and, mass, ← umean_mul_right]
  refine umean_congr fun z => ?_
  rw [show ranksPair t rear z = doubleRank t rear z.1 z.2 from rfl, two_ranks, direct_max]
  by_cases hh : middle rear (s,o) a ((0,z.1),v) ∧ middle rear (t,o) a ((0,z.2),v)
  · rw [if_pos hh, one_mul]
    split
    · rfl
    · next hn => exact False.elim (hn hh)
  · rw [if_neg hh, zero_mul]
    split
    · next hp => exact False.elim (hh hp)
    · rfl

def twoCost (rear : Bool) (s t : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :=
  atLeaf rear s t o a a 0 fun k _ => g k

theorem two_stage (rear : Bool) (s t : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    twoCost rear s t o a g =
      umean (Bits q) fun h =>
        let z := if rear then o else h
        stage 2 rear (energy s rear) (energy t rear) z (fun b => g (readAt rear z b)) a := by
  rw [twoCost,atLeaf, ← umean_equiv (openPick q), umean_prod]
  refine umean_congr fun h => ?_
  dsimp only
  rw [← two_rate]
  refine umean_congr fun v => ?_
  have E := read_take (r := 2) (by decide) rear o a 0 (openPick q (h,v))
  rw [← E]
  rfl

theorem two_front (s t : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    twoCost false s t o a g = drawsAt a (fun _ => 0) false (energy s false) (energy t false)
      (fun i p => g ⟨p 0,i⟩) := by
  rw [two_stage,← front_stage (n := 2) (by decide)]
  rfl

theorem two_rear (s t : Fin 2) (o : Bits q) (a : Marks q) (g : Prefix → ℚ) :
    twoCost true s t o a g = drawsAt a o true (energy s true) (energy t true)
      (fun _ p => g ⟨p 0,0⟩) := by
  rw [two_stage]
  refine Eq.trans ?_ (rear_stage 2 (by decide) a (energy s true) (energy t true) o (fun p => g ⟨p 0,0⟩))
  exact umean_const (Bits q) (stage 2 true (energy s true) (energy t true) o
    (fun t => g ⟨Live.population t 0,0⟩) a)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Both ranks at a common leaf use
-- the same trial law, retaining each direct order bit.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
  (frontProb rearProb oddQ evenQ front_bound rear_bound opposite binomial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {q : ℕ}

def rawBoth (q : ℕ) (rear : Bool) (s t : Fin 2) (j : ℕ) (p : Pop) (g : Prefix → ℚ) :=
  if rear then
    oddQ q (energy s false) (energy t false) (fun u => g ⟨u 0,0⟩) j p
  else
    evenQ q (energy s false) (energy t false) (fun i u => g ⟨u 0,i⟩) p

theorem two_le_raw (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) (hg : ∀ i, 0 ≤ g i) :
    twoCost rear s t o a g ≤ rawBoth q rear s t (count8 o a) (population a) g := by
  cases rear
  · rw [two_front]
    exact front_bound a (fun _ => 0) _ (fun i p => hg ⟨p 0,i⟩) (order_range s false) (.inr (order_range t false))
  · rw [two_rear, flip_energy, flip_energy]
    exact rear_bound (e := energy s false) (f := energy t false) a o (fun p => g ⟨p 0,0⟩) (fun p => hg ⟨p 0,0⟩) (order_range s false) (.inr (order_range t false))

def cashBoth (rear : Bool) (s t : Fin 2) (x a b : ℕ) (g : Prefix → ℚ) :=
  let n := a+b
  let e := energy s false
  if a = 0 ∧ b < 8 then 0
  else if rear then
    if n ≤ 12 then ∑ i ∈ range (n+1), rearProb e (energy t false) x (a-x) b i * g ⟨i,0⟩
    else bin n fun i => g ⟨i,0⟩
  else
    if n ≤ 12 then ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i),
      frontProb e (energy t false) a b i j * g ⟨i+j,i⟩
    else bin n fun i => binomial (fun j => g ⟨i,j⟩) i 0

theorem rawBoth_eq (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) :
    rawBoth q rear s t (count8 o a) (population a) g =
      cashBoth rear s t (count8 o a) (population a 0) (population a 1) g := by
  have E := Live.High.Cache.Paired.two_cards a o true
  have H : ¬count8 o a > population a 0 := by unfold count8; omega
  have N : ¬Live.load (population a) ≠ q := not_not.mpr (Live.population_load a)
  have E₁ (i : ℕ) := propagate_first 2 (by decide) (population a) (fun n => g ⟨n,i⟩)
  have E₂ := free_first (population a) (fun n => g ⟨n,0⟩)
  have E₃ := free_first (population a) (fun n => binomial (fun j => g ⟨n,j⟩) n 0)
  cases rear <;>
    simp only [rawBoth,cashBoth,oddQ,evenQ,Bool.false_eq_true,if_false,if_true,
      N,H,false_or,E₁,E₂,E₃]
    <;> rfl

theorem two_le_cash (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (g : Prefix → ℚ) (hg : ∀ i, 0 ≤ g i) :
    twoCost rear s t o a g ≤
      cashBoth rear s t (count8 o a) (population a 0) (population a 1) g := by
  rw [← rawBoth_eq]
  exact two_le_raw rear s t o a g hg

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Group identical unequal-leaf charges.
-- A common owner also reuses the bounded one-leaf recurrence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q r : ℕ} {a b : Marks q} {d : Fin 4} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}

theorem reduce8 (f : Fin 8 → ℚ) (h : ∀ i, f (center 3 8 i i) = f i) :
    ∑ i, f i = f 0 + (f 1 + 2 * f 2 + 4 * f 4) := by
  have E : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
    simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
    rfl
  have E₃ : f 2 = f 3 := h 3
  have E₅ : f 4 = f 5 := h 5
  have E₆ : f 4 = f 6 := h 6
  have E₇ : f 4 = f 7 := h 7
  rw [E,← E₃,← E₅,← E₆,← E₇]
  ring

def differentPay (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (g : Prefix → Prefix → ℚ) :=
  atLeaf rear s t o a b 1 g +
    2 * atLeaf rear s t o a b 2 g + 4 * atLeaf rear s t o a b 4 g

theorem leaf_parts (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (f g : Prefix → Prefix → ℚ) :
    jointPay rear s t o a b (fun y => if y = 0 then f else g) =
      atLeaf rear s t o a b 0 f + differentPay rear s t o a b g := by
  let L (y : Fin 8) := atLeaf rear s t o a b y (if y = 0 then f else g)
  have E (y : Fin 8) : L (center 3 8 y y) = L y := by
    have H : center 3 8 y y = 0 ↔ y = 0 := by
      have A : centerE checks3 y 0 = 0 := (checks3 y).1
      exact ⟨fun h => (centerE checks3 y).injective (h.trans A.symm),
        fun h => by subst y; exact (checks3 0).1⟩
    simp only [L,H,leaf_center]
  exact reduce8 L E

def Shared.other (H : Shared q rear F same) (a b : Marks q) (k l : Prefix) :=
  passive H.left a k * passive H.right b l

theorem Shared.parts (H : Shared q rear F same) (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) :
    coupled r rear s t o F a b same ≤
      atLeaf rear s t o a b 0 (fun k _ => passive H.both a k) +
        differentPay rear s t o a b (H.other a b) := by
  refine le_trans (H.price hr s t o h hd) (le_of_eq ?_)
  rw [← leaf_parts]
  congr 1
  funext y k l
  by_cases e : y = 0 <;> simp only [fee,other,e,if_true,if_false]

theorem Shared.diagonal (H : Shared q rear F same) (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (pos : ∀ k, 0 ≤ passive H.both a k) :
    coupled r rear s t o F a a same ≤
      cashBoth rear s t (count8 o a) (population a 0) (population a 1) (passive H.both a) +
        differentPay rear s t o a a (H.other a a) := by
  have E : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
  exact le_trans (H.parts hr s t o E (by decide)) (add_le_add
    (two_le_cash rear s t o a _ pos) le_rfl)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Conditional on the two incoming direct
-- order counts, every arrangement of those bits has the same price.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (first_count)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {q : ℕ} {a b : Marks q} {d : Fin 4} {o z : Bits q}

abbrev Dye := Fin 4 × Fin 4 × Fin 2

def dye (o : Bits q) (a b : Marks q) (i : Fin q) : Dye :=
  (a i,b i,if a i = 0 ∨ b i = 0 then o i else 1)

theorem direct_count (o : Bits q) (a : Marks q) (x : ℚ) :
    (count8 o a : ℚ) * x =
      ∑ i, if a i = 0 ∧ o i = 0 then x else 0 := by
  rw [count8,first_count,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a i = 0 ∧ o i = 0 <;> simp [h]

theorem dye_sum (h : relation d a b) (o : Bits q) (f : Dye → ℚ) :
    ∑ i, f (dye o a b i) =
      (∑ i, f (a i,b i,1)) + (count8 o a : ℚ) * (f (0,d,0)-f (0,d,1)) +
        (count8 o b : ℚ) * (if d = 0 then 0 else f (d,0,0)-f (d,0,1)) := by
  rw [direct_count,direct_count, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  specialize h i
  unfold aligned at h
  have V : o i = 0 ∨ o i = 1 := by omega
  by_cases ha : a i = 0
  · have hb : b i = d := by omega
    by_cases hd : d = 0 <;> rcases V with e | e <;> simp [dye,ha,hb,e,hd]
  by_cases hb : b i = 0
  · have E : a i = d := by omega
    have hd : d ≠ 0 := by omega
    rcases V with e | e <;> simp [dye,hb,e,E,hd]
  simp [dye,ha,hb]

theorem dye_match (h : relation d a b) (ha : count8 o a = count8 z a)
    (hb : count8 o b = count8 z b) :
    ∃ p : Equiv.Perm (Fin q), ∀ i, dye z a b (p i) = dye o a b i := by
  let X := dye o a b
  let Y := dye z a b
  have length (u : Dye) :
      Fintype.card {i // X i = u} = Fintype.card {i // Y i = u} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
    apply Nat.cast_injective (R:=ℚ)
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    let f (z : Dye) : ℚ := if z = u then 1 else 0
    change ∑ i, f (dye o a b i) = ∑ i, f (dye z a b i)
    rw [dye_sum h,dye_sum h,ha,hb]
  let f (u : Dye) := Fintype.equivOfCardEq (length u)
  let p := (Equiv.sigmaFiberEquiv X).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv Y))
  exact ⟨p,fun i => (f (X i) ⟨i,rfl⟩).property⟩

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Average the retained visitor bits over
-- each count class without changing the paired rank experiment.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4} {o z : Bits q}

theorem ask_direct (h : ∀ i, a i = 0 → o i = z i)
    (s : Fin 2) (x : Fin 8) (v : Pack q) :
    ask true s o a x v = ask true s z a x v := by
  refine mass_congr fun t => ?_
  simp only [obs,if_true,middle,Paired.direct,shownAt]
  refine and_congr Iff.rfl (forall_congr' fun j =>
    forall_congr' fun _ => or_congr ?_ Iff.rfl)
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [h i hi]

theorem total_perm (p : Equiv.Perm (Fin q)) (P : Fin q → Prop) :
    total (fun i => P (p i)) = total P := by
  simp only [total, card_filter]
  exact Fintype.sum_equiv p _ _ fun i => rfl

theorem take_perm (p : Equiv.Perm (Fin q)) (h : ∀ i, a (p i) = a i)
    (x : Fin 8) (v : Pack q) :
    takeAt true a (fun i => v (p i)) x = takeAt true a v x := by
  have E := total_perm p (fun i => active a i ∧ whereAt v i = x)
  simp only [active,h] at E
  simp only [takeAt, taken, if_true]
  exact congrArg (fun n => Prefix.mk n 0) E

theorem ask_perm (p : Equiv.Perm (Fin q)) (h : ∀ i, a (p i) = a i)
    (s : Fin 2) (o : Bits q) (x : Fin 8) (v : Pack q) :
    ask true s (fun i => o (p i)) a x (fun i => v (p i)) = ask true s o a x v := by
  have E := rate_perm p true s o a x (marked v)
  simp only [h] at E
  exact E

theorem leaf_orders (h : relation d a b) (ha : count8 o a = count8 z a)
    (hb : count8 o b = count8 z b) (s t : Fin 2) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    atLeaf true s t o a b y g = atLeaf true s t z a b y g := by
  obtain ⟨p,hp⟩ := dye_match h ha hb
  have A (i) : a (p i) = a i := congrArg Prod.fst (hp i)
  have B (i) : b (p i) = b i := congrArg (fun x => x.2.1) (hp i)
  have E (i) (hi : a i = 0 ∨ b i = 0) : o i = z (p i) := by
    have H := congrArg (fun x => x.2.2) (hp i).symm
    simpa only [dye,A,B,hi,if_true] using H
  rw [atLeaf,atLeaf]
  conv_lhs => rw [mean_shift p]
  refine umean_congr fun v => ?_
  rw [take_perm p A,take_perm p B]
  rw [ask_direct (a := a) (z := fun i => z (p i)) (fun i hi => E i (Or.inl hi)),
    ask_direct (a := b) (z := fun i => z (p i)) (fun i hi => E i (Or.inr hi)),
    ask_perm p A,ask_perm p B]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Both rounds now have the same outer
-- expectation over independent fair bits. In the rear round
-- condition on the two known direct counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

def fixedOrder (rear : Bool) (s t : Fin 2) (z : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :=
  umean (Fin q → Atom) fun v =>
    rate rear s z a 0 v * rate rear t z b y v *
      g (takeAt rear a (openPick q (z,v)) 0) (takeAt rear b (openPick q (z,v)) y)

theorem rear_fixed (s t : Fin 2) (o : Bits q) (a b : Marks q)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    atLeaf true s t o a b y g = fixedOrder true s t o a b y g := by
  rw [atLeaf, ← umean_equiv (openPick q), umean_prod]
  exact umean_const (Bits q) (fixedOrder true s t o a b y g)

theorem front_fixed (s t : Fin 2) (o : Bits q) (a b : Marks q)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    atLeaf false s t o a b y g = umean (Bits q) fun z => fixedOrder false s t z a b y g := by
  rw [atLeaf, ← umean_equiv (openPick q), umean_prod]
  rfl

def orderClass (rear : Bool) (a b : Marks q) (o z : Bits q) :=
  rear = true → count8 o a = count8 z a ∧ count8 o b = count8 z b

theorem order_pos (rear : Bool) (a b : Marks q) (o : Bits q) :
    0 < mass (orderClass rear a b o) := by
  rw [mass,umean]
  refine div_pos (sum_pos' (fun i _ => ?_) ?_) (by positivity)
  · split <;> simp
  · exact ⟨o,mem_univ _,by simp [orderClass]⟩

theorem orders (h : relation d a b) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    mass (orderClass rear a b o) * atLeaf rear s t o a b y g =
      umean (Bits q) fun z =>
        if orderClass rear a b o z then fixedOrder rear s t z a b y g else 0 := by
  cases rear
  · simp only [mass,orderClass,Bool.false_eq_true,false_implies,if_true,umean_const,one_mul]
    exact front_fixed s t o a b y g
  rw [mass,← umean_mul_right]
  refine umean_congr fun z => ?_
  by_cases e : orderClass true a b o z
  · rw [if_pos e,if_pos e,one_mul, leaf_orders h (e rfl).1 (e rfl).2, rear_fixed]
  simp [e]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Only unresolved levels require digit
-- comparisons. Rank costs on disjoint visitor sets factor exactly.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def alive (a : Marks q) (x : Branches L) (w : Fin q → Branches L) :=
  (∃ i, a i = 0) ∨ ∃ i, a i ≤ 1 ∧ (w i).val = x.val

def resolved (a : Marks q) (x : Branches L) (w : Fin q → Branches L) (j : ℕ) :=
  (∃ i, a i = 0 ∧ agr L j x.val (w i).val ∧ ¬agr L (j+1) x.val (w i).val) ∨
  ∀ y < 2 ^ L, agr L j x.val y → ¬agr L (j+1) x.val y →
    ∃ i, a i ≤ 1 ∧ (w i).val = y

def demand (a : Marks q) (x : Branches L) (w : Fin q → Branches L) :=
  (range L).filter fun j => ¬resolved a x w j

def watches (a : Marks q) (x : Branches L) (w : Fin q → Branches L) (i : Fin q) :=
  a i = 0 ∧ ∃ j ∈ demand a x w, agr L j x.val (w i).val

def lacks (a : Marks q) (x : Branches L) (w : Fin q → Branches L)
    (d : WordFn) (v : Fin q → WordFn) (j : ℕ) :=
  ∀ i, a i = 0 → agr L j x.val (w i).val → v i j < d j

theorem needs (a : Marks q) (x : Branches L) (w : Fin q → Branches L)
    (d : WordFn) (v : Fin q → WordFn) :
    localAt L a x.val (fun i => (w i).val) d v ↔
      alive a x w ∧ ∀ j ∈ demand a x w, ¬lacks a x w d v j := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h j hj no
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    rcases h j (mem_range.mp hj) with ⟨i,hi,he,ht|ht⟩|h
    · exact hr (Or.inl ⟨i,hi,he,ht⟩)
    · exact (no i hi he).not_ge ht
    · exact hr (Or.inr h)
  · intro h j hj
    by_cases hr : resolved a x w j
    · rcases hr with ⟨i,hi,he,ht⟩|hr
      · exact Or.inl ⟨i,hi,he,Or.inl ht⟩
      · exact Or.inr hr
    left
    by_contra hn
    refine h j (mem_filter.mpr ⟨mem_range.mpr hj,hr⟩) ?_
    intro i hi he
    exact lt_of_not_ge fun ht => hn ⟨i,hi,he,Or.inr ht⟩

theorem pay_uses (t : A → WordFn) (v : Fin q → B → WordFn) (a : Marks q)
    (x : Branches L) (w : Fin q → Branches L) :
    uses (watches a x w) (pay L t v a x w) := by
  intro u z he
  refine mass_congr fun p => ?_
  rw [needs, needs]
  refine and_congr Iff.rfl (forall_congr' fun j =>
    forall_congr' fun hj => not_congr ?_)
  unfold lacks
  refine forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun heq => ?_
  dsimp only
  rw [he i ⟨hi,j,hj,heq⟩]

theorem joint_disjoint [Nonempty B] (t : A → WordFn) (r : C → WordFn)
    (v u : Fin q → B → WordFn) (a b : Marks q) (x y : Branches L)
    (w : Fin q → Branches L) (h : ∀ i, watches a x w i → ¬watches b y w i) :
    joint (pay L t v a x w) (pay L r u b y w) =
      umean (Fin q → B) (pay L t v a x w) * umean (Fin q → B) (pay L r u b y w) :=
  independent h (pay_uses t v a x w) (pay_uses r u b y w)

theorem joint_separate [Nonempty B] (t : A → WordFn) (r : C → WordFn)
    (v u : Fin q → B → WordFn) {a b : Marks q} (x y : Branches L)
    (w : Fin q → Branches L) {d : Fin 4} (h : relation d a b) (hd : d ≠ 0) :
    joint (pay L t v a x w) (pay L r u b y w) =
      umean (Fin q → B) (pay L t v a x w) * umean (Fin q → B) (pay L r u b y w) :=
  joint_disjoint t r v u a b x y w fun i hi hi' => separate h hd i hi.1 hi'.1

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Exact joint digit law by inclusion and
-- exclusion only on unresolved coordinates. Each term is an ordinary
-- product, even when both targets use the same direct visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem mass_all : ∀ {n : ℕ} (p : Fin n → A → Prop),
    mass (fun z : Fin n → A => ∀ i, p i (z i)) = ∏ i, mass (p i)
  | 0, p => by simp [mass, umean_const]
  | n+1, p => by
    rw [← mass_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fin.prod_univ_succ,
      ← mass_all (fun i : Fin n => p i.succ)]
    refine Eq.trans ?_ (mass_and (p 0) (fun z : Fin n → A => ∀ i, p i.succ (z i)))
    refine mass_congr fun z => ?_
    simp only [Fin.forall_fin_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
      Fin.cons_succ]

def under (a : Marks q) (x : Branches L) (w : Fin q → Branches L)
    (d : WordFn) (T : Finset ℕ) (i : Fin q) (f : WordFn) : Prop :=
  ∀ j ∈ T, a i = 0 → agr L j x.val (w i).val → f j < d j

theorem signed_both (S T : Finset ℕ) (p r : ℕ → Prop) :
    Live.signedSum S (fun X => Live.signedSum T fun Y =>
      if (∀ i ∈ X, p i) ∧ (∀ j ∈ Y, r j) then 1 else 0) =
    if (∀ i ∈ S, ¬p i) ∧ (∀ j ∈ T, ¬r j) then 1 else 0 := by
  have E (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
      (if P ∧ Q then (1:ℚ) else 0) = if Q then (if P then 1 else 0) else 0 := by
    by_cases h : Q <;> simp [h]
  simp_rw [E, Live.signed_all T r]
  by_cases h : ∀ j ∈ T, ¬r j
  · simp only [if_pos h]
    exact Live.signed_all S p 1
  · simp [h,Live.signedSum]

theorem signed_mass (S T : Finset ℕ) (p r : A → ℕ → Prop) :
    mass (fun z => (∀ i ∈ S, ¬p z i) ∧ (∀ j ∈ T, ¬r z j)) =
      Live.signedSum S (fun X => Live.signedSum T fun Y =>
        mass (fun z => (∀ i ∈ X, p z i) ∧ (∀ j ∈ Y, r z j))) := by
  unfold mass
  simp only [← Live.signed_mean]
  refine umean_congr fun z => ?_
  refine Eq.trans ?_ ((signed_both S T (p z) (r z)).symm.trans ?_)
  · split_ifs <;> rfl
  · refine congrArg (Live.signedSum S) (funext fun X => ?_)
    refine congrArg (Live.signedSum T) (funext fun Y => ?_)
    split_ifs <;> rfl

def rankPair (a b : Marks q) (x y : Branches L) (w : Fin q → Branches L)
    (d e : WordFn) (v u : Fin q → B → WordFn) :=
  Live.signedSum (demand a x w) fun X => Live.signedSum (demand b y w) fun Y =>
    ∏ i, mass fun z => under a x w d X i (v i z) ∧ under b y w e Y i (u i z)

theorem under_all (a : Marks q) (x : Branches L) (w : Fin q → Branches L)
    (d : WordFn) (v : Fin q → WordFn) (X : Finset ℕ) :
    (∀ j ∈ X, lacks a x w d v j) ↔ ∀ i, under a x w d X i (v i) :=
  ⟨fun h i j hj => h j hj i, fun h j hj i => h i j hj⟩

theorem digit_mass (a b : Marks q) (x y : Branches L) (w : Fin q → Branches L)
    (d e : WordFn) (v u : Fin q → B → WordFn) :
    mass (fun z : Fin q → B =>
      localAt L a x.val (fun i => (w i).val) d (fun i => v i (z i)) ∧
      localAt L b y.val (fun i => (w i).val) e (fun i => u i (z i))) =
      if alive a x w ∧ alive b y w then rankPair a b x y w d e v u else 0 := by
  by_cases h : alive a x w ∧ alive b y w
  · rw [if_pos h]
    simp only [needs,h.1,h.2,true_and]
    rw [signed_mass]
    simp only [rankPair, under_all, forall_and, ← mass_all]
  rw [if_neg h]
  have E (z : Fin q → B) :
      ¬ (localAt L a x.val (fun i => (w i).val) d (fun i => v i (z i)) ∧
         localAt L b y.val (fun i => (w i).val) e (fun i => u i (z i))) := by
    rw [needs, needs]
    exact fun hh => h ⟨hh.1.1,hh.2.1⟩
  simp only [mass, if_neg (E _), umean]
  simp

theorem joint_digits (a b : Marks q) (x y : Branches L) (w : Fin q → Branches L)
    (t : A → WordFn) (r : C → WordFn) (v u : Fin q → B → WordFn) :
    joint (pay L t v a x w) (pay L r u b y w) =
      umean (A × C) fun p =>
        if alive a x w ∧ alive b y w then rankPair a b x y w (t p.1) (r p.2) v u else 0 := by
  simp only [joint,pay,← mass_and]
  unfold mass
  rw [commute]
  exact umean_congr fun p => digit_mass a b x y w (t p.1) (r p.2) v u

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. First fix the active visitors' leaves.
-- Each visitor bit can count for neither, one or both targets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (first_count)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

abbrev Spots (q : ℕ) := Fin q → Fin 8

def hit (a : Marks q) (w : Spots q) (x : Fin 8) (i : Fin q) := active a i ∧ w i = x

def mark (rear : Bool) (a : Marks q) (w : Spots q) (x : Fin 8) (i : Fin q) :=
  if rear then a i = 0 else hit a w x i

def zeroBits (P : Fin q → Prop) (z : Bits q) := total fun i => P i ∧ z i = 0

def tagAt (rear : Bool) (a : Marks q) (w : Spots q) (x : Fin 8) (z : Bits q) : Prefix :=
  ⟨total (hit a w x), if rear then 0 else zeroBits (mark rear a w x) z⟩

theorem mark_count (a : Marks q) (w : Spots q) (x : Fin 8) (z : Bits q) :
    count8 z a = zeroBits (mark true a w x) z := by
  rw [count8,first_count,← card_filter,← total_filter]
  exact total_congr fun i => by simp [mark]

theorem tag_take (rear : Bool) (a : Marks q) (w : Spots q) (x : Fin 8)
    (z : Bits q) (v : Fin q → Fin 256) :
    takeAt rear a (openPick q (z,openAtom q (w,v))) x = tagAt rear a w x z := by
  cases rear <;> rfl

def orderFee (rear : Bool) (x y m n : ℕ) (g : Prefix → Prefix → ℚ) (i j : ℕ) :=
  if rear then if x = i ∧ y = j then g ⟨m,0⟩ ⟨n,0⟩ else 0
  else g ⟨m,i⟩ ⟨n,j⟩

def markedFee (rear : Bool) (a b : Marks q) (o : Bits q)
    (w : Spots q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :=
  orderFee rear (count8 o a) (count8 o b) (total (hit a w 0)) (total (hit b w y)) g

theorem marked_eq (rear : Bool) (a b : Marks q) (o z : Bits q) (w : Spots q)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    (if orderClass rear a b o z then g (tagAt rear a w 0 z) (tagAt rear b w y z) else 0) =
      markedFee rear a b o w y g
        (zeroBits (mark rear a w 0) z) (zeroBits (mark rear b w y) z) := by
  cases rear
  · simp [markedFee,orderFee,orderClass,tagAt]
  simp only [markedFee,orderFee,orderClass,tagAt,if_true,true_implies,← mark_count]

def quote (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) (w : Spots q) (z : Bits q) :=
  joint (mid rear s z a 0 w) (mid rear t z b y w) *
    markedFee rear a b o w y g
      (zeroBits (mark rear a w 0) z) (zeroBits (mark rear b w y) z)

theorem quote_eq (rear : Bool) (s t : Fin 2) (o z : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    (if orderClass rear a b o z then fixedOrder rear s t z a b y g else 0) =
      umean (Spots q) (fun w => quote rear s t o a b y g w z) := by
  simp only [quote,← marked_eq]
  by_cases h : orderClass rear a b o z
  · rw [if_pos h, fixedOrder, ← umean_equiv (openAtom q), umean_prod]
    refine umean_congr fun w => ?_
    rw [if_pos h, joint, ← umean_mul_right]
    refine umean_congr fun v => ?_
    rw [tag_take,tag_take,show openAtom q (w,v) = fun i => (w i,v i) from rfl,rate_eq,rate_eq]
  simp only [if_neg h,mul_zero,umean_const]

theorem leaf_marked (h : relation d a b) (rear : Bool) (s t : Fin 2) (o : Bits q)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    mass (orderClass rear a b o) * atLeaf rear s t o a b y g =
      umean (Spots q) fun w => umean (Bits q) (quote rear s t o a b y g w) := by
  rw [orders h]
  simp_rw [quote_eq]
  exact commute _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Simultaneously integrate each visitor's
-- order bit, rank mass and contribution to both retained counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

abbrev Bonus := ℕ → ℕ → ℚ

structure Coin where
  left : ℕ
  right : ℕ
  weight : Fin 2 → ℚ

def Coin.act (c : Coin) (g : Bonus) (i j : ℕ) :=
  (c.weight 0 * g (i+c.left) (j+c.right) + c.weight 1 * g i j) / 2

def drawCoins (cs : List Coin) (g : Bonus) := cs.foldr Coin.act g

theorem Coin.commute (c d : Coin) (g : Bonus) :
    c.act (d.act g) = d.act (c.act g) := by
  funext i j
  simp only [act, add_right_comm i c.left d.left, add_right_comm j c.right d.right]
  ring

theorem coins_perm {cs ds : List Coin} (h : cs.Perm ds) (g : Bonus) :
    drawCoins cs g = drawCoins ds g := by
  induction h with
  | nil => rfl
  | cons c _ ih => exact congrArg c.act ih
  | swap c d cs => exact d.commute c _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def coinAt (P Q : Fin q → Prop) (w : Fin q → Fin 2 → ℚ) (i : Fin q) : Coin :=
  ⟨if P i then 1 else 0, if Q i then 1 else 0,w i⟩

def spread (P Q : Fin q → Prop) (w : Fin q → Fin 2 → ℚ) (g : Bonus) (i j : ℕ) :=
  umean (Bits q) fun z =>
    (∏ k, w k (z k)) * g (i + zeroBits P z) (j + zeroBits Q z)

theorem zeroBits_head (P : Fin (q+1) → Prop) (i : ℕ) (u : Fin 2) (z : Bits q) :
    i + zeroBits P (Fin.cons u z) =
      (i + if P 0 ∧ u = 0 then 1 else 0) + zeroBits (fun k => P k.succ) z := by
  rw [zeroBits,total_head]
  simp only [Fin.cons_zero, Fin.cons_succ,zeroBits]
  omega

theorem spread_succ (P Q : Fin (q+1) → Prop) (w : Fin (q+1) → Fin 2 → ℚ)
    (g : Bonus) :
    spread P Q w g = (coinAt P Q w 0).act (spread
      (fun i => P i.succ) (fun i => Q i.succ) (fun i => w i.succ) g) := by
  funext i j
  have E (w : Fin 2 → ℚ) : umean (Fin 2) w = (w 0+w 1)/2 := by
    rw [umean,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat]
  rw [spread,← umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => Fin 2)),
    umean_prod, E, Coin.act]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, zeroBits_head, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, and_true, and_false, if_false, Nat.add_zero, coinAt,
    mul_assoc,umean_mul_left, show (1:Fin 2) ≠ 0 by decide]
  rfl

theorem spread_eq :
    ∀ {q : ℕ} (P Q : Fin q → Prop) (w : Fin q → Fin 2 → ℚ)
      (g : Bonus), spread P Q w g = drawCoins (List.ofFn (coinAt P Q w)) g
  | 0,P,Q,w,g => by
    funext i j
    simp [drawCoins,spread,zeroBits,total,umean_const]
  | q+1,P,Q,w,g => by
    rw [spread_succ,spread_eq,List.ofFn_succ]
    rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The two unresolved rank masks give a
-- product of visitor weights at each fixed pair of target ranks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

theorem signed_right (S : Finset ℕ) (f : Finset ℕ → ℚ) (c : ℚ) :
    Live.signedSum S f * c = Live.signedSum S (fun x => f x * c) := by
  simp only [Live.signedSum,sum_mul,mul_assoc]

def letterWeight (rear : Bool) (a b : Marks q) (w : Spots q) (y : Fin 8)
    (u v : WordFn) (X Y : Finset ℕ) (i : Fin q) (z : Fin 2) :=
  mass fun r : Fin 256 =>
    under (L := 3) a 0 w u X i (digitAt (energy z rear) r) ∧
    under (L := 3) b y w v Y i (digitAt (energy z rear) r)

def letterCoins (rear : Bool) (a b : Marks q) (w : Spots q) (y : Fin 8)
    (u v : WordFn) (X Y : Finset ℕ) :=
  List.ofFn (coinAt (mark rear a w 0) (mark rear b w y)
    (letterWeight rear a b w y u v X Y))

def markedRank (rear : Bool) (a b : Marks q) (w : Spots q)
    (y : Fin 8) (u v : WordFn) (g : Bonus) :=
  Live.signedSum (demand (L := 3) a 0 w) fun X => Live.signedSum (demand (L := 3) b y w) fun Y =>
    drawCoins (letterCoins rear a b w y u v X Y) g 0 0

theorem marked_rank_eq (rear : Bool) (a b : Marks q) (w : Spots q)
    (y : Fin 8) (u v : WordFn) (g : Bonus) :
    (umean (Bits q) fun z =>
      rankPair (L := 3) a b 0 y w u v
        (fun i => digitAt (energy (z i) rear)) (fun i => digitAt (energy (z i) rear)) *
          g (zeroBits (mark rear a w 0) z) (zeroBits (mark rear b w y) z)) =
      markedRank rear a b w y u v g := by
  simp only [rankPair, signed_right, Live.signed_mean, markedRank, letterCoins, ← spread_eq]
  simp only [spread,Nat.zero_add,letterWeight]

def ready (a b : Marks q) (w : Spots q) (y : Fin 8) :=
  alive (L := 3) a 0 w ∧ alive (L := 3) b y w

def paidRank (rear : Bool) (s t : Fin 2) (a b : Marks q) (w : Spots q)
    (y : Fin 8) (g : Bonus) :=
  if ready a b w y then umean (Fin 256 × Fin 256) fun r =>
    markedRank rear a b w y (digitAt (energy s rear) r.1) (digitAt (energy t rear) r.2) g
  else 0

theorem quote_rank (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (y : Fin 8) (g : Prefix → Prefix → ℚ) (w : Spots q) :
    umean (Bits q) (quote rear s t o a b y g w) =
      paidRank rear s t a b w y (markedFee rear a b o w y g) := by
  unfold quote
  by_cases h : ready a b w y
  · rw [paidRank,if_pos h]
    unfold ready at h
    simp only [mid,joint_digits,if_pos h,← umean_mul_right]
    rw [commute]
    refine umean_congr fun r => ?_
    exact marked_rank_eq rear a b w y (digitAt (energy s rear) r.1) (digitAt (energy t rear) r.2) (markedFee rear a b o w y g)
  rw [paidRank,if_neg h]
  unfold ready at h
  simp only [mid,joint_digits,if_neg h,umean_const,zero_mul]

theorem leaf_rank {a b : Marks q} {d : Fin 4} (h : relation d a b)
    (rear : Bool) (s t : Fin 2) (o : Bits q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    mass (orderClass rear a b o) * atLeaf rear s t o a b y g =
      umean (Spots q) fun w => paidRank rear s t a b w y (markedFee rear a b o w y g) := by
  rw [leaf_marked h]
  exact umean_congr fun w => quote_rank _ _ _ _ _ _ _ _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Delete inactive visitors and keep the
-- two current class labels and the leaf for every other visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {A : Type}

def gather (P : Fin q → Prop) (f : Fin q → A) :=
  (List.ofFn fun i => if P i then some (f i) else none).filterMap id

theorem gather_head (P : Fin (q+1) → Prop) (f : Fin (q+1) → A) :
    gather P f =
      let tail := gather (fun i : Fin q => P i.succ) (fun i => f i.succ)
      if P 0 then f 0 :: tail else tail := by
  by_cases h : P 0 <;> simp only [gather,List.ofFn_succ,List.filterMap_cons,h,
    if_true,if_false,id_eq]

theorem gather_exists (P : Fin q → Prop) (f : Fin q → A) (Q : A → Prop) :
    (∃ x ∈ gather P f, Q x) ↔ ∃ i, P i ∧ Q (f i) := by
  induction q with
  | zero => simp [gather]
  | succ q ih =>
    have E (x : A) (l : List A) : (∃ y ∈ x :: l, Q y) ↔ Q x ∨ (∃ y ∈ l, Q y) := by simp
    rw [gather_head, Fin.exists_fin_succ]
    by_cases h : P 0 <;> simp only [h, if_true, if_false, E,
      true_and, false_and, false_or, ih]

def tally (P : A → Prop) : List A → ℕ
  | [] => 0
  | x::xs => tally P xs + if P x then 1 else 0

theorem gather_tally (P : Fin q → Prop) (f : Fin q → A) (Q : A → Prop) :
    tally Q (gather P f) = total fun i => P i ∧ Q (f i) := by
  induction q with
  | zero => simp [gather,tally,total]
  | succ q ih =>
    rw [gather_head,total_head]
    by_cases h : P 0 <;> simp only [h, if_true, if_false, tally,
      true_and, false_and, Nat.add_zero, ih]

theorem gather_coins (P : Fin q → Prop) (f : Fin q → A) (c : A → Coin)
    (w : Fin q → Coin) (g : Bonus)
    (same : ∀ i, P i → w i = c (f i))
    (skip : ∀ i, ¬ P i → ∀ t, (w i).act t = t) :
    drawCoins (List.ofFn w) g = drawCoins ((gather P f).map c) g := by
  induction q with
  | zero => simp [gather]
  | succ q ih =>
    have E := ih (fun i => P i.succ) (fun i => f i.succ) (fun i => w i.succ)
      (fun i => same _) (fun i => skip _)
    rw [List.ofFn_succ,gather_head]
    change (w 0).act (drawCoins _ g) = _
    rw [E]
    by_cases h : P 0
    · simp only [if_pos h,List.map_cons,same 0 h]
      rfl
    simp only [if_neg h,skip 0 h]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. The exposed sibling tests and the rank
-- masks depend only on the active visitor list.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ}

abbrev Guest := Fin 4 × Fin 4 × Fin 8

def visitors (a b : Marks q) (w : Spots q) := fun i => (a i,b i,w i)

def board (a b : Marks q) (w : Spots q) := gather (active a) (visitors a b w)

def seat (side : Bool) (x : Guest) := if side then x.2.1 else x.1

def address (x : Guest) := x.2.2

def visible (side : Bool) (x : Fin 8) (l : List Guest) :=
  (∃ h ∈ l, seat side h = 0) ∨ ∃ h ∈ l, address h = x

def complete (side : Bool) (x : Fin 8) (l : List Guest) (j : ℕ) :=
  (∃ h ∈ l, seat side h = 0 ∧ agr 3 j x.val (address h).val ∧
    ¬agr 3 (j+1) x.val (address h).val) ∨
    ∀ y < 8, agr 3 j x.val y → ¬agr 3 (j+1) x.val y → ∃ h ∈ l, (address h).val = y

def missing (side : Bool) (x : Fin 8) (l : List Guest) :=
  (range 3).filter fun j => ¬complete side x l j

variable {a b k : Marks q} {w : Spots q} {side : Bool}

theorem visible_eq (h : active a = active k)
    (e : ∀ i, seat side (visitors a b w i) = k i) (x : Fin 8) :
    visible side x (board a b w) ↔ alive (L := 3) k x w := by
  simp only [visible,board,gather_exists,h,e,alive,Fin.val_inj]
  refine or_congr ?_ Iff.rfl
  exact exists_congr fun i => and_iff_right_of_imp fun hi => by unfold active; omega

theorem complete_eq (h : active a = active k)
    (e : ∀ i, seat side (visitors a b w i) = k i) (x : Fin 8) (j : ℕ) :
    complete side x (board a b w) j ↔ resolved (L := 3) k x w j := by
  simp only [complete,board,gather_exists,h,e,resolved]
  refine or_congr ?_ Iff.rfl
  exact exists_congr fun i => and_iff_right_of_imp fun hi => by
    unfold active
    exact hi.1.symm ▸ (by decide : (0 : Fin 4) ≤ 1)

theorem missing_eq (h : active a = active k)
    (e : ∀ i, seat side (visitors a b w i) = k i) (x : Fin 8) :
    missing side x (board a b w) = demand (L := 3) k x w := by
  ext j
  simp only [missing,demand,mem_filter,complete_eq h e]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Inactive visitors contribute unit weight
-- and cannot affect either counter. Their coins can be deleted.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q}

def guestMark (rear side : Bool) (x : Fin 8) (h : Guest) :=
  if rear then seat side h = 0 else address h = x

def guestUnder (side : Bool) (x : Fin 8) (u : WordFn) (X : Finset ℕ)
    (h : Guest) (v : WordFn) :=
  ∀ j ∈ X, seat side h = 0 → agr 3 j x.val (address h).val → v j < u j

def guestCoin (rear : Bool) (y : Fin 8) (u v : WordFn) (X Y : Finset ℕ)
    (h : Guest) : Coin :=
  ⟨if guestMark rear false 0 h then 1 else 0,
    if guestMark rear true y h then 1 else 0,
    fun z => mass fun r : Fin 256 =>
      guestUnder false 0 u X h (digitAt (energy z rear) r) ∧
      guestUnder true y v Y h (digitAt (energy z rear) r)⟩

def rowCoin (rear : Bool) (a b : Marks q) (w : Spots q) (y : Fin 8)
    (u v : WordFn) (X Y : Finset ℕ) :=
  coinAt (mark rear a w 0) (mark rear b w y) (letterWeight rear a b w y u v X Y)

theorem row_guest (h : active a = active b) (rear : Bool)
    (w : Spots q) (y : Fin 8) (u v : WordFn) (X Y : Finset ℕ)
    (i : Fin q) (hi : active a i) :
    rowCoin rear a b w y u v X Y i =
      guestCoin rear y u v X Y (visitors a b w i) := by
  have hb : active b i := h ▸ hi
  simp only [rowCoin,coinAt,guestCoin,mark,hit,guestMark,seat,visitors,address,
    Bool.false_eq_true,if_false,if_true,hi,hb,true_and]
  rfl

theorem row_skip (h : active a = active b) (rear : Bool)
    (w : Spots q) (y : Fin 8) (u v : WordFn) (X Y : Finset ℕ)
    (i : Fin q) (hi : ¬active a i) (g : Bonus) :
    (rowCoin rear a b w y u v X Y i).act g = g := by
  have hb : ¬active b i := h ▸ hi
  have ea : a i ≠ 0 := fun e => hi (by unfold active; omega)
  have eb : b i ≠ 0 := fun e => hb (by unfold active; omega)
  funext k l
  simp only [rowCoin,coinAt,Coin.act,letterWeight,under,ea,eb,false_implies,
    implies_true,and_true,mass,if_true,umean_const,mark,hit,hi,hb,false_and,ite_self,
    if_false,Nat.add_zero,one_mul]
  ring

theorem compact (h : active a = active b) (rear : Bool)
    (w : Spots q) (y : Fin 8) (u v : WordFn) (X Y : Finset ℕ) (g : Bonus) :
    drawCoins (letterCoins rear a b w y u v X Y) g =
      drawCoins ((board a b w).map (guestCoin rear y u v X Y)) g :=
  gather_coins _ _ _ (rowCoin rear a b w y u v X Y) g
    (row_guest h _ _ _ _ _ _ _) (row_skip h _ _ _ _ _ _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Exact price for any one placement of
-- the active visitors. All posterior order counts are included.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable

variable {q : ℕ} {a b : Marks q} {d : Fin 4}

def points (l : List Guest) (x : Fin 8) := tally (fun h => address h = x) l

theorem points_eq (a b : Marks q) (w : Spots q) (x : Fin 8) :
    points (board a b w) x = total (hit a w x) :=
  gather_tally _ _ _

def settled (y : Fin 8) (l : List Guest) := visible false 0 l ∧ visible true y l

theorem settled_eq (h : active a = active b) (w : Spots q) (y : Fin 8) :
    settled y (board a b w) ↔ ready a b w y :=
  and_congr (visible_eq (a := a) (b := b) (w := w) (side := false) rfl (fun _ => rfl) _)
    (visible_eq (a := a) (b := b) (w := w) (side := true) h (fun _ => rfl) _)

def boardRank (rear : Bool) (l : List Guest) (y : Fin 8)
    (u v : WordFn) (g : Bonus) :=
  Live.signedSum (missing false 0 l) fun X => Live.signedSum (missing true y l) fun Y =>
    drawCoins (l.map (guestCoin rear y u v X Y)) g 0 0

theorem board_rank (h : active a = active b) (rear : Bool)
    (w : Spots q) (y : Fin 8) (u v : WordFn) (g : Bonus) :
    boardRank rear (board a b w) y u v g =
      markedRank rear a b w y u v g := by
  have E := missing_eq (a := a) (b := b) (w := w) (side := false)
    (k := a) rfl (fun _ => rfl) 0
  have H := missing_eq (a := a) (b := b) (w := w) (side := true)
    (k := b) h (fun _ => rfl) y
  simp only [boardRank,markedRank,E,H,compact h]

def boardPrice (rear : Bool) (s t : Fin 2) (i j : ℕ)
    (y : Fin 8) (g : Prefix → Prefix → ℚ) (l : List Guest) :=
  if settled y l then umean (Fin 256 × Fin 256) fun r =>
    boardRank rear l y (digitAt (energy s rear) r.1) (digitAt (energy t rear) r.2)
      (orderFee rear i j (points l 0) (points l y) g)
  else 0

theorem board_eq (h : active a = active b) (rear : Bool) (s t : Fin 2)
    (o : Bits q) (w : Spots q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    boardPrice rear s t (count8 o a) (count8 o b) y g (board a b w) =
      paidRank rear s t a b w y (markedFee rear a b o w y g) := by
  have E : total (hit a w y) = total (hit b w y) :=
    total_congr fun i => and_congr (iff_of_eq (congrFun h i)) Iff.rfl
  simp only [boardPrice,paidRank,settled_eq h,points_eq,E,board_rank h,markedFee]

theorem leaf_board (h : relation d a b) (hd : d ≤ 1) (rear : Bool)
    (s t : Fin 2) (o : Bits q) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    mass (orderClass rear a b o) * atLeaf rear s t o a b y g =
      umean (Spots q) fun w =>
        boardPrice rear s t (count8 o a) (count8 o b) y g (board a b w) := by
  rw [leaf_rank h]
  exact umean_congr fun w => (board_eq (common_set h hd) rear s t o w y g).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. Any permutation of the active visitor
-- records preserves both rank masks, the charge and the hit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

attribute [local instance 10] Classical.propDecidable

variable {l m : List Guest} {A : Type}

theorem tally_perm {u v : List A} (h : u.Perm v) (P : A → Prop) :
    tally P u = tally P v := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [tally,tally,ih]
  | swap => simp only [tally]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem settled_perm (h : l.Perm m) (y : Fin 8) :
    settled y l ↔ settled y m := by
  simp only [settled, visible, h.mem_iff]

theorem missing_perm (h : l.Perm m) (side : Bool) (x : Fin 8) :
    missing side x l = missing side x m := by
  ext j
  rw [missing,missing,mem_filter,mem_filter]
  simp only [complete,h.mem_iff]

theorem boardRank_perm (h : l.Perm m) (rear : Bool) (y : Fin 8)
    (u v : WordFn) (g : Bonus) :
    boardRank rear l y u v g = boardRank rear m y u v g := by
  rw [boardRank, boardRank, missing_perm h, missing_perm h]
  refine congrArg (Live.signedSum _) (funext fun X => ?_)
  refine congrArg (Live.signedSum _) (funext fun Y => ?_)
  exact congrFun (congrFun (coins_perm (h.map _) g) 0) 0

theorem boardPrice_perm (h : l.Perm m) (rear : Bool) (s t : Fin 2)
    (i j : ℕ) (y : Fin 8) (g : Prefix → Prefix → ℚ) :
    boardPrice rear s t i j y g l = boardPrice rear s t i j y g m := by
  by_cases E : settled y l
  · rw [boardPrice,boardPrice,if_pos E,if_pos ((settled_perm h y).mp E)]
    simp only [points,tally_perm h,boardRank_perm h]
  rw [boardPrice,boardPrice,if_neg E,if_neg (mt (settled_perm h y).mpr E)]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
