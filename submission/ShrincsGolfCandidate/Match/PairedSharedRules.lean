import ShrincsGolfCandidate.Match.PairedEntryPrice
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Bound the integer square-root approximation uniformly over table values.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

def guessAt (n r : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (2^(n.log2/2+1))
    (fun _ x => (x+n/x)/2) r

theorem guessAt_bound {n : ℕ} (hn : 0 < n) (h : n < 2^384) (r : ℕ) :
    0 < guessAt n r ∧ n ≤ (guessAt n r + 1)^2 ∧ guessAt n r ≤ 2^192+r := by
  induction r with
  | zero =>
    change 0 < 2^(n.log2/2+1) ∧ n ≤ ((2:ℕ)^(n.log2/2+1)+1)^2 ∧ 2^(n.log2/2+1) ≤ 2^192
    have d := (Nat.log2_lt hn.ne').mpr h
    refine ⟨by positivity, ?_, Nat.pow_le_pow_right (by decide) (by omega)⟩
    apply le_trans (b := ((2:ℕ)^(n.log2/2+1))^2) _ (Nat.pow_le_pow_left (by omega) 2)
    rw [← pow_mul]
    exact (Nat.lt_log2_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ r ih =>
    let m := guessAt n r
    let z := n/m
    let v := (m+z)/2
    change 0 < v ∧ n ≤ (v+1)^2 ∧ v ≤ 2^192+(r+1)
    have mp : 0 < m := ih.1
    have mn : n ≤ (m+1)^2 := ih.2.1
    have limit : m ≤ 2^192+r := ih.2.2
    have hi : z*m ≤ n := Nat.div_mul_le_self n m
    have lo : n < (z+1)*m := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self z)
    have dz : z ≤ m+3 := Nat.le_of_mul_le_mul_right (by nlinarith) mp
    have nz : 0 ≤ z := Nat.zero_le _
    refine ⟨?_, ?_, by omega⟩
    · by_cases hm : m = 1
      · have : z = n := by simp only [z,hm,Nat.div_one]
        omega
      omega
    · have hstep : m+(z+1) ≤ 2*(v+1) := by omega
      have square : 2*m*(v+1) ≤ m*m+(v+1)^2 := by
        rcases le_total m (v+1) with e|e
        all_goals
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e
          rw [hk]
          nlinarith
      nlinarith [Nat.mul_le_mul_right m hstep]

theorem capRoot {n : ℕ} (h : n < Invoice.Fast.band) : Invoice.Fast.root n ≤ 2^193 := by
  rw [Invoice.Fast.root_eq]
  by_cases hn : n = 0
  · rw [hn, Fixed.root_zero]
    exact Nat.zero_le _
  have E := guessAt_bound (Nat.pos_of_ne_zero hn) h 9
  have g : Fixed.proposal n = guessAt n 9 := by
    simp only [Fixed.proposal,guessAt,Nat.shiftLeft_eq',Nat.shiftLeft_eq,one_mul]
    rfl
  rw [Fixed.root,g]
  let p := guessAt n 9
  have H : n ≤ (p+1)*(p+1) := by simpa only [sq] using E.2.1
  change (cond (Nat.ble n ((cond (Nat.ble n (p*p)) p (p+1)) *
    (cond (Nat.ble n (p*p)) p (p+1)))) (cond (Nat.ble n (p*p)) p (p+1)) n) ≤ _
  by_cases e : n ≤ p*p
  · rw [Nat.ble_eq.mpr e]
    change (cond (Nat.ble n (p*p)) p n) ≤ _
    rw [Nat.ble_eq.mpr e]
    exact E.2.2.trans (by decide +kernel)
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp e)]
    change (cond (Nat.ble n ((p+1)*(p+1))) (p+1) n) ≤ _
    rw [Nat.ble_eq.mpr H]
    exact (Nat.add_le_add_right E.2.2 1).trans (by decide +kernel)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Cap every cached term using the word size of the two tables.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

open Invoice.Fast (Sheet)
namespace Pack

theorem near_bound (q U : ℕ) (Z M : Sheet) (s : Bool) (x b c : ℕ) :
    Rated.near (Rated.store q U Z M) s x b c ≤ 2^193 := by
  simp only [Rated.near,Rated.store,tabulate_eq,Rated.amount]
  apply capRoot
  split
  · decide +kernel
  exact Invoice.Fast.extract_lt _ _ _ _

theorem quoted_bound (q U : ℕ) (Z M : Sheet) (s t : Bool) (x v c z : ℕ)
    (h : ¬ x+v+c ≤ 6) : quoted q U Z M s t x v c z ≤ 2^193*2^193 := by
  simp only [quoted,gather_eq,if_neg h]
  exact Nat.mul_le_mul (near_bound _ _ _ _ _ _ _ _) (near_bound _ _ _ _ _ _ _ _)

theorem cached_bound (q U : ℕ) (Z M V : Sheet) (x v c z : ℕ) (h : x+v+c+z ≤ q) :
    Plan.cached q U Z M V x v c z ≤ 2^393 := by
  rw [Plan.cached]
  split
  · rw [Plan.bill]
    split
    · exact Nat.zero_le _
    exact (Invoice.Fast.extract_lt _ _ _ _).le.trans (by decide +kernel)
  next e =>
    have d := quoted_bound q U Z M
    have H (s t : Bool) := d s t x v c z (by omega)
    rw [combined]
    split
    · simp only [bundle,weighted,Nat.mul_eq,Nat.add_eq]
      have h₁ := H false false
      have h₂ := H false true
      have h₃ := H true false
      have h₄ := H true true
      omega
    exact (H false false).trans (by decide +kernel)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Bound the total weight of the rear population before extracting a coefficient.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

def Limited (q : ℕ) (g : Group) := ∀ x v c z, x+v+c+z ≤ q → g x v c z ≤ 2^393

theorem rolls_le (n : ℕ) (f : ℕ → ℕ) (b : ℕ) (h : ∀ i < n, f i ≤ b) :
    Fixed.roll n f ≤ n*b := by
  rw [Fixed.roll_eq]
  calc
    _ ≤ ∑ _i ∈ range n, b := sum_le_sum (fun i hi => h i (mem_range.mp hi))
    _ = _ := by simp

theorem tag_bounds {U : ℕ} : tags U ≤ 112 := by
  rw [tags]
  split <;> decide

theorem leaves_bound {q : ℕ} (U : ℕ) (g : Group) (hq : q ≤ 28) (hg : Limited q g)
    (x v c : ℕ) (e : x+v+c ≤ q) :
    leaves 1 U q g x v c ≤ 2^400 := by
  rw [leaves]
  refine (rolls_le _ _ (2^393+28*112) ?_).trans ?_
  · intro z hz
    simp only [Nat.pow_eq,Nat.mul_eq,Nat.add_eq,one_pow,mul_one]
    exact Nat.add_le_add (hg _ _ _ _ (by omega)) (Nat.mul_le_mul hq tag_bounds)
  exact (Nat.mul_le_mul_right _ (show q-x-v-c+1 ≤ 29 by omega)).trans (by decide +kernel)

theorem rear_limit {U : ℕ} (hu : Pair54.Lane.Route U) : (rear U).a+(rear U).b ≤ 64 := by
  rcases hu with rfl|rfl|rfl <;> decide +kernel

theorem wheel_bound {q U : ℕ} (hu : Pair54.Lane.Route U) (g : Group)
    (hq : q ≤ 28) (hg : Limited q g) (x v l c : ℕ) (e : x+v+l+c ≤ q) :
    wheels 1 U q g x v l c ≤ 1024^l * 2^400 := by
  induction l generalizing c with
  | zero =>
    rw [pow_zero,one_mul]
    exact leaves_bound U g hq hg x v c (by omega)
  | succ l ih =>
    change drive (rear U) 1 (wheels 1 U q g x v l) c ≤ _
    simp only [drive,Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (c+1) (by omega)))
      (Nat.mul_le_mul_left _ (ih c (by omega)))).trans ?_
    rw [← Nat.add_mul, pow_succ' (1024:ℕ) l,Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := rear_limit hu; omega)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Mix complete polynomial rows before applying the population weights.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

def wideLine (b U i x : ℕ) :=
  (front U).atN i fun a c =>
    Fixed.roll (i-x+1) fun z =>
      Nat.mul (rankCost U false false 1 a c x z) (Nat.pow b z)

theorem wideLine_eq (b U i x : ℕ) : wideLine b U i x = line b U i x := by
  simp only [wideLine,line,side,active,Live.Radix.force_eq,Nat.mul_eq]
  rw [Ratio.through]
  apply congrArg (Fixed.roll _)
  funext z
  simp only [mul_comm _ (Nat.pow b z),Ratio.scale]

def widePay (b U q : ℕ) (g : Group) : Cube := fun i j l =>
  Nat.add (Nat.mul (16^(i+j)) (Fixed.roll (i+1) fun x =>
    unit (wideLine b U i x) (Fixed.roll (j+1) fun v =>
      unit (wideLine b U j v) (down b U q g l x v))))
    (Nat.mul (tags U * (16^q * guard U i j l)) (Nat.pow b q))

def wide (U q : ℕ) (g : Group) (b : ℕ) := scan (widePay b U q g) q 0 0 0

theorem wide_eq (U q : ℕ) (g : Group) (b : ℕ) : wide U q g b = pack U q g b := by
  have e : widePay b U q g = pay b U q g := by
    funext i j l
    simp only [widePay,pay,wideLine_eq]
  rw [wide,pack,e]

end Pack

namespace Plan
open Invoice.Fast (Sheet)

theorem split_price {U q : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : Pair54.Lane.Route U) (M : Sheet) (T : Computed.Book) (b : ℕ)
    (small : Pack.wide U q (cached q U Z M V) 1 < Pack.base)
    (charge : multiplicity U * ((Pack.wide U q (cached q U Z M V) Pack.base %
        Pack.base^(q+1)) / Pack.base^q) * 2^196 ≤ (16^q * scale) * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  apply price E hu M T
  rw [Pack.wide_eq] at small charge
  simpa only [Pack.pass,Bool.and_eq_true,decide_eq_true_eq] using And.intro small charge

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check the uniform side bounds once for every covered route.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

set_option maxHeartbeats 260000000 in
theorem capacity {U : ℕ} (hu : Pair54.Lane.Route U) (i : ℕ) (h : i ≤ 28) :
    Fixed.roll (i+1) (line 1 U i) ≤ 2^180 * 64^i := by
  have E : wideLine 1 U i = line 1 U i := funext (wideLine_eq _ _ _)
  rw [← E]
  rcases hu with rfl|rfl|rfl <;> interval_cases i <;> decide +kernel

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine both row sums with the rear estimate and the rounding term.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

theorem select_bound {U i : ℕ} (hu : Pair54.Lane.Route U) (hi : i ≤ 28)
    (f : ℕ → ℕ) {b : ℕ} (h : ∀ x ≤ i, f x ≤ b) :
    select 1 U i f ≤ 2^180 * 64^i * b := by
  apply le_trans _ (Nat.mul_le_mul_right b (capacity hu i hi))
  simp only [select,Fixed.roll_eq,unit_eq,sum_mul]
  exact sum_le_sum fun x hx => Nat.mul_le_mul_left _ (h x (by simpa using mem_range.mp hx))

theorem guard_bound {U : ℕ} (hu : Pair54.Lane.Route U) (i j l : ℕ) :
    guard U i j l ≤ 64^(i+j+l)*scale := by
  have E : (front U).a+(front U).b ≤ 64 := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  rw [guard,pow_add,pow_add]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (rear_limit hu) l)
    (Nat.mul_le_mul (Nat.pow_le_pow_left E j) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left E i))))
  exact le_of_eq (by ring)

theorem pay_bound {q U : ℕ} (hu : Pair54.Lane.Route U) (g : Group)
    (hq : q ≤ 28) (hg : Limited q g) (i j l : ℕ) (e : i+j+l=q) :
    pay 1 U q g i j l ≤ 2^761*1024^q := by
  have d (x : ℕ) (hx : x ≤ i) (v : ℕ) (hv : v ≤ j) :
      down 1 U q g l x v ≤ 1024^l * 2^400 :=
    wheel_bound hu g hq hg x v l 0 (by omega)
  have both := select_bound hu (show i ≤ 28 by omega)
    (fun x => select 1 U j (down 1 U q g l x))
    (fun x hx => select_bound hu (show j ≤ 28 by omega) _ (d x hx))
  have G := guard_bound hu i j l
  rw [e] at G
  change 16^(i+j) * select 1 U i (fun x => select 1 U j (down 1 U q g l x)) +
    tags U*(16^q * guard U i j l)*1^q ≤ _
  rw [one_pow,mul_one]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ both)
    (Nat.mul_le_mul tag_bounds (Nat.mul_le_mul_left _ G))).trans ?_
  have X : (2:ℕ)^180 * 2^180 * 2^400 + 112*scale ≤ 2^761 := by decide +kernel
  apply le_trans _ (Nat.mul_le_mul_right _ X)
  rw [← e,show (1024:ℕ) = 16*64 from rfl]
  simp only [mul_pow,pow_add]
  exact le_of_eq (by ring)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Prove the no-carry condition once for every covered load and route.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Pack

theorem packed_limit {q U : ℕ} (hu : Pair54.Lane.Route U) (g : Group)
    (hq : q ≤ 28) (hg : Limited q g) : wide U q g 1 < base := by
  have E (n i j l : ℕ) (e : i+j+l+n=q) :
      scan (pay 1 U q g) n i j l ≤ 3^n*(2^761*1024^q) := by
    induction n generalizing i j l with
    | zero =>
      rw [pow_zero,one_mul]
      exact pay_bound hu g hq hg i j l e
    | succ n ih =>
      rw [scan_succ]
      apply le_trans (Nat.add_le_add (Nat.add_le_add
        (ih (i+1) j l (by omega)) (ih i (j+1) l (by omega)))
        (ih i j (l+1) (by omega)))
      rw [pow_succ' (3:ℕ) n,Nat.mul_assoc]
      exact le_of_eq (by ring)
  rw [wide_eq,pack]
  exact ((E q 0 0 0 (by omega)).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hq)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)))).trans_lt (by decide +kernel)

end Pack

namespace Plan
open Invoice.Fast (Sheet)

theorem fast_price {U q : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : Pair54.Lane.Route U) (hq : q ≤ 28) (M : Sheet) (T : Computed.Book) (b : ℕ)
    (charge : multiplicity U * ((Pack.wide U q (cached q U Z M V) Pack.base %
        Pack.base^(q+1)) / Pack.base^q) * 2^196 ≤ (16^q * scale) * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) :=
  split_price E hu M T b (Pack.packed_limit hu _ hq (Pack.cached_bound q U Z M V)) charge

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
