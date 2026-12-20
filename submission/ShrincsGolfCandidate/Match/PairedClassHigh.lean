import ShrincsGolfCandidate.Match.PairedClassRates

-- 2026-12-19, Kasimir. Collect all passive steps beyond the active degree in one multiplication.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Fast

theorem truncate (q k : ℕ) (u f : ℕ → ℕ) (S : ℕ) (h : ∀ a, u a = a*S)
    (e : ∀ i, k < i → f i = 0) :
    horner (min q k) u f * S^(q-k) = horner q u f := by
  by_cases a : q≤k
  · rw [min_eq_left a,Nat.sub_eq_zero_of_le a,pow_zero,mul_one]
  rw [min_eq_right (by omega : k≤q),horner_eq _ _ _ S h,horner_eq _ _ _ S h,sum_mul]
  have E : (∑ i ∈ range (k+1), f i * S^(q-i)) =
      ∑ i ∈ range (q+1), f i * S^(q-i) := by
    refine sum_subset (range_mono (by omega)) fun i hi e' => ?_
    have h' : k < i := by simp only [mem_range] at e'; omega
    rw [e i h',zero_mul]
  rw [←E]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [mul_assoc,←pow_add,show k-i+(q-k)=q-i by omega]

def degree (d : Fin 4) := if d=0 then 7 else 14

theorem above {d : Fin 4} {n m : ℕ} (a : degree d < n+m) : allowed d n m = false := by
  unfold degree at a
  unfold allowed
  rw [decide_eq_false_iff_not]
  split_ifs at * <;> omega

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the support cutoff within each fixed-pair Horner recurrence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Fast
open Pair54.Flow (force)

def terms (q : ℕ) (p : Pop) (g : Amount) (k : ℕ) :=
  cond (Nat.ble k 14) (force k fun i => Nat.mul (Pair54.Flow.choose q i)
    (First.Parts.split (p 0) (p 1) i g)) 0

theorem terms_late (q : ℕ) (p : Pop) (z : Bool) (W : ℕ) (d : Fin 4) (x y k : ℕ)
    (h : degree d < k) : terms q p (bundle z W d x y) k = 0 := by
  have B : First.Parts.split (p 0) (p 1) k (bundle z W d x y) = 0 := by
    rw [First.Parts.split_sum]
    refine sum_eq_zero fun n hn => ?_
    have := mem_range.mp hn
    have e : allowed d n (k-n) = false := above (by omega)
    simp only [bundle,live,e,Bool.false_and,Bool.false_eq_true,if_false,mul_zero]
  simp only [terms,Live.Radix.force_eq,Nat.mul_eq,B,mul_zero]
  cases Nat.ble k 14 <;> rfl

def sparse (q : ℕ) (p : Pop) (z : Bool) (W : ℕ) (d : Fin 4)
    (x y C D : ℕ) :=
  Nat.mul (horner (min q (degree d)) (advance z W (lane d) C D)
    (terms q p (bundle z W d x y))) (stride z W (lane d) C D ^ (q-degree d))

theorem sparse_eq (q : ℕ) (p : Pop) (z : Bool) (W : ℕ) (d : Fin 4)
    (x y C D : ℕ) :
    sparse q p z W d x y C D = drive q p (advance z W (lane d) C D) (bundle z W d x y) := by
  rw [sparse,Nat.mul_eq]
  exact truncate _ _ _ _ _ (advance_eq _ _ _ _ _) (terms_late _ _ _ _ _ _ _)

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Avoid intermediate powers in long joint price rows.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Fast
open Pair54.Flow (force)

def longEntry (q U : ℕ) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  force (q+1-x-y) fun W =>
  force (color U d 2) fun C =>
  force (color U d 3) fun D =>
  sparse q (color U d) z W d x y C D

theorem longEntry_eq (q U : ℕ) (d : Fin 4) (z : Bool) (x y : ℕ) :
    longEntry q U d z x y = entry q U d z x y := by
  simp only [longEntry,entry,Live.Radix.force_eq,sparse_eq]

end Projection.Fast

namespace Projection.Reflect
open Invoice.Fast (Sheet)

def combinedWord (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  tri (fun d => Nat.mul (Fast.longEntry q U d true x y) (combined q U M T d true x y))

theorem combinedWord_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :
    combinedWord q U M T x y = product q U M T true x y := by
  simp only [combinedWord,product,Live.Radix.force_eq,Nat.mul_eq,Fast.longEntry_eq,First.Parts.unit_eq]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Keep the original interval guard when shortening long passive runs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def longCharge (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then
    Nat.add (Live.End.field 896 (combinedWord q U M T x y) (target (q+1-x-y)))
      ((if x < y then 2 else 1) *
        tri (fun d => Fast.entry q U d false x y * multiplicity U d))
  else 0

def longPage (q U : ℕ) (M : Sheet) (T : Computed.Book) : Fast.Page :=
  { page q U M T with
    value := fun k => force (k/8) fun x => force (k%8) fun y => longCharge q U M T x y }

theorem longPage_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    longPage q U M T = page q U M T := by
  simp only [longPage,page,longCharge,combinedWord_eq,charge,price]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Settle long intervals by equality with the reflected certificates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

theorem settle {M : Sheet} {T : Computed.Book} {v w : ℕ} (hu : U=16 ∨ U=32)
    (H : (longPage q U M T).Paid 0 64 v)
    (K : v*Fast.denominator q U + Fast.surcharge q U ≤ w*Fast.denominator q U) :
    jointPrice q U M T * 2^196 ≤ w * (U*(64^q * Fixed.two)) := by
  rw [longPage_eq] at H
  exact close hu H K

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
