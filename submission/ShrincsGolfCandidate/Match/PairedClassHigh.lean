import ShrincsGolfCandidate.Match.PairedClassRates
set_option debug.skipKernelTC true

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

-- Read the page profiles from a root table certified once per page.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable

namespace Projection.Lit
open Invoice.Fast (Sheet)
open Pair54.Flow (force)
open First.Parts (blend)
open Pair54.Row.Live.High.Up (fetch)

abbrev Prof := Bool → ℕ → ℕ → ℕ → ℕ → ℕ

def tensor (P : Prof) (z : Bool) (W : ℕ) (s t : Bool) (x y i : ℕ) : ℕ :=
  Nat.mul (Tape.stretch z 1 W (Nat.add i 1) (P s x y i))
    (Tape.stretch z W W (Nat.add i 1) (P t y x i))

def cut (P : Prof) (q U : ℕ) (T : Computed.Book) (s t : Bool) (x y i l r : ℕ) : ℕ :=
  if 0 < x ∧ 0 < y ∧ x+l ≤ 5 ∧ y+r ≤ 5 ∧ x+l+y+r ≤ 8 ∧
      x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ i-l-r ≤ Computed.depth q ∧ l+r ≤ i then
    Nat.sub (Nat.mul (P s x y i l) (P t y x i r)) (Computed.sheetJoint T U s t x l y r (i-l-r) (q-x-y-i))
  else 0

def slab (P : Prof) (z : Bool) (W q U : ℕ) (T : Computed.Book) (s t : Bool) (x y i : ℕ) : ℕ :=
  Nat.sub (tensor P z W s t x y i)
    (if 0 < x ∧ 0 < y ∧ x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ x+y+i ≤ 18 then
      Tape.grid z W (i+1) (cut P q U T s t x y i) else 0)

def slice (P : Prof) (z : Bool) (W q U : ℕ) (T : Computed.Book) (s t : Bool) (x y i : ℕ) : ℕ :=
  Nat.sub (tensor P z W s t x y i)
    (if 0 < x ∧ 0 < y ∧ x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ x+y+i ≤ 18 then
      Tape.grid z W (i+1) (fun l r => cut P q U T t s y x i r l) else 0)

def combined (P : Prof) (q U : ℕ) (T : Computed.Book) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  if x < y then blend U d (fun s t => force (q+1-x-y) fun W => Tape.scan z (Nat.mul W W) W fun i =>
    Nat.add (slab P z W q U T s t x y i) (slice P z W q U T s t x y i))
  else blend U d (fun s t => force (q+1-x-y) fun W => Tape.scan z (Nat.mul W W) W (slab P z W q U T s t x y))

def product (P : Prof) (q U : ℕ) (T : Computed.Book) (z : Bool) (x y : ℕ) :=
  tri (fun d => force (Fast.entry q U d z x y) fun a => First.Parts.unit a (combined P q U T d z x y))

def guard (P : Prof) (q U : ℕ) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then Nat.ble (product P q U T false x y + 1) radix else true

def charge (P : Prof) (q U : ℕ) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then Nat.add (Live.End.field 896 (product P q U T true x y) (target (q+1-x-y)))
    ((if x < y then 2 else 1) * tri (fun d => Fast.entry q U d false x y * multiplicity U d)) else 0

def longCharge (P : Prof) (q U : ℕ) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then Nat.add (Live.End.field 896 (tri (fun d => Nat.mul (Fast.longEntry q U d true x y)
      (combined P q U T d true x y))) (target (q+1-x-y)))
      ((if x < y then 2 else 1) * tri (fun d => Fast.entry q U d false x y * multiplicity U d))
  else 0

def page (P : Prof) (q U : ℕ) (T : Computed.Book) : Fast.Page where
  value k := force (k/8) fun x => force (k%8) fun y => charge P q U T x y
  guard k := force (k/8) fun x => force (k%8) fun y => guard P q U T x y
  scale := Fast.denominator q U

def longPage (P : Prof) (q U : ℕ) (T : Computed.Book) : Fast.Page where
  value k := force (k/8) fun x => force (k%8) fun y => longCharge P q U T x y
  guard k := force (k/8) fun x => force (k%8) fun y => guard P q U T x y
  scale := Fast.denominator q U

theorem page_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    page (Tape.profile q U M) q U T = Reflect.page q U M T := rfl

theorem longPage_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    longPage (Tape.profile q U M) q U T = Reflect.longPage q U M T := rfl

abbrev Roots := ℕ × List (List ℕ)

def read (L : Roots) (s : Bool) (a b c : ℕ) :=
  Nat.land (Nat.shiftRight (fetch (fetch L.2 (Nat.add (cond s 8 0) a) []) b 0) (Nat.mul L.1 c))
    (Nat.sub (Nat.shiftLeft 1 L.1) 1)

def fast (q U : ℕ) (M : Sheet) (L : Roots) : Prof := fun s x y i l =>
  cond (Nat.ble x 7 && Nat.ble (Nat.add l (Nat.add y (Nat.sub i l))) (Nat.sub q x))
    (read L s x l (Nat.add y (Nat.sub i l))) (Tape.profile q U M s x y i l)

def ok (q U : ℕ) (M : Sheet) (L : Roots) :=
  Fixed.all 2 fun u => Fixed.all 8 fun a => Fixed.all (Nat.add (Nat.sub q a) 1) fun b =>
    Fixed.all (Nat.add (Nat.sub (Nat.sub q a) b) 1) fun c =>
      Nat.beq (read L (Nat.beq u 1) a b c) (Rated.near (Rated.store q U [] M) (Nat.beq u 1) a b c)

theorem fast_eq {q U : ℕ} {M : Sheet} {L : Roots} (h : ok q U M L = true) :
    fast q U M L = Tape.profile q U M := by
  funext s x y i l
  unfold fast
  cases e : (Nat.ble x 7 && Nat.ble (Nat.add l (Nat.add y (Nat.sub i l))) (Nat.sub q x))
  · rfl
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.sub_eq] at e
  have u : Nat.beq (cond s 1 0) 1 = s := by cases s <;> rfl
  have A := Fixed.all_true h (show cond s 1 0 < 2 by cases s <;> decide)
  have B := Fixed.all_true A (show x < 8 by omega)
  have C := Fixed.all_true B (show l < Nat.add (Nat.sub q x) 1 by simp only [Nat.add_eq,Nat.sub_eq]; omega)
  have D := Fixed.all_true C (show y+(i-l) < Nat.add (Nat.sub (Nat.sub q x) l) 1 by
    simp only [Nat.add_eq,Nat.sub_eq]; omega)
  rw [u] at D
  exact Nat.eq_of_beq_eq_true D

theorem check {q U : ℕ} {M : Sheet} {T : Computed.Book} {L : Roots}
    (h : ok q U M L = true) {i n w : ℕ}
    (H : (page (fast q U M L) q U T).fits i n = true)
    (K : (page (fast q U M L) q U T).amount i n * 2^196 ≤ w*Fast.denominator q U) :
    (Reflect.page q U M T).Paid i (i+n) w := by
  rw [← page_eq, ← fast_eq h]
  exact Fast.Page.check H K

theorem longCheck {q U : ℕ} {M : Sheet} {T : Computed.Book} {L : Roots}
    (h : ok q U M L = true) {i n w : ℕ}
    (H : (longPage (fast q U M L) q U T).fits i n = true)
    (K : (longPage (fast q U M L) q U T).amount i n * 2^196 ≤ w*Fast.denominator q U) :
    (Reflect.longPage q U M T).Paid i (i+n) w := by
  rw [← longPage_eq, ← fast_eq h]
  exact Fast.Page.check H K

end Projection.Lit
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

open Lean Elab Command in
elab "rootBook " b:ident : command => do
  let some c := (← getEnv).find? (← liftCoreM <| realizeGlobalConstNoOverload b) | throwError "no page"
  let a := c.value!.getAppArgs
  let some qn := a[0]!.nat? | throwError "no load"
  let fe := mkApp (.const ``ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.near [])
    (mkApp4 (.const ``ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.store []) a[0]! a[1]!
      (mkApp (.const ``List.nil [.zero]) (mkApp (.const ``List [.zero]) (.const ``Nat []))) a[2]!)
  let env ← getEnv
  let mut vals : Array (Array (Array ℕ)) := #[]
  let mut w := 1
  for u in [0:2] do
    for x in [0:8] do
      let mut row := #[]
      for y in [0:qn-x+1] do
        let mut vs := #[]
        for z in [0:qn-x-y+1] do
          let .ok (.lit (.natVal v)) := Kernel.whnf env {} (mkApp4 fe (toExpr (u==1)) (mkRawNatLit x)
            (mkRawNatLit y) (mkRawNatLit z)) | throwError "no root"
          vs := vs.push v
          w := max w (v.log2+1)
        row := row.push vs
      vals := vals.push row
  let pack (vs : Array ℕ) : ℕ := vs.foldr (fun v t => (t <<< w) ||| v) 0
  let nat := mkConst ``Nat
  let list := fun t => mkApp (mkConst ``List [.zero]) t
  let rows := Pair54.Flow.mkListLit (list nat) (vals.toList.map fun r =>
    Pair54.Flow.mkListLit nat (r.toList.map fun vs => mkRawNatLit (pack vs)))
  let tab := c.name ++ `root
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) nat (list (list nat))
  let v := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat (list (list nat)) (mkRawNatLit w) rows
  let d : Declaration := .defnDecl { name := tab, levelParams := [], type := ty, value := v, hints := .regular 1, safety := .safe }
  liftCoreM <| addDecl d
  let okE := mkApp4 (.const ``ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Projection.Lit.ok [])
    a[0]! a[1]! a[2]! (mkConst tab)
  let .ok (.const ``Bool.true _) := Kernel.whnf (← getEnv) {} okE | throwError "root table rejected"
  let ty2 := mkApp3 (mkConst ``Eq [.one]) (mkConst ``Bool) okE (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let t : Declaration := .thmDecl { name := c.name ++ `root_ok, levelParams := [], type := ty2, value := pf }
  liftCoreM <| addDecl t

macro "rootPaid " b:ident i:num n:num : tactic =>
  `(tactic| exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Projection.Lit.check $(Lean.mkIdent (b.getId ++ `root_ok)) (i:=$i) (n:=$n)
    (by decide +kernel) (by decide +kernel))

macro "rootLong " b:ident i:num n:num : tactic =>
  `(tactic| exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Projection.Lit.longCheck $(Lean.mkIdent (b.getId ++ `root_ok)) (i:=$i) (n:=$n)
    (by decide +kernel) (by decide +kernel))
