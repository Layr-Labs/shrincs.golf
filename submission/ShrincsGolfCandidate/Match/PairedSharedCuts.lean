import ShrincsGolfCandidate.Match.PairedSharedRules
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Collect the equal live terms beyond the first-table cutoff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Ratio

theorem absent (p : Ratio) (i x t : ℕ) :
    p.atN i (fun a _ => if a+x=0 then t else 0) = (if x=0 then p.b^i else 0)*t := by
  induction i generalizing t with
  | zero =>
    change (if 0+x=0 then t else 0) = _
    split_ifs <;> simp_all
  | succ i ih =>
    rw [succ]
    have eq : p.step (fun a _ => if a+x=0 then t else 0) =
        (fun a _ => if a+x=0 then p.b*t else 0) := by
      funext a b
      rw [step_eq,if_neg (by omega : a+1+x ≠ 0)]
      split <;> simp
    rw [eq,ih,pow_succ]
    split <;> simp [mul_assoc]

end Ratio

namespace Pack

def uniformLine (b i x : ℕ) := Fixed.roll (i-x+1) fun z =>
  Nat.mul (Fixed.crop (16^i) (rankDen * looseNum (twos false) (threes false) i x z)) (Nat.pow b z)

def quickLine (b U i x : ℕ) :=
  if i ≤ Live.High.Local.cutoff (turnNo false) then wideLine b U i x else
    let p := front U
    Nat.mul (Nat.sub ((p.a+p.b)^i) (if x=0 then p.b^i else 0)) (uniformLine b i x)

theorem quick_eq (b U i x : ℕ) : quickLine b U i x = wideLine b U i x := by
  unfold quickLine
  split
  · rfl
  next hc =>
    let p := front U
    let t := uniformLine b i x
    let f := fun a c => Fixed.roll (i-x+1) fun z =>
      Nat.mul (rankCost U false false 1 a c x z) (Nat.pow b z)
    let e := fun a (_ : ℕ) => if a+x=0 then t else 0
    have row : ∀ a c, a+c=i → f a c + e a c = t := by
      intro a c h
      by_cases hx : a+x=0
      · simp only [f,e,rankCost,h,if_neg hc,if_pos hx,Nat.mul_eq,zero_mul,Fixed.roll_eq,
          sum_const_zero,zero_add]
      · simp only [f,e,rankCost,h,if_neg hc,if_neg hx,add_zero]
        rfl
    have all : p.atN i (fun a c => f a c + e a c) = p.atN i (fun _ _ => t) :=
      le_antisymm (p.mono i _ _ fun a c h => (row a c h).le)
        (p.mono i _ _ fun a c h => (row a c h).ge)
    rw [Ratio.add,Ratio.const] at all
    change ((p.a+p.b)^i - (if x=0 then p.b^i else 0))*t = p.atN i f
    rw [Nat.sub_mul,← p.absent i x t,← all]
    exact Nat.add_sub_cancel _ _

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Split large common-population checks at arbitrary row boundaries.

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

def masked (a b x v : ℕ) := cond (Nat.ble a x) (cond (Nat.blt x b) v 0) 0

def rowCost (U q : ℕ) (g : Group) (i j l x : ℕ) :=
  unit (quickLine base U i x) (Fixed.roll (j+1) fun v =>
      unit (quickLine base U j v) (down base U q g l x v))

def fragment (U q : ℕ) (g : Group) (a b : ℕ) : Cube := fun i j l =>
  Nat.add (Nat.mul (16^(i+j)) (Fixed.roll (i+1) fun x => masked a b x (rowCost U q g i j l x)))
    (masked a b 0 (Nat.mul (tags U * (16^q * guard U i j l)) (Nat.pow base q)))

def part (U q : ℕ) (g : Group) (a b : ℕ) := scan (fragment U q g a b) q 0 0 0

theorem masked_eq (a b x v : ℕ) :
    masked a b x v = if a ≤ x ∧ x < b then v else 0 := by
  simp only [masked,cond_eq_ite,Nat.ble_eq,Nat.blt_eq]
  split_ifs <;> first | rfl | omega

theorem masked_add {a b d : ℕ} (h : a ≤ b) (e : b ≤ d) (x v : ℕ) :
    masked a d x v = masked a b x v + masked b d x v := by
  simp only [masked_eq]
  split_ifs <;> omega

theorem join {a b d : ℕ} (U q : ℕ) (g : Group) (h : a ≤ b) (e : b ≤ d) :
    part U q g a d = part U q g a b + part U q g b d := by
  have E (n i j l : ℕ) : scan (fragment U q g a d) n i j l =
      scan (fragment U q g a b) n i j l + scan (fragment U q g b d) n i j l := by
    induction n generalizing i j l with
    | zero =>
      change fragment U q g a d i j l = fragment U q g a b i j l + fragment U q g b d i j l
      simp only [fragment,masked_add h e,Nat.mul_eq,Nat.add_eq,Fixed.roll_eq,sum_add_distrib,mul_add]
      ac_rfl
    | succ n ih =>
      rw [scan_succ,scan_succ,scan_succ,ih,ih,ih]
      ac_rfl
  exact E q 0 0 0

theorem whole (U q : ℕ) (g : Group) : part U q g 0 (q+1) = wide U q g base := by
  have E (n i j l : ℕ) (h : i+j+l+n=q) :
      scan (fragment U q g 0 (q+1)) n i j l = scan (widePay base U q g) n i j l := by
    induction n generalizing i j l with
    | zero =>
      change fragment U q g 0 (q+1) i j l = widePay base U q g i j l
      have A : Fixed.roll (i+1) (fun x => masked 0 (q+1) x (rowCost U q g i j l x)) =
          Fixed.roll (i+1) (rowCost U q g i j l) := by
        rw [Fixed.roll_eq,Fixed.roll_eq]
        exact sum_congr rfl fun x hx => by
          have := mem_range.mp hx
          rw [masked_eq,if_pos (by omega)]
      rw [fragment,A,masked_eq,if_pos (by omega)]
      have strip : rowCost U q g i j l =
          (fun x => unit (wideLine base U i x) (Fixed.roll (j+1) fun v =>
            unit (wideLine base U j v) (down base U q g l x v))) := by
        funext x
        simp only [rowCost,quick_eq]
      rw [strip]
      rfl
    | succ n ih =>
      rw [scan_succ,scan_succ,ih _ _ _ (by omega),ih _ _ _ (by omega),ih _ _ _ (by omega)]
  exact E q 0 0 0 (by omega)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Allow one unit of carry for each independently priced row range.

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

def rounding (q t : ℕ) := t % base^(q+1) / base^q + 1

theorem rounding_le (q x y : ℕ) : rounding q (x+y) ≤ rounding q x + rounding q y := by
  have E (a b c : ℕ) : (a+b)%c ≤ a%c + b := by
    rw [← Nat.mod_add_mod]
    exact Nat.mod_le _ _
  have M (a b c : ℕ) : (a+b)%c ≤ a%c + b%c := by
    rw [Nat.add_mod]
    exact Nat.mod_le _ _
  simp only [rounding,pow_succ base q,Nat.mod_mul_right_div_self]
  rw [Nat.add_div (pow_pos factor q)]
  apply le_trans (Nat.add_le_add_right (E _ _ _) 1)
  have := M (x/base^q) (y/base^q) base
  split <;> omega

structure Covered (U q : ℕ) (g : Group) (a b w : ℕ) : Prop where
  range_ok : a ≤ b
  paid : multiplicity U * rounding q (part U q g a b) * 2^196 ≤
    (16^q * scale) * (w * (U * (64^q * Fixed.two)))

theorem Covered.add {U q : ℕ} {g : Group} {a b d w z : ℕ}
    (A : Covered U q g a b w) (B : Covered U q g b d z) : Covered U q g a d (w+z) := by
  refine ⟨le_trans A.range_ok B.range_ok, ?_⟩
  rw [join U q g A.range_ok B.range_ok]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rounding_le _ _ _)))
  rw [mul_add,add_mul,add_mul,mul_add]
  exact Nat.add_le_add A.paid B.paid

end Pack

namespace Plan
open Invoice.Fast (Sheet)

theorem covered_price {U q : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : Pair54.Lane.Route U) (hq : q ≤ 28) (M : Sheet) (T : Computed.Book) (b : ℕ)
    {w : ℕ} (H : Pack.Covered U q (cached q U Z M V) 0 (q+1) w) (h : w ≤ b) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  apply fast_price E hu hq M T
  have e := H.paid
  rw [Pack.whole,Pack.rounding] at e
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)))

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
