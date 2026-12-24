import ShrincsGolfCandidate.Match.PairedEntryRates
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check six summaries for each active count and side population.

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

namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (selfBase)

def kind (U z : ℕ) := Nat.add (if U=16 then 0 else 3) z

def item (H : Sheet) (U z n c : ℕ) :=
  Computed.get H (kind U z) n c

noncomputable def power (q : ℕ) (B : Sheet) (U : ℕ) (r : Bool) (n c : ℕ) :=
  First.square q 16 false (Board.rate q B U r) n 0 c

def localFee (q : ℕ) (B : Sheet) (U n c d : ℕ) :=
  selfBase (Board.rate q B U true) (Board.rate q B U false) n c d

noncomputable def claim (q : ℕ) (B H : Sheet) (U n c : ℕ) :=
  Nat.beq (item H U 0 n c) (power q B U false n c) &&
  Nat.beq (item H U 1 n c) (power q B U true n c) &&
  Nat.beq (item H U 2 n c) (Pair54.Flow.force (q-n-c) (localFee q B U n c))

noncomputable def level (q : ℕ) (B H : Sheet) (n : ℕ) :=
  Fixed.all (Nat.add (Nat.sub q n) 1) fun c =>
    claim q B H 16 n c && claim q B H 32 n c

abbrev Valid (q : ℕ) (B H : Sheet) :=
  Rated.Plan.VerifiedOn (level q B H) 0 (q+1)

theorem axes : kind 16 0 = 0 ∧ kind 16 2 = 2 ∧ kind 32 0 = 3 ∧ kind 32 2 = 5 := by decide

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Extract the two diagonal moments and the coincident-label amount.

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

namespace Ridge
open Invoice.Fast (Sheet)
variable {B H : Sheet}

theorem claims (hu : U=16 ∨ U=32) (A : Valid q B H) (n c : ℕ) (e : n+c≤q) :
    claim q B H U n c = true := by
  have K := A n (by omega) (by omega)
  rw [level] at K
  have E := Fixed.all_true K (show c < q-n+1 by omega)
  simp only [Bool.and_eq_true] at E
  rcases hu with rfl|rfl
  · exact E.1
  exact E.2

theorem power_eq (hu : U=16 ∨ U=32) (A : Valid q B H) (r : Bool)
    (n c : ℕ) (e : n+c≤q) : item H U r.toNat n c = power q B U r n c := by
  have E := claims hu A n c e
  simp only [claim,Bool.and_eq_true,Nat.beq_eq] at E
  cases r
  · exact E.1.1
  exact E.1.2

theorem local_eq (hu : U=16 ∨ U=32) (A : Valid q B H) (n c d : ℕ) (e : n+c+d=q) :
    item H U 2 n c = localFee q B U n c d := by
  have E := claims hu A n c (by omega)
  simp only [claim,Bool.and_eq_true,Nat.beq_eq,Live.Radix.force_eq] at E
  rw [show d=q-n-c by omega]
  exact E.2

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Price large distinct-root states from two moment lookups.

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

namespace Ridge
open Invoice.Fast (Sheet)
variable {B H : Sheet}

def root (H : Sheet) (U : ℕ) (r : Bool) (n m x y : ℕ) :=
  Invoice.Fast.root (item H U r.toNat n x * item H U r.toNat m y)

theorem root_eq (hu : U=16 ∨ U=32) (A : Valid q B H) (r : Bool)
    (n m x y : ℕ) (e : n+x≤q) (f : m+y≤q) :
    root H U r n m x y =
      First.legs q 16 false false (Board.rate q B U r) (Board.rate q B U r) n m x y := by
  rw [root,power_eq hu A r n x e,power_eq hu A r m y f]
  rfl

def tail (H : Sheet) (U : ℕ) (d : Fin 4) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then 0 else
    Pair54.Flow.force (c + if d=2 then m else 0) fun x =>
    Pair54.Flow.force ((if d=2 then c else e) + (if d=2 then n else 0)) fun y =>
    (if d=2 then 3 else 4) * root H U false n m x y +
    12 * root H U true n m x y

def far (q : ℕ) (B : Sheet) (U : ℕ) (d : Fin 4) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then
    First.apartFee d (Board.rate q B U true) (Board.rate q B U true) n m c e else 0

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Restrict comparisons of the binomial prices to the prescribed total.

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

namespace First.Parts

theorem split_le {u v n : ℕ} {f g : Amount} (h : ∀ i j, i+j=n → f i j ≤ g i j) :
    split u v n f ≤ split u v n g := by
  rw [split_sum,split_sum]
  refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h _ _ ?_))
  have := mem_range.mp hi
  omega

theorem quad_le {p : Pop} {q : ℕ} {f g : Quad}
    (h : ∀ i j k l, i+j+k+l=q → f i j k l ≤ g i j k l) :
    quad p q f ≤ quad p q g := by
  unfold quad charges
  refine split_le fun a b hab => split_le fun i j hij => split_le fun k l hkl => h i j k l ?_
  omega

theorem quad_eq {p : Pop} {q : ℕ} {f g : Quad}
    (h : ∀ i j k l, i+j+k+l=q → f i j k l = g i j k l) :
    quad p q f = quad p q g :=
  Nat.le_antisymm (quad_le fun i j k l e => (h i j k l e).le)
    (quad_le fun i j k l e => (h i j k l e).ge)

theorem solo_eq {p : Pop} {q : ℕ} {f g : Three}
    (h : ∀ i j k, i+j+k=q → f i j k = g i j k) : solo p q f = solo p q g := by
  rw [←quad_solo,←quad_solo]
  exact quad_eq (fun i j k l e => h _ _ _ e)

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Decompose the common side charge at the active-count threshold.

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

namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (sideBase)
variable {B H : Sheet}

theorem split (hu : U=16 ∨ U=32) (A : Valid q B H) (d : Fin 4)
    (n m c e : ℕ) (h : n+m+c+e=q) :
    sideBase q d (Board.rate q B U true) (Board.rate q B U false) n m c e =
      tail H U d n m c e + far q B U d n m c e := by
  simp only [sideBase,tail,far,Live.Radix.force_eq]
  by_cases a : n=0 ∨ m=0
  · simp only [if_pos a,zero_add]
  rw [if_neg a,if_neg a,if_neg a]
  by_cases b : n≤7 ∧ m≤7
  · simp only [if_pos b,zero_add]
  simp only [if_neg b,add_zero]
  let x := c + if d=2 then m else 0
  let y := (if d=2 then c else e) + (if d=2 then n else 0)
  have ex : n+x≤q := by unfold x; split <;> omega
  have ey : m+y≤q := by unfold y; split <;> omega
  rw [root_eq hu A false n m x y ex ey,root_eq hu A true n m x y ex ey]

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the moment table across all active populations.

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

namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (mine others solo quad_eq quad_add solo_eq)
variable {B H : Sheet}

def own (q U : ℕ) (H : Sheet) :=
  solo (Live.weights U) q (fun n c _ => item H U 2 n c)

def pair (U : ℕ) (d : Fin 4) :=
  if d=2 then First.Parts.parallel U else First.Parts.separate U

def large (q U : ℕ) (H : Sheet) (d : Fin 4) :=
  First.Parts.quad (pair U d) q (tail H U d)

def other (q U : ℕ) (B : Sheet) (d : Fin 4) :=
  First.Parts.quad (pair U d) q (far q B U d)

theorem own_eq (hu : U=16 ∨ U=32) (A : Valid q B H) :
    mine q U B = own q U H := by
  apply solo_eq
  exact fun n c d e => (local_eq hu A n c d e).symm

theorem others_eq (hu : U=16 ∨ U=32) (A : Valid q B H) (d : Fin 4) :
    others q U B d = large q U H d + other q U B d := by
  rw [large,other,←quad_add]
  exact quad_eq (split hu A d)

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine all costs except the small distinct and joint terms.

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

namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (basePrice blend repeats)

def twice (U : ℕ) (f : Fin 4 → ℕ) :=
  if U=16 then 112*f 2 + 128*f 3 else 480*f 2 + 512*f 3

def wide (q U : ℕ) (H : Sheet) :=
  U*own q U H + twice U (large q U H)

def narrow (q U : ℕ) (B : Sheet) :=
  twice U (other q U B)

theorem base_eq (hu : U=16 ∨ U=32) {B H : Sheet} (A : Valid q B H) :
    basePrice q U B = wide q U H + narrow q U B := by
  simp only [basePrice,own_eq hu A,others_eq hu A]
  rcases hu with rfl|rfl <;>
    simp (config := {decide := true}) [wide,narrow,twice,repeats,blend] <;> ring

end Ridge

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Propose the coincident fare using certified profile data and the uniform upper tail.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def colliding (n : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let mut total := 0
  for u in [:n+1] do
    for v in Book.sparse Book.atlasF2 false n 0 16 u do
      let i := v%8
      let b := v/8%8
      let j := v/64%8
      let p := j+8*u+64*i
      let row := Book.sparse Book.atlasF2 false n 0 16 b
      let f := (row.find? fun w => w%512==p).getD 0
      if f > 0 then
        total := total+Invoice.Fast.Draft.up ((v/512)*(f/512))*(g u i*g b j)
  return Invoice.Fast.Draft.lower total (16^n*512^(2+n))

def fullRate (C : Mat) (n i j : ℕ) :=
  if n≤18 then Invoice.Fast.Draft.term (Computed.Draft.cell C n n) (Invoice.Fast.Draft.slot n i j)
  else Invoice.Fast.Draft.lower (2^176*binomial n i*binomial (n-i) j*3^j*12^(n-i-j)) (16^n)

def pairCost (C : Mat) (n : ℕ) (l : Bool) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let mut total := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let z := fullRate C n i j
      if z>0 then
        let p := if l then 1024*j+3 else 1024*(n-i-j)+12
        total := total+z*Invoice.Fast.Draft.lower (p*(g i j)^2) (1024*i+1)
  return Invoice.Fast.Draft.lower total (2^176)

theorem terminalMix : fullRate #[] 19 19 0 = 2^100 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Prepare two diagonal averages and one monotone scalar average.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

structure Moments where
  near : FlightsByRoot
  far : FlightsByRoot
  plain : FlightsByRoot

def baseRate (B : Mat) (q z x b c : ℕ) :=
  get512 B z (Board.slot q x b) c

def moments (B : Mat) (q z : ℕ) : Moments :=
  let v := baseRate B q (2*z)
  let w := baseRate B q (2*z+1)
  ⟨prepare q fun i j l => (v i j l)^2,prepare q fun i j l => (w i j l)^2,prepare q w⟩

def selfRate (C : Mat) (P : Moments) (n c d : ℕ) :=
  if n=0 then 0 else
    let f := passive P.plain c d
    if n≤7 then colliding n f
    else pairCost C n true (fun i j => Invoice.Fast.Draft.up (passive P.near c d i j)) +
      pairCost C n false f

theorem self_omitted (C : Mat) (P : Moments) (c d : ℕ) : selfRate C P 0 c d = 0 := by
  simp only [selfRate,eq_self,if_true]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Build six proposed moments from the shared checked pointwise rates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def ridge (B C : Mat) (q : ℕ) : Mat := Id.run do
  let mut out := Invoice.Fast.Draft.matrix 6 (q+1)
  for z in [:2] do
    let P := moments B q z
    for n in [:q+1] do
      for c in [:q-n+1] do
        let d := q-n-c
        let a := paid C n n (passive P.near c d)
        let b := paid C n n (passive P.far c d)
        let f := selfRate C P n c d
        out := Computed.Draft.inject out (3*z) n c a
        out := Computed.Draft.inject out (3*z+1) n c b
        out := Computed.Draft.inject out (3*z+2) n c f
  return out

elab "momentBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated ++ src.getId
  let B ← Invoice.Fast.Draft.loadGrid name
  let C ← Invoice.Fast.Draft.loadGrid `Pair54.Row.Live.High.Cache.start2
  let H := ridge B C q.getNat
  Pair54.Split.proofTable dst.getId (H.toList.map Array.toList)

theorem table_axes : Ridge.kind 32 2 = 5 ∧ Board.slot 28 1 1 = 30 := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. A weighted sum with two outcomes and a fixed count.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

structure Ratio where
  a : ℕ
  b : ℕ

namespace Ratio
variable (p : Ratio) (n : ℕ) (f g : ℕ → ℕ → ℕ)

def step (p : Ratio) (f : ℕ → ℕ → ℕ) (x y : ℕ) :=
  Live.High.Cache.times p.a (force (Nat.add x 1) fun z => f z y) +
  Live.High.Cache.times p.b (force (Nat.add y 1) (f x))

theorem step_eq (x y : ℕ) :
    p.step f x y = p.a*f (x+1) y + p.b*f x (y+1) := by
  simp only [step,Live.High.Cache.times,Live.High.Cache.brecT,Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq,
    cond_eq_ite,Nat.beq_eq]
  split_ifs <;> simp_all only [zero_mul,add_zero,zero_add]

def applyN (p : Ratio) (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) f (fun _ => p.step) n

def atN (p : Ratio) (n : ℕ) (f : ℕ → ℕ → ℕ) := p.applyN n f 0 0

theorem succ (p : Ratio) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    p.atN (n+1) f = p.atN n (p.step f) := by
  have E : p.applyN (n+1) f = p.applyN n (p.step f) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg p.step ih
  exact congrFun (congrFun E 0) 0

theorem add :
    p.atN n (fun x y => f x y + g x y) = p.atN n f + p.atN n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [succ,succ,succ,← ih]
    apply congrArg (p.atN n)
    funext x y
    simp only [step_eq]
    ring

theorem scale (k : ℕ) :
    p.atN n (fun x y => k * f x y) = k*p.atN n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [succ,succ,← ih]
    apply congrArg (p.atN n)
    funext x y
    simp only [step_eq]
    ring

theorem const (k : ℕ) : p.atN n (fun _ _ => k) = (p.a+p.b)^n*k := by
  induction n generalizing k with
  | zero => exact (one_mul k).symm.trans (by rw [pow_zero])
  | succ n ih =>
    rw [succ,show p.step (fun _ _ => k) = fun _ _ => p.a*k+p.b*k from
      funext fun _ => funext fun _ => step_eq _ _ _ _,ih,pow_succ]
    ring

theorem mono (h : ∀ x y, x+y=n → f x y ≤ g x y) :
    p.atN n f ≤ p.atN n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [succ,succ]
    apply ih
    intro x y he
    rw [step_eq,step_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _ (by omega)))
      (Nat.mul_le_mul_left _ (h _ _ (by omega)))

theorem through (m : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    p.atN n (fun x y => Fixed.roll m (F x y)) =
      Fixed.roll m fun i => p.atN n (fun x y => F x y i) := by
  induction m with
  | zero => exact (p.const n 0).trans (mul_zero _)
  | succ m ih =>
    simp only [Fixed.roll_eq,sum_range_succ] at ih ⊢
    rw [add,ih]

end Ratio

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Collapse the six root labels into three pairs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

def front (U : ℕ) : Ratio := ⟨Live.weights U 0,Live.weights U 1⟩
def rear (U : ℕ) : Ratio := ⟨Live.weights U 2 - (Live.weights U 0 + Live.weights U 1),32⟩

def lifted (U i j l : ℕ) (f : Root.Numbers) :=
  (front U).atN i fun x b => (front U).atN j fun y m =>
    (rear U).atN l fun c _ => f x b (j+c) y m (i+c)

theorem fold_atom (a : ℕ) (i j : Fin 4) (l : List Root.Atom) (f : Fin 4 → Fin 4 → ℕ) :
    Root.fold ((a,i,j)::l) f = a * f i j + Root.fold l f := by
  change cond (Nat.beq a 0) (Root.fold l f) (a * f i j + Root.fold l f) = _
  simp only [cond_eq_ite,Nat.beq_eq]
  split <;> simp_all

theorem bump_self (i : Fin 4) (x : ℕ) : Root.bump i i x = x+1 := by
  simp [Root.bump,Nat.add_comm,cond_eq_ite]

theorem bump_other {i j : Fin 4} (h : i ≠ j) (x : ℕ) : Root.bump i j x = x := by
  simp [Root.bump,cond_eq_ite,h,Fin.val_inj]

theorem explicit (U : ℕ) (f : Root.Numbers) (x b c y m z : ℕ) :
    Root.expand (Root.pairs U 2) f x b c y m z =
      ((front U).a * f (x+1) b c y m (z+1) + (front U).b * f x (b+1) c y m (z+1)) +
      ((front U).a * f x b (c+1) (y+1) m z + (front U).b * f x b (c+1) y (m+1) z) +
      ((rear U).a * f x b (c+1) y m (z+1) + (rear U).b * f x b c y m z) := by
  simp only [Root.expand,Root.pairs,if_neg (by decide : (2:Fin 4)≠0),
    if_neg (by decide : (2:Fin 4)≠1), if_true, fold_atom,
    Live.Radix.force_eq, bump_self,bump_other (by decide : (0:Fin 4) ≠ 1),
    bump_other (by decide : (0:Fin 4) ≠ 2),bump_other (by decide : (1:Fin 4) ≠ 0),
    bump_other (by decide : (1:Fin 4) ≠ 2),bump_other (by decide : (2:Fin 4) ≠ 0),
    bump_other (by decide : (2:Fin 4) ≠ 1),bump_other (by decide : (3:Fin 4) ≠ 0),
    bump_other (by decide : (3:Fin 4) ≠ 1),bump_other (by decide : (3:Fin 4) ≠ 2),
    show ∀ g, Root.fold [] g = 0 from fun _ => rfl,front,rear]
  ring

theorem step_fun (p : Ratio) (f : ℕ → ℕ → ℕ) :
    p.step f = fun x y => p.a*f (x+1) y + p.b*f x (y+1) :=
  funext fun _ => funext fun _ => p.step_eq f _ _

theorem split_step (U i j l : ℕ) (f : Root.Numbers) :
    lifted U i j l (Root.expand (Root.pairs U 2) f) =
    lifted U (i+1) j l f + lifted U i (j+1) l f + lifted U i j (l+1) f := by
  simp only [lifted,explicit,Ratio.succ,step_fun,Ratio.add,Ratio.scale,
    Nat.succ_add,Nat.add_succ,Nat.add_zero]

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Sum the two active classes before applying the common tariff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

abbrev Fee := ℕ → ℕ → ℕ → ℕ → ℕ

def dot (i : ℕ) (f g : Amount) := Rounded.area i fun x y => f x y * g x y

def cross (i j : ℕ) (A B : Amount) (C : Fee) :=
  dot i A fun x y => dot j B (C x y)

namespace Ratio
variable (p : Ratio) (n i j : ℕ) (A B : Amount) (C : Fee)

theorem area (F : ℕ → ℕ → Amount) :
    p.atN n (fun x y => Rounded.area i (F x y)) =
      Rounded.area i fun a b => p.atN n (fun x y => F x y a b) := by
  simp only [Rounded.area,through]

theorem dot_left (F : ℕ → ℕ → Amount) :
    p.atN n (fun x y => dot i (F x y) B) =
      dot i (fun a b => p.atN n (fun x y => F x y a b)) B := by
  simp only [dot,area]
  conv_lhs => arg 2; ext a b; arg 3; ext x y; rw [Nat.mul_comm]
  simp only [scale]
  apply congrArg (Rounded.area i)
  funext a b
  exact Nat.mul_comm _ _

theorem dot_right (F : ℕ → ℕ → Amount) :
    p.atN n (fun x y => dot i A (F x y)) =
      dot i A (fun a b => p.atN n (fun x y => F x y a b)) := by
  simp only [dot,area,scale]

theorem cross_first (F : ℕ → ℕ → Amount) :
    p.atN n (fun x y => cross i j (F x y) B C) =
      cross i j (fun a b => p.atN n (fun x y => F x y a b)) B C := by
  simp only [cross,dot_left]

theorem cross_second (F : ℕ → ℕ → Amount) :
    p.atN n (fun x y => cross i j A (F x y) C) =
      cross i j A (fun a b => p.atN n (fun x y => F x y a b)) C := by
  simp only [cross,dot_right,dot_left]

theorem cross_rest (F : ℕ → ℕ → Fee) :
    p.atN n (fun x y => cross i j A B (F x y)) =
      cross i j A B (fun a b r t => p.atN n (fun x y => F x y a b r t)) := by
  simp only [cross,dot_right]

end Ratio

def active (U : ℕ) (s : Bool) (n : ℕ) : Amount := fun a b =>
  (front U).atN n fun x y => rankCost U s false 1 x y a b

def passive (U : ℕ) (g : Group) (l : ℕ) : Fee := fun a b x y =>
  (rear U).atN l fun c d => meetCost g c d a b x y

def matrix (U : ℕ) (s t : Bool) (g : Group) (i j l : ℕ) :=
  cross i j (active U s i) (active U t j) (passive U g l)

theorem matrix_eq (U : ℕ) (s t : Bool) (g : Group) (i j l : ℕ) :
    (front U).atN i (fun x b => (front U).atN j fun y m =>
       (rear U).atN l fun c d =>
         cross i j (rankCost U s false 1 x b) (rankCost U t false 1 y m) (meetCost g c d))
    = matrix U s t g i j l := by
  simp only [Ratio.cross_rest,Ratio.cross_second,Ratio.cross_first]
  rfl

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Amortize integer rounding over one collapsed terminal state.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

def scale := rankDen * rankDen
def guard (U i j l : ℕ) :=
  ((rear U).a+(rear U).b)^l *
  (((front U).a+(front U).b)^j * (((front U).a+(front U).b)^i * scale))

theorem crop_bound (d x : ℕ) : d * Fixed.crop d x ≤ x + d := by
  rw [Nat.mul_comm,Fixed.crop]
  exact (Nat.div_mul_le_self (x+(d-1)) d).trans (by omega)

theorem terminal (U q : ℕ) (s t : Bool) (W : Prices) (i j l : ℕ) (ht : i + j + l = q) :
    scale * lifted U i j l (meeting U W q s t) ≤
      matrix U s t (W.shared s t) i j l + guard U i j l := by
  rw [← matrix_eq]
  let p := front U
  let r := rear U
  let v := fun x b y m c d =>
    cross i j (rankCost U s false 1 x b) (rankCost U t false 1 y m) (meetCost (W.shared s t) c d)
  have E : p.atN i (fun x b => p.atN j fun y m => r.atN l fun c d =>
      scale * meeting U W q s t x b (j+c) y m (i+c)) ≤
      p.atN i (fun x b => p.atN j fun y m => r.atN l fun c d => v x b y m c d + scale) := by
    refine p.mono i _ _ fun x b hx => p.mono j _ _ fun y m hy => r.mono l _ _ fun c d hc => ?_
    rw [meeting,meetScan_eq,show j+c-(y+m) = c by omega,show q-x-b-(j+c) = d by omega]
    unfold v
    rw [← hx,← hy]
    exact crop_bound _ _
  simp only [Ratio.add,Ratio.scale,Ratio.const] at E
  exact E

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Verify each sum on a triangle of active counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

abbrev Cube := ℕ → ℕ → ℕ → ℕ

def scan (w : Cube) (n : ℕ) :=
  Nat.rec (motive := fun _ => Cube) w (fun _ z i j l =>
    Nat.add (Nat.add (force (Nat.add i 1) fun x => z x j l)
      (force (Nat.add j 1) fun y => z i y l))
      (force (Nat.add l 1) (z i j))) n

def bill (U : ℕ) (s t : Bool) (g : Group) : Cube := fun i j l =>
  matrix U s t g i j l + guard U i j l

theorem estimate (U q : ℕ) (W : Prices) (s t : Bool) (w : Cube)
    (h : ∀ i j l, i+j+l=q → bill U s t (W.shared s t) i j l ≤ w i j l)
    (n i j l : ℕ) (e : i+j+l+n=q) :
    scale * lifted U i j l (Root.accumulate (Root.pairs U 2) (meeting U W q s t) n) ≤
      scan w n i j l := by
  induction n generalizing i j l with
  | zero => exact (terminal U q s t W i j l e).trans (h i j l e)
  | succ n ih =>
    change scale * lifted U i j l (Root.expand (Root.pairs U 2)
      (Root.accumulate (Root.pairs U 2) (meeting U W q s t) n)) ≤ _
    rw [split_step,Nat.mul_add,Nat.mul_add]
    simp only [scan,Live.Radix.force_eq,Nat.add_eq]
    exact Nat.add_le_add (Nat.add_le_add
      (ih (i+1) j l (by omega)) (ih i (j+1) l (by omega)))
      (ih i j (l+1) (by omega))

theorem single (U q : ℕ) (W : Prices) (s t : Bool) (w : Cube)
    (h : ∀ i j l, i+j+l=q → bill U s t (W.shared s t) i j l ≤ w i j l) :
    scale * run U q 2 (meeting U W q s t) ≤ scan w q 0 0 0 :=
  estimate U q W s t w h q 0 0 0 (by omega)

theorem charge (U q : ℕ) (W : Prices) (w : Bool → Bool → Cube)
    (h : ∀ s t i j l, i+j+l=q → bill U s t (W.shared s t) i j l ≤ w s t i j l)
    (b : ℕ) (e : blend U 2 (fun s t => scan (w s t) q 0 0 0) * 2^196 ≤
        scale * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U W q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < scale by decide)
  refine le_trans ?_ e
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [group,blend_2,blend_2]
  split
  · have H (s t : Bool) := single U q W s t (w s t) (h s t)
    linear_combination 40 * H false false + 30 * H false true + 30 * H true false + 12 * H true true
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (single _ _ _ _ _ _ (h false false))

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Share equal row lookups and skip zero coefficients.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

open Live.High.Cache (times)

def side (U : ℕ) (s : Bool) (n i j : ℕ) :=
  force n fun m => force i fun x => force j (active U s m x)

def block (U : ℕ) (g : Group) (l a x j : ℕ) :=
  (rear U).atN l fun c d => back (g a x) c d 0 j

def window (U : ℕ) (g : Group) (l : ℕ) : Fee := fun a b x y =>
  force l fun n => force a fun i => force x fun j => force (Nat.add b y) (block U g n i j)

def short (n : ℕ) (v f : Amount) :=
  Rounded.area n fun a b => force (v a b) fun w => times w (f a b)

theorem short_eq (n : ℕ) (v f : Amount) : short n v f = dot n v f := by
  apply congrArg (Rounded.area n)
  funext a b
  simp only [Live.Radix.force_eq,times,Live.High.Cache.brecT,cond_eq_ite,Nat.beq_eq,Nat.mul_eq]
  split <;> simp_all only [zero_mul]

def fast (U : ℕ) (s t : Bool) (g : Group) : Cube := fun i j l =>
  Nat.add (short i (side U s i) fun x b =>
    short j (side U t j) (window U g l x b)) (guard U i j l)

theorem fast_eq (U : ℕ) (s t : Bool) (g : Group) :
    fast U s t g = bill U s t g := by
  funext i j l
  simp only [fast,bill,short_eq,side,window,Live.Radix.force_eq,Nat.add_eq]
  rfl

theorem computed (U q : ℕ) (W : Prices) (b : ℕ)
    (e : blend U 2 (fun s t => scan (fast U s t (W.shared s t)) q 0 0 0) * 2^196 ≤
        scale * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U W q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) :=
  charge U q W _ (fun s t i j l _ => le_of_eq (by rw [fast_eq])) b e

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Charge at most one unit for rounding each background draw.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

def low (g : Amount) : Amount := fun i j =>
  g (i+1) j + 3*g i (j+1) + 12*g i j

def far (g : Amount) : Amount := fun i j =>
  4*g i (j+1) + 12*g i j

def background (g : Amount) (n m : ℕ) :=
  far^[m] (low^[n] g)

theorem rear_draw (g : Amount) (n m : ℕ) :
    background g n (m+1) = far (background g n m) :=
  Function.iterate_succ_apply' _ _ _

theorem front_draw (g : Amount) (n m : ℕ) :
    background g (n+1) m = low (background g n m) := by
  induction m with
  | zero => exact Function.iterate_succ_apply' _ _ _
  | succ m ih =>
    rw [rear_draw,ih,rear_draw]
    funext x y
    simp only [low,far]
    ring

theorem shift_low (g : Amount) (n x y : ℕ) :
    16 * back g (n+1) 0 x y ≤ low (back g n 0) x y + 16 := by
  exact crop_bound 16 _

theorem shift_far (g : Amount) (n m x y : ℕ) :
    16 * back g n (m+1) x y ≤ far (back g n m) x y + 16 := by
  exact crop_bound 16 _

theorem background_le (g : Amount) (n m x y : ℕ) :
    16^(n+m) * back g n m x y ≤ background g n m x y + 16^(n+m)*(n+m) := by
  induction m generalizing x y with
  | zero =>
    induction n generalizing x y with
    | zero => simp [background,back,Live.High.Cache.low,Live.High.Cache.outside]
    | succ n ih =>
      rw [front_draw,Nat.add_zero, pow_succ]
      simp only [Nat.add_zero] at ih
      unfold low
      have H := Nat.mul_le_mul_left (16^n) (shift_low g n x y)
      unfold low at H
      linear_combination H + ih (x+1) y + 3 * ih x (y+1) + 12 * ih x y
  | succ m ih =>
    rw [rear_draw,Nat.add_succ,Nat.succ_eq_add_one,pow_succ]
    unfold far
    have H := Nat.mul_le_mul_left (16^(n+m)) (shift_far g n m x y)
    unfold far at H
    linear_combination H + 4 * ih x (y+1) + 12 * ih x y

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Collapse the shared and distant draws into one three-term recurrence.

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

def push (p : Ratio) (f : Amount) : Amount := fun a b =>
  Nat.add (Nat.add (Nat.mul p.a (force (Nat.add a 1) fun i => f i b))
    (Nat.mul (3*p.a + 4*p.b) (force (Nat.add b 1) (f a))))
    (Nat.mul (12*(p.a+p.b)) (f a b))

def grid (p : Ratio) (g : Amount) (n : ℕ) :=
  Nat.rec (motive := fun _ => Amount) g (fun _ f => p.push f) n

theorem grid_eq (p : Ratio) (g : Amount) (n i j : ℕ) :
    p.atN n (fun c d => background g c d i j) = p.grid g n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [succ,step_fun]
    change _ = p.push (p.grid g n) i j
    simp only [front_draw,rear_draw,low,far,add,scale,ih,push,
      Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq]
    ring

def cap (p : Ratio) (g : Amount) (n i j : ℕ) :=
  p.grid g n i j + (p.a+p.b)^n * (16^n*n)

theorem atN_le (p : Ratio) (g : Amount) (n i j : ℕ) :
    16^n * p.atN n (fun c d => back g c d i j) ≤ p.cap g n i j := by
  rw [←scale,cap,←grid_eq,←const,←add]
  exact p.mono _ _ _ fun c d h => h ▸ background_le g c d i j

end Ratio

def pushPrice (U : ℕ) (g : Group) (l : ℕ) : Fee := fun a b x y =>
  force a fun i => force x fun j => force l fun n => force (Nat.add b y) fun z =>
    (rear U).cap (g i j) n 0 z

theorem force_le (U : ℕ) (g : Group) (l a b x y : ℕ) :
    16^l * passive U g l a b x y ≤ pushPrice U g l a b x y :=
  (rear U).atN_le (g a x) l 0 (b+y)

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Move the common background bound through both active weighted sums.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

theorem dot_scale (n k : ℕ) (g v : Amount) :
    dot n v (fun a b => k*g a b) = k*dot n v g := by
  simp only [dot,Rounded.area,Fixed.roll_eq,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _

theorem dot_add (n : ℕ) (v g h : Amount) :
    dot n v (fun a b => g a b + h a b) = dot n v g + dot n v h := by
  simp only [dot,Rounded.area,Fixed.roll_eq,Nat.mul_add,sum_add_distrib]

theorem dot_le (n : ℕ) (v g h : Amount) (e : ∀ i j, g i j ≤ h i j) :
    dot n v g ≤ dot n v h := by
  simp only [dot,Rounded.area,Fixed.roll_eq]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ (e i j)

theorem cross_le (n m : ℕ) (A B : Amount) (a b : Fee) (e : ∀ i j k l, a i j k l ≤ b i j k l) :
    cross n m A B a ≤ cross n m A B b :=
  dot_le _ _ _ _ fun i j => dot_le _ _ _ _ (e i j)

def frontValue (U : ℕ) (g : Group) (i j l : ℕ) :=
  short i (side U false i) fun x b =>
    short j (side U false j) (pushPrice U g l x b)

theorem frontValue_eq (U : ℕ) (g : Group) (i j l : ℕ) :
    frontValue U g i j l =
      cross i j (active U false i) (active U false j) (pushPrice U g l) := by
  simp only [frontValue,short_eq,side,Live.Radix.force_eq]
  rfl

theorem matrix_le (U : ℕ) (s t : Bool) (g : Group) (i j l : ℕ) :
    16^l * matrix U s t g i j l ≤ frontValue U g i j l := by
  have E := cross_le i j (active U false i) (active U false j)
    (fun a b x y => 16^l*passive U g l a b x y)
    (pushPrice U g l) (force_le U g l)
  simp only [cross,dot_scale] at E
  rw [frontValue_eq]
  exact E

def cell (U q : ℕ) (g : Group) : Cube := fun i j l =>
  16^(i+j) * frontValue U g i j l + 16^q * guard U i j l

theorem cell_le (U q : ℕ) (s t : Bool) (g : Group) (i j l : ℕ) (e : i+j+l=q) :
    16^q * bill U s t g i j l ≤ cell U q g i j l := by
  subst q
  rw [bill,cell,Nat.mul_add,pow_add, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (matrix_le U s t g i j l)) _

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine all four order choices before multiplying the row weights.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

def rolled (U q : ℕ) (g : Group) := scan (cell U q g) q 0 0 0

theorem scan_succ (w : Cube) (n i j l : ℕ) :
    scan w (n+1) i j l =
      scan w n (i+1) j l + scan w n i (j+1) l + scan w n i j (l+1) := rfl

theorem rolled_le (U q : ℕ) (W : Prices) (s t : Bool) :
    (16^q * scale) * run U q 2 (meeting U W q s t) ≤ rolled U q (W.shared s t) := by
  let g := W.shared s t
  have E (n i j l : ℕ) (e : i+j+l+n=q) :
      16^q * scan (bill U s t g) n i j l ≤ scan (cell U q g) n i j l := by
    induction n generalizing i j l with
    | zero => exact cell_le U q s t g i j l e
    | succ n ih =>
      rw [scan_succ,scan_succ,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add
        (ih (i+1) j l (by omega)) (ih i (j+1) l (by omega)))
        (ih i j (l+1) (by omega))
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (single U q W s t (bill U s t g) (fun _ _ _ _ => le_rfl))).trans
    (E q 0 0 0 (by omega))

def weighted (a b : ℕ) (g h : Group) : Group := fun i j l z =>
  Nat.add (Nat.mul a (g i j l z)) (Nat.mul b (h i j l z))

def bundle (g : Bool → Bool → Group) :=
  weighted 1 1 (weighted 40 30 (g false false) (g false true))
    (weighted 30 12 (g true false) (g true true))

theorem passive_mix (p : Ratio) (n : ℕ) (g h : Amount) (a b i j : ℕ) :
    p.grid (fun x y => a*g x y + b*h x y) n i j =
      a * p.grid g n i j + b * p.grid h n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    change p.push (p.grid _ n) i j = a * p.push (p.grid g n) i j + b * p.push (p.grid h n) i j
    simp only [Ratio.push,Live.Radix.force_eq,Nat.mul_eq,Nat.add_eq,ih]
    ring

def plane (U : ℕ) (g : Group) (i j l : ℕ) :=
  cross i j (active U false i) (active U false j)
    (fun x y n m => (rear U).grid (g x n) l 0 (y+m))

theorem plane_mix (U : ℕ) (g h : Group) (a b i j l : ℕ) :
    plane U (weighted a b g h) i j l =
      a*plane U g i j l + b*plane U h i j l := by
  have H (x n : ℕ) : weighted a b g h x n =
      fun k w => a * g x n k w + b * h x n k w := rfl
  simp only [plane,H,passive_mix,cross,dot_add,dot_scale]

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Use a single collapsed matrix with one allowance for all rounding.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

def rest (U l : ℕ) := ((rear U).a+(rear U).b)^l * (16^l*l)
def pad (U i j l : ℕ) :=
  cross i j (active U false i) (active U false j) (fun _ _ _ _ => rest U l)

theorem front_split (U : ℕ) (g : Group) (i j l : ℕ) :
    frontValue U g i j l = plane U g i j l + pad U i j l := by
  rw [frontValue_eq]
  have H (x y : ℕ) : pushPrice U g l x y =
      fun n m => (rear U).grid (g x n) l 0 (y+m) + rest U l := rfl
  simp only [plane,pad,cross,H,dot_add]

def boundCell (U q a : ℕ) (g : Group) : Cube := fun i j l =>
  16^(i+j) * (plane U g i j l + a * pad U i j l) + a * (16^q * guard U i j l)

theorem bound_one (U q : ℕ) (g : Group) : boundCell U q 1 g = cell U q g := by
  funext i j l
  simp only [boundCell,cell,front_split,one_mul]

theorem bound_all (q : ℕ) (g : Bool → Bool → Group) (n i j l : ℕ) :
    scan (boundCell 16 q 112 (bundle g)) n i j l =
    blend 16 2 (fun s t => scan (cell 16 q (g s t)) n i j l) := by
  induction n generalizing i j l with
  | zero =>
    change boundCell 16 q 112 (bundle g) i j l = blend 16 2 (fun s t => cell 16 q (g s t) i j l)
    simp only [blend_2,if_true,boundCell,bundle,plane_mix,cell,front_split]
    ring
  | succ n ih =>
    rw [scan_succ,ih,ih,ih]
    simp only [blend_2,if_true,scan_succ]
    ring

def combined (U : ℕ) (g : Bool → Bool → Group) :=
  if U=16 then bundle g else g false false

def tags (U : ℕ) := if U=16 then 112 else 1
def multiplicity (U : ℕ) := if U=16 then 1 else if U=32 then 480 else 1920
def total (U q : ℕ) (g : Bool → Bool → Group) :=
  multiplicity U * scan (boundCell U q (tags U) (combined U g)) q 0 0 0

theorem unroll (U q : ℕ) (g : Bool → Bool → Group) :
    total U q g = blend U 2 (fun s t => rolled U q (g s t)) := by
  by_cases hu : U=16
  · subst U
    simp only [total,multiplicity,tags,combined,if_true,one_mul,bound_all,rolled]
  simp only [total,multiplicity,tags,combined,if_neg hu,bound_one,blend_2,rolled]

theorem checked (U q : ℕ) (W : Prices) (b : ℕ)
    (e : total U q W.shared * 2^196 ≤ (16^q * scale) * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U W q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by positivity : 0 < 16^q) (show 0 < scale by decide))
  refine le_trans ?_ e
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [group,unroll,blend_2,blend_2]
  split
  · have H (s t : Bool) := rolled_le U q W s t
    linear_combination 40 * H false false + 30 * H false true + 30 * H true false + 12 * H true true
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (rolled_le _ _ _ _ _)

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Compute the second and third background draws with their actual support.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

open Live.High
open Invoice.Fast (Sheet)

def folded (q : ℕ) (Z : Sheet) (h d : ℕ) (p : Ranked.Point) :=
  force (p.1) fun x => force (p.2) fun n =>
    Cache.outside 1 8 (Cache.outside 2 16 (Cache.low 1 16 (Matched.table q Z) h) d) n x 0 0

theorem folded_eq (q : ℕ) (Z : Sheet) (h d : ℕ) :
    folded q Z h d = Matched.endingPrice (Matched.table q Z) h d := by
  funext p
  let V := Matched.table q Z
  change Cache.outside 1 8 (Cache.outside 2 16 (Cache.low 1 16 V h) d) p.2 p.1 0 0 =
    Up.draws (Live.traffic 2 3) 8 (Up.back 1 V h d) p.2 p.1 0 0
  rw [show Up.draws (Live.traffic 2 3) 8 (Up.back 1 V h d) p.2 =
      Cache.outside 1 8 (Up.back 1 V h d) p.2 from
    (Cache.outside_eq (by decide : (2:Fin 15).val < 14) _ _).symm]
  rw [Up.back,← Cache.outside_eq (by decide : (1:Fin 15).val < 14),
     ← Cache.low_eq (by decide : (1:Fin 15).val < 14)]
  rfl

def invoice (U : ℕ) (s t : Bool) (Z : Sheet) (x y z c d : ℕ) :=
  force (x+y+z+c+d) fun q => force (Matched.checkedWords U s t x y z) fun w =>
    Fixed.crop (Matched.denom x y z) (Matched.detect w (folded q Z c d))

theorem invoice_eq (U : ℕ) (s t : Bool) (Z : Sheet) (x y z c d : ℕ) :
    invoice U s t Z x y z c d = Matched.small Matched.checkedWords U s t Z x y z c d := by
  rw [invoice,Live.Radix.force_eq,Live.Radix.force_eq,folded_eq]
  rfl

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Restrict the matched prices to the short active rows.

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

def common (q U : ℕ) (Z : Sheet) (s t : Bool) : Group := fun x y z c =>
  if x=0 ∨ y=0 then 0 else
    force (q-x-y-z-c) fun d =>
      invoice U s t Z x y z c d +
      force (y+z) fun b => force (x+z) fun n => Rated.apart q Z U s t x b y n c d

def quoted (q U : ℕ) (Z M : Sheet) (s t : Bool) : Group :=
  gather fun x y z c =>
    if x+y+z ≤ 6 then common q U Z s t x y z c else
      Rated.near (Rated.store q U Z M) s x (y+z) c *
      Rated.near (Rated.store q U Z M) t y (x+z) c

theorem quote_eq (q U : ℕ) (Z M : Sheet) (T : Computed.Book) (s t : Bool) :
    (Rated.listed q U Z M T).shared s t = quoted q U Z M s t := by
  simp only [Rated.listed,Rated.chargeBook,quoted,gather_eq]
  funext x y z c
  simp only [Rated.combined]
  split
  next h =>
    change Rated.common q U Z s t x y z c = _
    rw [Rated.common,common]
    by_cases hz : x=0 ∨ y=0
    · rw [if_pos hz,if_pos (by omega)]
    rw [if_neg hz,if_neg (by omega)]
    simp only [Live.Radix.force_eq,invoice_eq,Matched.matched,Matched.billed,
      if_pos (show 0 < x ∧ 0 < y ∧ x+y+z ≤ 6 by omega)]
  rfl

theorem priced (U q : ℕ) (Z M : Sheet) (T : Computed.Book) (b : ℕ)
    (e : blend U 2 (fun s t => scan (fast U s t (quoted q U Z M s t)) q 0 0 0) * 2^196 ≤
        scale * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  apply computed
  simp only [quote_eq]
  exact e

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Evaluate the collapsed active counts with shared background draws.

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

def band (U l a : ℕ) (g : Group) : Fee := fun x y n m =>
  force x fun i => force n fun j => force l fun t => force (Nat.add y m) fun z =>
    Nat.add ((rear U).grid (g i j) t 0 z) (Nat.mul a (rest U t))

def efficient (U q a : ℕ) (g : Group) : Cube := fun i j l =>
  Nat.add (Nat.mul (16^(i+j)) (short i (side U false i) fun x y =>
    short j (side U false j) (band U l a g x y))) (a * (16^q * guard U i j l))

theorem efficient_eq (U q a : ℕ) (g : Group) :
    efficient U q a g = boundCell U q a g := by
  funext i j l
  have H (x y : ℕ) : band U l a g x y =
      fun n m => (rear U).grid (g x n) l 0 (y+m) + a * rest U l := rfl
  simp only [efficient,boundCell,short_eq,H,plane,pad,cross,dot_add,dot_scale,
    Nat.add_eq,Nat.mul_eq]
  rfl

def rate (U q : ℕ) (Z M : Sheet) :=
  multiplicity U * scan
    (efficient U q (tags U) (combined U (quoted q U Z M))) q 0 0 0

theorem rate_eq (U q : ℕ) (Z M : Sheet) (T : Computed.Book) :
    rate U q Z M = total U q (Rated.listed q U Z M T).shared := by
  have H : (Rated.listed q U Z M T).shared = quoted q U Z M :=
    funext fun _ => funext fun _ => quote_eq _ _ _ _ _ _ _
  rw [rate,H,efficient_eq]
  rfl

theorem quick (U q : ℕ) (Z M : Sheet) (T : Computed.Book) (b : ℕ)
    (e : rate U q Z M * 2^196 ≤ (16^q * scale) * (b * (U * (64^q * Fixed.two)))) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  exact checked U q _ b (by rw [← rate_eq]; exact e)

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Accumulate all coincident counts by polynomial multiplication.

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

def line (b U i x : ℕ) :=
  Fixed.roll (i-x+1) fun z => Nat.mul (side U false i x z) (Nat.pow b z)

def leaves (b U q : ℕ) (g : Group) (x v c : ℕ) :=
  Fixed.roll (q-x-v-c+1) fun z =>
    Nat.mul (Nat.add (g x v c z) (Nat.mul q (tags U))) (Nat.pow b (q-z))

def drive (p : Ratio) (b : ℕ) (f : ℕ → ℕ) (c : ℕ) :=
  Nat.add (Nat.mul p.a (force (Nat.add c 1) f))
    (Nat.mul (Nat.add (Nat.mul b (3*p.a+4*p.b)) (12*(p.a+p.b))) (f c))

def down (b U q : ℕ) (g : Group) (l x v : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (leaves b U q g x v)
    (fun _ f => drive (rear U) b f) l 0

def pay (b U q : ℕ) (g : Group) : Cube := fun i j l =>
  Nat.add (Nat.mul (16^(i+j)) (Fixed.roll (i+1) fun x =>
    unit (line b U i x) (Fixed.roll (j+1) fun v =>
      unit (line b U j v) (down b U q g l x v))))
    (Nat.mul (tags U * (16^q * guard U i j l)) (Nat.pow b q))

def pack (U q : ℕ) (g : Group) (b : ℕ) :=
  scan (pay b U q g) q 0 0 0

def base := 2^1152

def pass (U q cost : ℕ) (g : Group) : Bool :=
  let e := pack U q g
  (decide (e 1 < base)) &&
  decide (multiplicity U * ((e base % base^(q+1)) / base^q) * 2^196 ≤
      (16^q * scale) * (cost * (U * (64^q * Fixed.two))))

theorem factor : base > 0 := by decide +kernel

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Control the requested coefficient by the sum of all coefficients.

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

def Records (q a m v : ℕ) : Prop :=
  ∃ h, h*base^(q+1) + v*base^q ≤ a ∧ a ≤ h*base^(q+1) + m*base^q

namespace Records
variable {q a m v b n w : ℕ}

theorem exact_at (v q : ℕ) : Records q (v*base^q) v v := by
  exact ⟨0,by simp⟩

theorem add (e : Records q a m v) (f : Records q b n w) : Records q (a+b) (m+n) (v+w) := by
  obtain ⟨x,hx,jx⟩ := e
  obtain ⟨y,hy,jy⟩ := f
  refine ⟨x+y, ?_, ?_⟩
  · linear_combination hx+hy
  · linear_combination jx+jy

theorem mul (c : ℕ) (e : Records q a m v) : Records q (c*a) (c*m) (c*v) := by
  obtain ⟨x,hx,jx⟩ := e
  refine ⟨c*x, ?_, ?_⟩
  · linear_combination c*hx
  · linear_combination c*jx

theorem sum {a m v : ℕ → ℕ} (N : ℕ)
    (h : ∀ i, i<N → Records q (a i) (m i) (v i)) :
    Records q (∑ i ∈ range N, a i) (∑ i ∈ range N, m i) (∑ i ∈ range N, v i) := by
  induction N with
  | zero => simpa using exact_at 0 q
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

theorem extract (e : Records q a m v) (hm : m < base) :
    v ≤ a % base^(q+1) / base^q := by
  obtain ⟨x,hx,jx⟩ := e
  have A : x*base^(q+1) ≤ a := (Nat.le_add_right _ _).trans hx
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le A
  rw [hr] at hx jx ⊢
  have H := Nat.le_of_add_le_add_left jx
  have F : r < base^(q+1) := H.trans_lt (by
    rw [pow_succ]
    rw [Nat.mul_comm m]
    exact Nat.mul_lt_mul_of_pos_left hm (pow_pos factor _))
  rw [Nat.mul_comm x,Nat.mul_add_mod,Nat.mod_eq_of_lt F]
  exact (Nat.le_div_iff_mul_le (pow_pos factor _)).mpr (Nat.le_of_add_le_add_left hx)

end Records
end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Read a single reversed coefficient before summing the background draws.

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

theorem atom (v q z i : ℕ) (h : i ≤ q) :
    Records q (base^z * (v * base^(q-i))) v (if z=i then v else 0) := by
  rw [Nat.mul_left_comm,← pow_add]
  rcases lt_trichotomy z i with H | H | H
  · rw [if_neg (by omega)]
    refine ⟨0, by simp, ?_⟩
    rw [zero_mul,zero_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right factor (by omega))
  · rw [if_pos H,show z+(q-i)=q by omega]
    exact Records.exact_at _ _
  rw [if_neg (by omega),show z+(q-i) = (z-i-1)+(q+1) by omega,pow_add,← Nat.mul_assoc]
  exact ⟨v*base^(z-i-1),by simp⟩

theorem read (q z n : ℕ) (hz : z ≤ n) (hn : n ≤ q) (f : ℕ → ℕ) :
    Records q (base^z * (∑ i ∈ range (n+1), f i * base^(q-i)))
      (∑ i ∈ range (n+1), f i) (f z) := by
  rw [mul_sum]
  have E := Records.sum (q:=q)
    (a:=fun i => base^z * (f i * base^(q-i))) (m:=f)
    (v:=fun i => if z=i then f i else 0) (n+1)
    (fun i hi => atom (f i) q z i (by omega))
  simpa only [sum_ite_eq, if_pos (show z ∈ range (n+1) from mem_range.mpr (by omega))] using E

theorem read_leaves (q z U x v c : ℕ) (h : x+v+c+z ≤ q) (g : Group) :
    Records q (base^z * leaves base U q g x v c) (leaves 1 U q g x v c)
      (g x v c z + q*tags U) := by
  simp only [leaves,Fixed.roll_eq,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,one_pow,mul_one]
  exact read q z (q-x-v-c) (by omega) (by omega) (fun i => g x v c i + q*tags U)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Transport a coefficient through one draw and through the whole suffix.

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

def wheels (b U q : ℕ) (g : Group) (x v l : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (leaves b U q g x v)
    (fun _ f => drive (rear U) b f) l

theorem transport (p : Ratio) (z c q m : ℕ) (a w : ℕ → ℕ) (f : Amount)
    (e : Records q (base^z*a (c+1)) (w (c+1)) (f (c+1) z + m))
    (h : Records q (base^(z+1)*a c) (w c) (f c (z+1) + m))
    (s : Records q (base^z*a c) (w c) (f c z + m)) :
    Records q (base^z * drive p base a c) (drive p 1 w c)
      (p.push f c z + (16*(p.a+p.b))*m) := by
  have E := (e.mul p.a).add ((h.mul (3*p.a+4*p.b)).add (s.mul (12*(p.a+p.b))))
  simp only [drive,Ratio.push,Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq]
  rw [pow_succ] at E
  convert E using 1 <;> ring

theorem roll (U q x v l c z : ℕ) (g : Group) (h : x+v+l+c+z ≤ q) :
    Records q (base^z * wheels base U q g x v l c) (wheels 1 U q g x v l c)
      ((rear U).grid (g x v) l c z + (16*((rear U).a+(rear U).b))^l*(q*tags U)) := by
  induction l generalizing c z with
  | zero =>
    rw [pow_zero,one_mul]
    exact read_leaves q z U x v c (by omega) g
  | succ l ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact transport (rear U) z c q _ _ _ ((rear U).grid (g x v) l)
      (ih (c+1) z (by omega)) (ih c (z+1) (by omega)) (ih c z (by omega))

theorem credit (q a m v w : ℕ) (h : Records q a m v) (e : w ≤ v) : Records q a m w := by
  obtain ⟨k,E,F⟩ := h
  exact ⟨k,le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _) E,F⟩

theorem down_ok (U q x v l z : ℕ) (g : Group) (h : x+v+l+z ≤ q) :
    Records q (base^z * down base U q g l x v) (down 1 U q g l x v)
      ((rear U).grid (g x v) l 0 z + tags U*rest U l) := by
  refine credit _ _ _ _ _ (roll U q x v l 0 z g (by omega)) (Nat.add_le_add_left ?_ _)
  rw [rest,mul_pow]
  calc
    _ = (16^l * ((rear U).a+(rear U).b)^l) * (l*tags U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Multiply the packed coefficients from both active populations.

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

def select (b U i : ℕ) (f : ℕ → ℕ) :=
  Fixed.roll (i+1) fun x => unit (line b U i x) (f x)

theorem take_row (U q i z : ℕ) (a w : ℕ → ℕ) (f : Amount)
    (h : ∀ x y, x+y ≤ i → Records q (base^(z+y) * a x) (w x) (f x y)) :
    Records q (base^z * select base U i a) (select 1 U i w)
      (short i (side U false i) f) := by
  simp only [select,short_eq,dot,Rounded.area,line,Fixed.roll_eq,unit_eq,Nat.mul_eq,
    Nat.pow_eq,one_pow,mul_one,sum_mul,mul_sum]
  apply Records.sum
  intro x hx
  rw [show i+1-x=i-x+1 by omega]
  apply Records.sum
  intro y hy
  convert (h x y (by omega)).mul (side U false i x y) using 1
  rw [pow_add]
  ring

theorem cell_ok (U q i j l : ℕ) (g : Group) (h : i+j+l=q) :
    Records q (pay base U q g i j l) (pay 1 U q g i j l) (efficient U q (tags U) g i j l) := by
  have E := take_row U q i 0
    (fun x => select base U j (down base U q g l x))
    (fun x => select 1 U j (down 1 U q g l x))
    (fun x y => short j (side U false j) (band U l (tags U) g x y))
    (fun x y hx => take_row U q j (0+y)
      (down base U q g l x) (down 1 U q g l x) (band U l (tags U) g x y)
      (fun v r hv => by
        rw [zero_add]
        exact down_ok U q x v l (y+r) g (by omega)))
  rw [pow_zero,one_mul] at E
  have P := (E.mul (16^(i+j))).add (Records.exact_at (tags U*(16^q*guard U i j l)) q)
  simp only [pay,efficient,Nat.pow_eq,Nat.mul_eq,Nat.add_eq,one_pow,mul_one]
  exact P

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check the requested root charge with a single coefficient and a mass bound.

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

theorem packed_cost (U q : ℕ) (g : Group) :
    Records q (pack U q g base) (pack U q g 1) (scan (efficient U q (tags U) g) q 0 0 0) := by
  have E (n i j l : ℕ) (h : i+j+l+n=q) :
      Records q (scan (pay base U q g) n i j l) (scan (pay 1 U q g) n i j l)
        (scan (efficient U q (tags U) g) n i j l) := by
    induction n generalizing i j l with
    | zero => exact cell_ok U q i j l g h
    | succ n ih =>
      rw [scan_succ,scan_succ,scan_succ]
      exact ((ih (i+1) j l (by omega)).add (ih i (j+1) l (by omega))).add
        (ih i j (l+1) (by omega))
  exact E q 0 0 0 (by omega)

theorem upper (U q b : ℕ) (g : Group) (e : pass U q b g = true) :
    multiplicity U * scan (efficient U q (tags U) g) q 0 0 0 * 2^196 ≤
      (16^q * scale) * (b * (U * (64^q * Fixed.two))) := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at e
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((packed_cost U q g).extract e.1))) e.2

theorem check (U q : ℕ) (Z M : Sheet) (T : Computed.Book) (b : ℕ)
    (e : pass U q b (combined U (quoted q U Z M)) = true) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) :=
  quick U q Z M T b (upper _ _ _ _ e)

end Pack

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Propose the two weighted tables for the small common populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
section
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Y

namespace Plan
open Lean
open Rated.Plan (Coefficients two)
open Invoice.Fast.Draft (Grid Mat up)

def matched (C : Coefficients) (U n x y c d : ℕ) (s t : Bool) : ℕ := Id.run do
  let w := Matched.checkedWords U s t x y (n-x-y)
  let mut total := 0
  for i in [:49] do
    let a : ℕ := (w >>> (104*i)) &&& (2^104-1)
    if a>0 then total := total+a*Rated.Plan.passive C.full c (d+i/7) (i%7) 0
  return Invoice.Fast.Draft.lower total (16^n * 512^(2+x+y))

def farther (C : Coefficients) (n x c d u : ℕ) :=
  two C u n x fun i j =>
    let g := Rated.Plan.passive C.far c d i j
    Invoice.Fast.Draft.lower ((1024*(n-i-j)+14)*g*g) (1024*i+1)

def nearer (C : Coefficients) (n x y c d u v : ℕ) : ℕ := Id.run do
  let h := fun i j => up (Rated.Plan.passive C.close c d i j)
  let mut total := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let f := up (Rated.Plan.fee C u n x i j * Rated.Plan.fee C v n y j i)
      if f > 0 then total := total + f*h i j*h j i
  return Invoice.Fast.Draft.lower total (2^176)

def pos (n x y : ℕ) := (n-2)*25+(x-1)*5+(y-1)

def shares (C : Coefficients) (n x y c d : ℕ) :=
  let f := fun u v =>
    matched C (if u=2 then 32 else 16) n x y c d (u==1) (v==1) +
      (nearer C n x y c d u v + up (farther C n x c d u * farther C n y c d v))
  (40*f 0 0+30*f 0 1+30*f 1 0+12*f 1 1,f 2 2)

def draft (q : ℕ) (C : Coefficients) : Mat := Id.run do
  let mut out := Invoice.Fast.Draft.matrix 2 125
  for n in [2:7] do
    for x in [1:n] do
      for y in [1:n-x+1] do
        for c in [:q-n+1] do
          let (a,b) := shares C n x y c (q-n-c)
          out := Invoice.Fast.Draft.put out 0 (pos n x y) c a
          out := Invoice.Fast.Draft.put out 1 (pos n x y) c b
  return out

elab "commonBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast ++ src.getId
  let M : Grid := ⟨q.getNat,false,false,false,← Invoice.Fast.Draft.loadGrid name⟩
  let C ← Rated.Plan.build M
  Pair54.Split.proofTable dst.getId ((draft M.q C).toList.map Array.toList)

theorem position_range : pos 6 5 1 < 125 ∧ pos 6 1 5 < 125 := by decide +kernel

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certify the entries against the original small-population expressions.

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
namespace Plan

def bill (V : Sheet) (U x y z c : ℕ) :=
  if x=0 ∨ y=0 then 0 else
    Invoice.Fast.extract V (if U=16 then 0 else 1) (pos (x+y+z) x y) c

def rung (q : ℕ) (Z V : Sheet) (U n : ℕ) :=
  Fixed.all (n+1) fun x => Fixed.all (n+1-x) fun y =>
    force (n-x-y) fun z => Fixed.all (q+1-n) fun c =>
      Nat.beq (bill V U x y z c) (combined U (common q U Z) x y z c)

def Witness (q : ℕ) (Z V : Sheet) :=
  ∀ U, U=16 ∨ U=32 → ∀ n, n≤6 → rung q Z V U n = true

theorem confirm {q U x y z c : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : U=16 ∨ U=32) (h : x+y+z ≤ 6) (e : x+y+z+c ≤ q) :
    bill V U x y z c = combined U (common q U Z) x y z c := by
  have K := Fixed.all_true (E U hu _ h) (show x<x+y+z+1 by omega)
  have L := Fixed.all_true K (show y<x+y+z+1-x by omega)
  simp only [Live.Radix.force_eq,show x+y+z-x-y=z by omega] at L
  have F := Fixed.all_true L (show c < q+1-(x+y+z) by omega)
  exact Nat.eq_of_beq_eq_true F

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Substitute the verified small table only on its certified domain.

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
namespace Plan

def cached (q U : ℕ) (Z M V : Sheet) : Group := fun x y z c =>
  if x+y+z ≤ 6 ∧ x+y+z+c ≤ q then bill V U x y z c
  else combined U (quoted q U Z M) x y z c

theorem quote_low (q U : ℕ) (Z M : Sheet) (s t : Bool) (x y z c : ℕ) (e : x+y+z ≤ 6) :
    quoted q U Z M s t x y z c = common q U Z s t x y z c := by
  simp only [quoted,gather_eq,if_pos e]


theorem broad_rank (x y i j : ℕ) :
    rankCost 32 false true 2 x y i j = rankCost 64 false true 2 x y i j := by
  have E : Live.High.Cache.grid 32 2 false = Live.High.Cache.grid 64 2 false := rfl
  simp only [rankCost,rankGrid,if_true,E]

theorem broad (q x y z c : ℕ) (Z : Sheet) :
    common q 32 Z false false x y z c = common q 64 Z false false x y z c := by
  have E : Matched.checkedWords 32 = Matched.checkedWords 64 := rfl
  simp only [common,invoice,E,Rated.apart,Rated.jointRate,Rated.farRate,Rounded.skew,broad_rank]

theorem choose_low (q U : ℕ) (Z M : Sheet) (x y z c : ℕ) (h : x+y+z ≤ 6) :
    combined U (common q U Z) x y z c = combined U (quoted q U Z M) x y z c := by
  simp only [combined]
  split <;> simp only [bundle,weighted,quote_low _ _ _ _ _ _ _ _ _ _ h]

theorem broad64 (q x y z c : ℕ) (Z : Sheet) :
    combined 32 (common q 32 Z) x y z c = combined 64 (common q 64 Z) x y z c := by
  simp (config := {decide := true}) only [combined,if_false,broad]

theorem same {q U : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : Pair54.Lane.Route U) (M : Sheet) :
    cached q U Z M V = combined U (quoted q U Z M) := by
  funext x y z c
  rw [cached]
  split
  next h =>
    rcases hu with rfl|rfl|rfl
    · rw [confirm E (.inl rfl) h.1 h.2]
      exact choose_low _ _ _ _ _ _ _ _ h.1
    · rw [confirm E (.inr rfl) h.1 h.2]
      exact choose_low _ _ _ _ _ _ _ _ h.1
    · have R : bill V 64 x y z c = bill V 32 x y z c := by
        simp (config := {decide := true}) only [bill,if_false]
      exact R.trans ((confirm E (.inr rfl) h.1 h.2).trans
        ((broad64 q x y z c Z).trans (choose_low q 64 Z M x y z c h.1)))
  rfl

theorem price {U q : ℕ} {Z V : Sheet} (E : Witness q Z V)
    (hu : Pair54.Lane.Route U) (M : Sheet) (T : Computed.Book) (b : ℕ)
    (e : Pack.pass U q b (cached q U Z M V) = true) :
    group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤ b * (U * (64^q * Fixed.two)) := by
  rw [same E hu M] at e
  exact Pack.check U q Z M T b e

end Plan

end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
