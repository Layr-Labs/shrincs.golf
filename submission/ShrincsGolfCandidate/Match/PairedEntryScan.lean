import ShrincsGolfCandidate.Match.PairedEntryProofs
import ShrincsGolfCandidate.Match.PairedGrossInvoice

-- 2026-12-19, Kasimir. Evaluate the sparse moment sums after decoding their four coordinates.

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

namespace Book
open Pair54.Flow (force)

def readWords (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (L : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun v _ n =>
    Nat.add (force (Nat.mod v 8) fun i =>
      force (Nat.mod (Nat.div v 8) 8) fun y =>
        force (Nat.mod (Nat.div v 64) 8) (g u i y)) n) L

def travel (L : BatchRows) (r : Bool) (x b k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  Fixed.roll (x+b+1) fun u => readWords u g (sparse L r x b k u)

theorem readWords_eq (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) (L : List ℕ) :
    readWords u g L = (L.map fun v => f (unpack u v)).sum := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [readWords,Live.Radix.force_eq,e]
    rfl

theorem travel_eq (L : BatchRows) (r : Bool) (x b k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    travel L r x b k g = scan L r x b k f := by
  rw [travel,Fixed.roll_eq,scan]
  exact sum_congr rfl fun u _ => readWords_eq _ _ _ e _

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Evaluate the paired conditional means by their scalar fields.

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

namespace Book
open Pair54.Flow (force)

def digit (L : BatchRows) (r : Bool) (x b k u i v j : ℕ) :=
  Live.End.field 128 (pull L r x b k u)
    (Nat.add (Nat.add i (Nat.mul 8 v)) (Nat.mul 64 j))

def symmetric (L : BatchRows) (r l : Bool) (x b : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  travel L r x b (label l) fun u i v j =>
    force (Invoice.Fast.root (Nat.mul (digit L r x b (label l) u i v j)
      (digit L r x b (label l) v j u i))) fun a =>
        cond (Nat.beq a 0) 0 (Nat.mul a (g u i v j))

theorem symmetric_eq (L : BatchRows) (r l : Bool) (x b : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ) (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    symmetric L r l x b g = paired L r l x b f := by
  apply travel_eq
  intro u i v j
  simp only [Live.Radix.force_eq,e,cond_eq_ite,Nat.beq_eq]
  change (if pairCost L r l x b ![u,i,v,j] = 0 then 0 else
    pairCost L r l x b ![u,i,v,j] * f ![u,i,v,j]) = _
  split_ifs with h
  · rw [h,zero_mul]
  rfl

def squareScan (L : BatchRows) (r l : Bool) (x b : ℕ) (g : Amount) :=
  symmetric L r l x b (fun u i v j => Nat.mul (g u i) (g v j))

theorem squareScan_eq (L : BatchRows) (r l : Bool) (x b : ℕ) (g : Amount) :
    squareScan L r l x b g = bothPrice L r l x b g := by
  exact symmetric_eq L r l x b _ _ (fun _ _ _ _ => rfl)

end Book

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share each passive sum over the symmetric second-leaf contributions.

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

namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
open Pair54.Flow (force)

def sums (q : ℕ) (Z : Sheet) (U : ℕ) (s l : Bool) (x b c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 x b)
    (Book.squareScan (choice U s) true l x b (factors q Z l c d))

def pairSums (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  if 0 < x ∧ x+b ≤ 5 then sums q Z U s true x b c d + sums q Z U s false x b c d
  else away q Z U s s x b x b c d

noncomputable def quickSelf (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) : Table := fun x b c =>
  if x = 0 ∧ b < 16 then 0 else
    axis true U q s (tab q Z flag) x b c +
    force (q-x-b-c) (pairSums q Z U s x b c)

theorem quickSelf_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) :
    quickSelf q Z U s flag = selfCost q Z U s flag := by
  funext x b c
  simp only [quickSelf,selfCost,Live.Radix.force_eq,pairSums,sums,
    Book.squareScan_eq,sameAway,sameCells]

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Normalize the arguments of the shared price functions for reuse in the kernel.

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

namespace First
open Pair54.Flow (force)
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)

def tabulate (f : Table) : Table := fun x b c =>
  force x fun a => force b fun i => force c (f a i)

def pairs (g : Joined) : Joined := fun x y n m h =>
  force x fun a => force y fun b =>
    force n fun i => force m fun j => force h (g a b i j)

def gather (g : Group) : Group := fun x y z c =>
  force x fun a => force y fun b =>
    force z fun i => force c (g a b i)

theorem tabulate_eq (f : Table) : tabulate f = f := by
  funext x b c
  simp only [tabulate,Live.Radix.force_eq]

theorem pairs_eq (g : Joined) : pairs g = g := by
  funext a b i j h
  simp only [pairs,Live.Radix.force_eq]

theorem gather_eq (g : Group) : gather g = g := by
  funext a b i j
  simp only [gather,Live.Radix.force_eq]

noncomputable def quickNear (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) : Table :=
  tabulate fun x b c => Invoice.Fast.root (Rounded.quickSelf q Z U s false x b c)

noncomputable def built (q U : ℕ) (Z : Sheet) (T : Computed.Book) : Prices :=
  let n := quickNear q Z U
  ⟨fun s => tabulate (Rounded.quickSelf q Z U s false),
   fun s => tabulate (Rounded.quickSelf q Z U s true),
   fun s => tabulate (Rounded.robust q T U s (n s)),
   n,fun s t => pairs (Rounded.detour q T U s t (n s) (n t)),
   fun s t => gather (together q Z U s t)⟩

theorem built_eq (q U : ℕ) (Z : Sheet) (T : Computed.Book) :
    built q U Z T = proposed q U Z T := by
  have e : quickNear q Z U = Rounded.nearTable q Z U := by
    funext s
    simp only [quickNear,tabulate_eq,Rounded.quickSelf_eq]
    rfl
  simp only [built,proposed,e,tabulate_eq,pairs_eq,gather_eq,
    Rounded.quickSelf_eq]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Compute both conditional active sums on the direct population.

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

namespace First
open Pair54.Flow (force)
open Book

abbrev Cells := ℕ → ℕ → ℕ → ℕ → ℕ

def visible (n : ℕ) (y : Spot) (g : Cells) :=
  let k := (representative false y).val
  travel atlasF1 false n 0 k fun a i b j =>
    force (Book.digit atlasF1 false n 0 k a i b j) fun v =>
      cond (Nat.beq v 0) 0 (Nat.mul v (g a i b j))

theorem visible_eq (n : ℕ) (y : Spot) (g : Cells) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    visible n y g = oneLeaf n 0 y f := by
  apply travel_eq
  intro u i v j
  simp only [Live.Radix.force_eq,e,cond_eq_ite,Nat.beq_eq]
  let k := (representative false y).val
  change (if Book.value atlasF1 false n 0 k ![u,i,v,j] = 0 then 0 else
    Book.value atlasF1 false n 0 k ![u,i,v,j] * f ![u,i,v,j]) = _
  split_ifs with h
  · rw [h,zero_mul]
  rfl

abbrev PairCells := ℕ → ℕ → ℕ → ℕ → Cells

def separateScan (n m : ℕ) (y : Spot) (g : PairCells) :=
  visible n y (fun a i b j => visible m y (g a i b j))

theorem separateScan_eq (n m : ℕ) (y : Spot) (g : PairCells) (f : Pop → Pop → ℕ)
    (e : ∀ a i b j c k d l, g a i b j c k d l = f ![a,i,b,j] ![c,k,d,l]) :
    separateScan n m y g = twice n m y f := by
  apply visible_eq
  intro a i b j
  exact visible_eq _ _ _ _ (e a i b j)

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Force each shifted far-side average before pairing the conditional sums.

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

namespace First
open Pair54.Flow (force)
open Live.High.Up (Table)

def shifted (d : Fin 4) (F : Table) (c e x i v j : ℕ) :=
  force (otherHit d v) fun u => force (i+otherSide d v j) (back (F x) c e u)

def apartScan (d : Fin 4) (F G : Table) (n m c e r k : ℕ) (y : Spot) :=
  separateScan n m y fun a i b j u l v z =>
    Nat.mul (shifted d F c e a i v z) (shifted d G r k u l b j)

def twoSides (d : Fin 4) (F G : Table) (n m c e r k : ℕ) :=
  Fixed.crop (Book.rowDen 1 n 0*Book.rowDen 1 m 0)
    (farKey (apartScan d F G n m c e r k))

def apartFee (d : Fin 4) (F G : Table) (n m c e : ℕ) :=
  if d=2 then twoSides d F G n m c e c e else twoSides d F G n m c e e c

theorem apartScan_eq (d : Fin 4) (F G : Table) (n m c e r k : ℕ) :
    apartScan d F G n m c e r k = apartCost d F G n m c e r k := by
  funext y
  apply separateScan_eq
  intro a i b j u l v z
  simp only [shifted,Live.Radix.force_eq]
  rfl

theorem apartFee_eq (d : Fin 4) (F G : Table) (n m c e : ℕ) :
    apartFee d F G n m c e = priceFar d F G n m c e := by
  simp only [apartFee,twoSides,apartScan_eq,priceFar,farTotal]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Index the near-leaf invoice by the combined active count and opposite exact hits.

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

namespace First
open Pair54.Flow (force)

def consistent (l : Bool) (g : Joined) (c e x y a b r : ℕ) :=
  Residue.invoice l c e fun i j h =>
    let left := a+i
    let right := b+j
    g x left y right (r+h-left-right)

def closeScan (d : Fin 4) (g : Joined) (n m c e : ℕ) (y : Spot) :=
  separateScan n m y fun x i b _ u j a _ =>
    force (otherHit d a) fun r => force (otherHit d b) fun s =>
    force (Nat.add i j) (consistent (parallel d) g c e x u r s)

def closeFee (d : Fin 4) (g : Joined) (n m c e : ℕ) :=
  Fixed.crop (Book.rowDen 1 n 0*Book.rowDen 1 m 0)
    (closeKey d (closeScan d g n m c e))

theorem closeScan_eq (d : Fin 4) (g : Joined) (n m c e : ℕ) :
    closeScan d g n m c e = fun y => twice n m y (closeSlots d g c e) := by
  funext y
  apply separateScan_eq
  intro x i b l u j a k
  simp only [Live.Radix.force_eq]
  rfl

theorem closeFee_eq (d : Fin 4) (g : Joined) (n m c e : ℕ) :
    closeFee d g n m c e = closeTotal d g n m c e := by
  simp only [closeFee,closeTotal,closeScan_eq]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reuse the paired conditional scan on the same initial group.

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

namespace First
open Pair54.Flow (force)
open Live.High.Up (Table)

def sameScan (g : Joined) (n c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 n 0)
    (Book.symmetric Book.atlasF2 false true n 0 fun a i b _ =>
      Residue.invoice true c d (fun x y l => g a x b y (i+l-x-b-y)))

def sameBill (U : ℕ) (s : Bool) (F N : Table) (g : Joined) (n c d : ℕ) :=
  if n=0 then 0 else
    (if n ≤ 7 then sameScan g n c d else tailNear U s N n c d) +
    if n ≤ 7 then Fixed.crop (Book.rowDen 2 n 0)
      (Book.squareScan Book.atlasF2 false false n 0 (farPay F c d))
    else Rounded.estimate U s false false n 0 (farPay F c d)

def sameFee (U : ℕ) (W : Prices) (s : Bool) (x b c d : ℕ) :=
  force (x+b) fun n => force d (sameBill U s (W.far s) (W.near s) (W.joint s s) n c)

theorem sameScan_eq (g : Joined) (n c d : ℕ) : sameScan g n c d = ownPrice g n c d := by
  apply congrArg (Fixed.crop (Book.rowDen 2 n 0))
  exact Book.symmetric_eq _ _ _ _ _ _ _ (fun _ _ _ _ => rfl)

theorem sameBill_eq (U : ℕ) (s : Bool) (F N : Table) (g : Joined) (n c d : ℕ) :
    sameBill U s F N g n c d = selfBill U s F N g n c d := by
  simp only [sameBill,selfBill,selfFar,sameScan_eq,Book.squareScan_eq]

theorem sameFee_eq (U : ℕ) (W : Prices) (s : Bool) (x b c d : ℕ) :
    sameFee U W s x b c d = repeated U W s x b c d := by
  simp only [sameFee,Live.Radix.force_eq,sameBill_eq,repeated]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the scalar scans for both types of distinct active sets.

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

namespace First
open Pair54.Flow (force)
open Live.High.Up (Table)

noncomputable def feeAt (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0
  else if n ≤ 7 ∧ m ≤ 7 then closeFee d (W.joint s t) n m c e +
    apartFee d (W.far s) (W.far t) n m c e
  else
    let x := c + (if d=2 then m else 0)
    let y := (if d=2 then c else e) + (if d=2 then n else 0)
    (if d=2 then 3 else 4) * legs q U s t (W.near s) (W.near t) n m x y +
    12 * legs q U s t (W.far s) (W.far t) n m x y

theorem feeAt_eq (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4) (n m c e : ℕ) :
    feeAt q U W s t d n m c e = fee q U W s t d n m c e := by
  simp only [feeAt,fee,zoneLow,zonePrice,closeFee_eq,apartFee_eq]
  split_ifs <;> simp only [Nat.zero_add]

noncomputable def scanFee (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4) (n m c e : ℕ) :=
  force n fun a => force m fun b => force c fun i => force e (feeAt q U W s t d a b i)

theorem scanFee_eq (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4) (n m c e : ℕ) :
    scanFee q U W s t d n m c e = fee q U W s t d n m c e := by
  simp only [scanFee,Live.Radix.force_eq,feeAt_eq]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Skip zero rank cells when summing the common first leaf.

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

namespace First
open Pair54.Flow (force)

def terms (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :=
  Rounded.area (x+b) fun i j =>
    force (rankCost U s false 1 x b i j) fun k =>
      cond (Nat.beq k 0) 0 (Nat.mul k (g i j))

def combinedCost (g : Group) (c d x j y l : ℕ) :=
  force (Nat.add j l) (back (g x y) c d 0)

def meetScan (U : ℕ) (s t : Bool) (g : Group) (x b n m c d : ℕ) :=
  terms U s x b fun i j => terms U t n m (combinedCost g c d i j)

theorem terms_eq (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :
    terms U s x b g = unitPrice U s x b g := by
  apply congrArg (Rounded.area (x+b))
  funext i j
  simp only [Live.Radix.force_eq,cond_eq_ite,Nat.beq_eq,Nat.mul_eq]
  split_ifs with h
  · rw [h,zero_mul]
  rfl

theorem meetScan_eq (U : ℕ) (s t : Bool) (g : Group) (x b n m c d : ℕ) :
    meetScan U s t g x b n m c d = meetPrice U s t g x b n m c d := by
  have E : combinedCost g c d = meetCost g c d := by
    funext a i b j
    simp only [combinedCost,Live.Radix.force_eq,meetCost,Nat.add_eq]
  simp only [meetScan,meetPrice,terms_eq,E]

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify gross products with the normalized scalar implementation.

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

namespace First
open Pair54.Flow (force)
open Invoice.Fast (Card Sheet)

noncomputable def fastModel (q U : ℕ) (W : Prices) : Root.Model := fun d s t =>
  if d=0 then (fun x b c _ _ _ =>
    Rounded.axis false U q s (W.off s) x b c + sameFee U W s x b c (q-x-b-c))
  else if d=1 then (fun x b c _ _ _ =>
    Twin.matched (W.full s) x b c (q-x-b-c) + sameFee 64 W s x b c (q-x-b-c))
  else if d=2 then (fun x b c n m _ =>
    force (c-(n+m)) fun v => force (q-x-b-c) fun k =>
      Fixed.crop (rankDen*rankDen) (meetScan U s t (W.shared s t) x b n m v k) +
      scanFee q U W s t 2 (x+b) (n+m) v k)
  else (fun x b c n m e => scanFee q U W s t 3 (x+b) (n+m) c e)

theorem fastModel_eq (q U : ℕ) (W : Prices) : fastModel q U W = model q U W := by
  funext d s t
  simp only [fastModel,model,Live.Radix.force_eq,sameFee_eq,meetScan_eq,scanFee_eq]
  rfl

noncomputable def chargeAtRoot (q U : ℕ) (W : Prices) : Root.Weights :=
  fun d s t => Root.run U q (fastModel q U W) d (tagAt U s) (tagAt U t)

noncomputable def totalCost (q U : ℕ) (Z : Sheet) (T : Computed.Book) :=
  Root.collect U (chargeAtRoot q U (built q U Z T))

theorem totalCost_eq (q U : ℕ) (Z : Sheet) (T : Computed.Book) :
    totalCost q U Z T = gross q U (proposed q U Z T) := by
  rw [totalCost,gross,built_eq]
  apply congrArg (Root.collect U)
  funext d s t
  rw [weights,chargeAtRoot,fastModel_eq]

theorem check {Z : Sheet} {T : Computed.Book} [NeZero U]
    (hu : Pair54.Lane.Route U) (E : Card.Earned q 6 Z) (V : Computed.Valid q Z T) {w : ℕ}
    (h : totalCost q U Z T * 2^196 ≤ w * (U*(64^q*Fixed.two))) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [totalCost_eq] at h
  exact complete hu (by_sheet E V U) h

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Keep the diagonal exclusion in the coincident root terms.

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

namespace First
open Pair54.Flow (force)
open Invoice.Fast (Card Sheet)
variable {W : Prices}

noncomputable def solo (q U : ℕ) (W : Prices) (s : Bool) (x b c : ℕ) :=
  Rounded.axis false U q s (W.full s) x b c + sameFee U W s x b c (q-x-b-c)

noncomputable def omitted (q U : ℕ) (W : Prices) (s : Bool) (x b c : ℕ) :=
  Rounded.axis false U q s (W.off s) x b c + sameFee U W s x b c (q-x-b-c)

theorem solo_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    heads U s s a a False ≤ Fixed.val Fixed.two
      (solo q U W s (population a 0) (population a 1) (population a 2)) := by
  have K := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at K
  change prior false _ _ _ _ _ _ ≤ _
  rw [prior_eq,zone_split false,solo,sameFee_eq,Fixed.add,
    show q-population a 0-population a 1-population a 2 = population a 3 by omega]
  have h : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  exact add_le_add (Rounded.axis_ok false U s a False _ (V.full s))
    (repeated_ok V h (by decide) s False)

theorem omitted_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    heads U s s a a True ≤ Fixed.val Fixed.two
      (omitted q U W s (population a 0) (population a 1) (population a 2)) := by
  have K := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at K
  rw [omitted,sameFee_eq,
    show q-population a 0-population a 1-population a 2 = population a 3 by omega]
  exact identical_ok V _ _

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use full first-group moments for a short certificate at small loads.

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

namespace First
open Invoice.Fast (Card Sheet)
variable {W : Prices} {d : Fin 4}

noncomputable def minor (q U : ℕ) (W : Prices) : Root.Model := fun d i j a b c x y z =>
  if a=0 ∧ b<16 ∨ x=0 ∧ y<16 then 0 else
  if d=0 then omitted q U W i a b c
  else Invoice.Fast.root (solo q U W i a b c * solo q U W j x y z)

theorem minor_ok (V : Paid q U W) (e : Root.valid U d s t)
    (a b : Marks q) (h : relation d a b) :
    heads U s t a b (d=0) ≤ Fixed.val Fixed.two
      (Root.fetch (minor q U W d s t) (population a) (population b)) := by
  rw [Root.fetch,minor]
  split
  next k =>
    change prior false _ _ _ _ _ _ ≤ _
    rw [no_prior k,Fixed.zero]
  split
  next k =>
    subst d
    rw [←equal h,←e.2 (by decide),show ((0:Fin 4)=0)=True by simp]
    exact omitted_ok V s a
  rw [Invoice.Fast.root_eq]
  exact Root.square_bound (f:=solo q U W) (s:=Fixed.two)
    (fun u c => solo_ok V u c) _ _ _ e a b h

noncomputable def tagged (q U : ℕ) (W : Prices) : Root.Model :=
  if U=16 then minor q U W else fun d _ _ => minor q U W d false false

theorem tagged_ok (V : Paid q U W) (d : Fin 4) (s t : Bool) (e : Root.valid U d s t)
    (a b : Marks q) (h : relation d a b) :
    heads U s t a b (d=0) ≤ Fixed.val Fixed.two
      (Root.fetch (tagged q U W d s t) (population a) (population b)) := by
  rw [tagged]
  split
  · exact minor_ok V e _ _ h
  next H =>
    rw [heads_wide H s t,←heads_wide H false false]
    exact minor_ok V ⟨e.1,fun _ => rfl⟩ _ _ h

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check short certificates at the smaller loads in one integer comparison.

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

namespace First
open Invoice.Fast (Card Sheet)

noncomputable def minorCosts (q U : ℕ) (W : Prices) : Root.Weights := fun d s t =>
  if U=16 then Root.run U q (minor q U W) d s t else Root.run U q (minor q U W) d false false

theorem minorCosts_eq (q U : ℕ) (W : Prices) :
    minorCosts q U W = Root.run U q (tagged q U W) := by
  funext d s t
  by_cases H : U=16
  · simp only [minorCosts,tagged,if_pos H]
  simp only [minorCosts,tagged,if_neg H,Root.run]

theorem smallCheck {Z : Sheet} {T : Computed.Book} [NeZero U]
    (hu : Pair54.Lane.Route U) (E : Card.Earned q 6 Z) (V : Computed.Valid q Z T) {w : ℕ}
    (h : Root.collect U (minorCosts q U (built q U Z T)) * 2^196 ≤ w * (U*(64^q*Fixed.two))) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [built_eq,minorCosts_eq] at h
  exact Root.final hu _ (tagged_ok (by_sheet E V U)) h Fixed.two_pos

end First

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
