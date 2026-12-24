import ShrincsGolfCandidate.Match.PairedEntryScan
import ShrincsGolfCandidate.Match.PairedEntryProposals
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Collapse the identical high-population partner entries in each passive mean.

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

namespace Rated
open Invoice.Fast (Card Sheet)

theorem peak_constant (z : ℕ) (f : ℕ → ℕ) (h : f 0 = 0)
    (e : ∀ i, f (i+1) = z) (n : ℕ) : peak f n = if n=0 then 0 else z := by
  induction n with
  | zero => rw [peak,h,if_pos rfl]
  | succ n ih =>
    rw [peak,ih,e,if_neg (Nat.succ_ne_zero _)]
    split
    · exact max_eq_right (Nat.zero_le _)
    exact max_self _

def compact (q : ℕ) (Z : Sheet) (x i j : ℕ) :=
  if x+i+j ≤ 8 then closePrice q Z x i j
  else if j=0 then 0 else Invoice.Fast.root ((Card.main q Z).full ⟨x,0⟩ i j)

theorem compact_eq (q : ℕ) (Z : Sheet) (x i j : ℕ) :
    compact q Z x i j = closePrice q Z x i j := by
  rw [compact]
  split
  · rfl
  next h =>
    symm
    apply peak_constant
    · rfl
    intro k
    change (Card.front q Z).close 0 (k+1) ⟨x,0⟩ i j = _
    simp only [Card.close,Card.front,if_neg Bool.false_ne_true,if_neg (Nat.succ_ne_zero _),if_neg h]
    rfl

def squareSum (q : ℕ) (Z : Sheet) (c d x j : ℕ) :=
  Invoice.Fast.root (Disjoint.back (fun i k => compact q Z x i k ^ 2) c d 0 j)

theorem squareSum_eq (q : ℕ) (Z : Sheet) (c d : ℕ) :
    squareSum q Z c d = Rounded.nearSum q Z c d := by
  funext x j
  simp only [squareSum,compact_eq,Rounded.nearSum]

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share the second-rank envelopes across hidden classes and skip zero terms.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open Pair54.Flow (force)
open Rounded (skew farSum)

-- One recursor step on the weight: zero gives zero without looking at `a`, a successor multiplies.
-- (The earlier form went through `force`, `cond` and a test: seven kernel unfoldings per call.)
def part (w a : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun v _ => Nat.mul (Nat.add v 1) a) w
theorem part_eq (w a : ℕ) : part w a = w*a := by
  cases w with
  | zero => rw [Nat.zero_mul]; rfl
  | succ v => rfl

def jointRate (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :=
  Fixed.crop rankDen (Rounded.area (x+y) fun i j =>
    part (skew U s t x y b n i j)
      (Nat.mul (squareSum q Z c d i j) (squareSum q Z c d j i)))

def farRate (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  Fixed.crop rankDen (Rounded.area (x+b) fun i j =>
    part (rankCost U s true 2 x b i j)
      (Rounded.weighted true false (x+b) i j (farSum q Z c d i j)))

def apart (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :=
  Nat.add (jointRate q Z U s t x y b n c d)
    (Invoice.Fast.root (Nat.mul (farRate q Z U s x y c d) (farRate q Z U t b n c d)))

theorem apart_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s t : Bool) (x y b n c d : ℕ) :
    apart q Z U s t x y b n c d = Rounded.away q Z U s t x y b n c d := by
  simp only [apart,farRate,jointRate,part_eq,squareSum_eq,Nat.mul_eq,Nat.add_eq,
    Rounded.away,Rounded.eightCost,Rounded.distantPair,Rounded.distant,
    Rounded.estimate,Rounded.localBill]

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the complete second-leaf sum by sixteen copies of its coincident full charge.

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

theorem ignore_same (U : ℕ) (s : Bool) (a : Marks q) (same : Prop) :
    leaves U s s a a same ≤ leaves U s s a a False := by
  rw [←leaves_eq,←leaves_eq]
  refine umean_mono fun w => umean_mono fun i => sum_le_sum fun j _ => ?_
  have E (f : Side → ℚ) : Gross.ticket (same ∧ j = i) (f i) (f j) ≤
      Gross.ticket (False ∧ j = i) (f i) (f j) := by
    simp only [Gross.ticket,false_and,if_false]
    by_cases H : same ∧ j=i
    · rw [if_pos H,H.2]
      exact mul_self_nonneg _
    rw [if_neg H]
  exact E (leafPrice U s a w)

def selfAt (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) (v : Row q) :=
  ticket r U s a y v * ticket r U s a y v *
    charge r U s s (next r a y v) (next r a y v) False

theorem selfAt_eq (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) :
    umean (Row q) (selfAt r U s a y) = grant r U s s a a False 0 := by
  rw [grant_eq,←umean_equiv (translate y q)]
  refine umean_congr fun v => ?_
  simp only [selfAt,ticket_move,shift_state,false_and]

theorem twice_le {x y a b c : ℚ} (h : c^2 ≤ a*b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*y*c + x*y*c ≤ x*x*a + y*y*b := by
  have E : (x*y*c)^2 ≤ (x*x*a)*(y*y*b) := by
    rw [mul_pow,mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq ?_)
    ring
  have X : 0 ≤ x*x*a := mul_nonneg (mul_self_nonneg _) ha
  have Y : 0 ≤ y*y*b := mul_nonneg (mul_self_nonneg _) hb
  generalize x*y*c = u, x*x*a = v, y*y*b = w at *
  nlinarith [sq_nonneg (v-w)]

theorem grant_max (r : Bool) (U : ℕ) (s : Bool) (a : Marks q) (y : Spot) :
    grant r U s s a a False y ≤ grant r U s s a a False 0 := by
  suffices E : grant r U s s a a False y + grant r U s s a a False y ≤
      grant r U s s a a False 0 + grant r U s s a a False 0 by linarith only [E]
  conv_rhs => lhs; rw [←selfAt_eq r U s a 0]
  conv_rhs => rhs; rw [←selfAt_eq r U s a y]
  rw [grant_eq,←umean_add,←umean_add]
  refine umean_mono fun v => ?_
  simp only [selfAt,false_and]
  exact twice_le (charge_sq _ _ _ _ _ _) (charge_nn _ _ _ _ _ _) (charge_nn _ _ _ _ _ _)

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the full one-leaf second moment above the exact rank grid.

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

noncomputable def broad (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) : Table := fun x b c =>
  16 * axis true U q s (tab q Z false) x b c

theorem broad_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (s : Bool) (a : Marks q) (same : Prop) :
    leaves U s s a a same ≤ unit (broad q Z U s) (population a) := by
  refine (ignore_same U s a same).trans ?_
  change prior true _ _ _ _ _ _ ≤ _
  rw [prior_eq,unit,broad,←Fixed.scale]
  have F : ∀ b : Marks q, charge true U s s b b False ≤ unit (tab q Z false) (population b) := by
    intro b
    simpa only [Bool.false_eq_true] using tab_ok Z H s false b
  have K := axis_ok true U s a False _ F
  refine (sum_le_sum fun y _ => (grant_max true U s a y).trans K).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  rfl

noncomputable def shortSelf (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) : Table := fun x b c =>
  if x+b ≤ 12 then quickSelf q Z U s flag x b c else broad q Z U s x b c

theorem shortSelf_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (s flag : Bool) (a : Marks q) :
    leaves U s s a a (flag=true) ≤ unit (shortSelf q Z U s flag) (population a) := by
  rw [unit,shortSelf,quickSelf_eq]
  split
  · exact self_ok Z H P _ _ _
  exact broad_ok Z H _ _ _

end Rounded

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Evaluate each coincident second-stage leaf above and below the precise rank cut.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open Pair54.Flow (force)
open Live.High.Up (Table)

def sameCells (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :=
  if 0 < x ∧ x+b ≤ 5 then
    Fixed.crop (Book.rowDen 2 x b) (Book.squareScan (Rounded.choice U s) true true x b
      (squareSum q Z c d)) +
    Rounded.sums q Z U s false x b c d
  else apart q Z U s s x b x b c d

noncomputable def direct (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) : Table := fun x b c =>
  if x+b ≤ 12 then
    if x=0 ∧ b<16 then 0 else
      Rounded.axis true U q s (Rounded.tab q Z flag) x b c +
      force (q-x-b-c) (sameCells q Z U s x b c)
  else Rounded.broad q Z U s x b c

theorem sameCells_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s : Bool) (x b c d : ℕ) :
    sameCells q Z U s x b c d = Rounded.pairSums q Z U s x b c d := by
  simp only [sameCells,squareSum_eq,apart_eq,Rounded.pairSums]
  rfl

theorem direct_eq (q : ℕ) (Z : Sheet) (U : ℕ) (s flag : Bool) :
    direct q Z U s flag = Rounded.shortSelf q Z U s flag := by
  funext x b c
  simp only [direct,Rounded.shortSelf,Rounded.quickSelf,Live.Radix.force_eq,sameCells_eq]

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use second-moment products for larger common direct groups.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
open First (Prices Group commonCost tabulate pairs gather)
open Rounded (readTable unit)
variable {Z : Sheet} {T : Computed.Book}

structure Leaves where
  full : Bool → Table
  off : Bool → Table
  common : Bool → Bool → Group

structure Covered (q U : ℕ) (L : Leaves) : Prop where
  full : ∀ s (a : Marks q), leaves U s s a a False ≤ unit (L.full s) (population a)
  off : ∀ s (a : Marks q), leaves U s s a a True ≤ unit (L.off s) (population a)
  common : ∀ s t (a b : Marks q), relation 1 a b → population a 0+population a 1≤6 →
    leaves U s t a b False ≤ Fixed.val Fixed.two
      (L.common s t (population a 0) (population b 0) (population a 1-population b 0) (population a 2))

def near (L : Leaves) (s : Bool) : Table :=
  tabulate fun x b c => Invoice.Fast.root (L.full s x b c)

variable {L : Leaves}

theorem near_ok (C : Covered q U L) (s t : Bool) (a b : Marks q) :
    leaves U s t a b False ≤ read (readTable (near L s)) a * read (readTable (near L t)) b := by
  have E (u : Bool) (x : Marks q) :
      leaves U u u x x False ≤ read (readTable (near L u)) x ^ 2 := by
    refine (C.full u x).trans ?_
    rw [sq,read,readTable,near,First.tabulate_eq,Invoice.Fast.root_eq,Fixed.double]
    exact Fixed.mono _ (Fixed.root_sq _)
  apply le_of_sq_le_sq _ (mul_nonneg (Fixed.nn _ _) (Fixed.nn _ _))
  rw [mul_pow]
  exact (Weighted.leaves_sq U s t a b).trans (mul_le_mul (E s a) (E t b)
    (Weighted.leaves_nn _ _ _ _ _) (sq_nonneg _))

def combined (L : Leaves) (s t : Bool) : Group := fun x y z c =>
  if x+y+z ≤ 6 then L.common s t x y z c
  else near L s x (y+z) c * near L t y (x+z) c

theorem combined_ok (C : Covered q U L) (s t : Bool) :
    commonCost q U s t (combined L s t) := by
  intro a b h
  obtain ⟨hl,hr,h₂,h₃⟩ := Matched.joined h
  rw [combined]
  split
  next e => exact C.common s t _ _ h (by omega)
  have E := near_ok C s t a b
  simp only [read,readTable,Fixed.double] at E
  rw [←hl,←hr]
  rw [h₂] at E
  exact E

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine exact small disjoint fees with any certified full leaf table.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
open Rounded
variable {Z : Sheet} {T : Computed.Book} {L : Leaves}

theorem far_ok (C : Covered q U L) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T) (s t : Bool) :
    separate false U s t q 3
      (readTable (robust q T U s (near L s)))
      (readTable (robust q T U t (near L t))) := by
  intro a b h
  refine le_trans ?_ (mul_le_mul (smoothed_ok _ a) (smoothed_ok _ b) (Fixed.nn _ _) (Fixed.nn _ _))
  by_cases K : smallSide a ∧ smallSide b
  · exact (Separate.cover Z H P s t a b h).trans (mul_le_mul
      (smallSide_ok V _ U s a K.1) (smallSide_ok V _ U t b K.2)
      (Fixed.nn _ _) (Fixed.nn _ _))
  refine (near_ok C s t a b).trans ?_
  simp only [read,readTable,Fixed.double]
  exact Fixed.mono _ (pays_all K _ _ _ _)

theorem joint_ok (C : Covered q U L) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T)
    (h : relation 2 a b) (s t : Bool) :
    leaves U s t a b False ≤ Fixed.val Fixed.two
      (detour q T U s t (near L s) (near L t)
        (population a 0) (population a 1) (population b 0) (population b 1)
        (population a 2 - population b 0 - population b 1)) := by
  have E := Disjoint.count_eq h
  have G := Live.population_load a
  have K := Live.population_load b
  rw [Live.load,Fin.sum_univ_four] at G K
  have e : population a 3 = population b 3 := by
    unfold Live.population
    congr 1
    apply filter_congr
    intro i _
    have := h i
    unfold aligned at this
    omega
  have F := near_ok C s t a b
  simp only [read,readTable,Fixed.double] at F
  simp only [detour]
  rw [show population b 0 + population b 1 + (population a 2 - population b 0 - population b 1)
        = population a 2 by omega,
      show population a 0 + population a 1 + (population a 2 - population b 0 - population b 1)
        = population b 2 by omega]
  split
  next v =>
    obtain ⟨hx,hn,ha,hb,hk,hp,hr,hv,hh⟩ := v
    rw [show q-population a 0-population a 1-population b 0-population b 1-
      (population a 2 - population b 0 - population b 1) = population a 3 by omega,
      V.eqJoint _ _ _ _ _ _ _ _ _ E hx hn ha hb hk hp hr hv hh]
    have D := Disjoint.cover Z H P h s t hx hn hk
    rw [min_def]
    split <;> assumption
  exact F

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Obtain the complete first-leaf inputs from truncated second-leaf tables.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open First (Prices Paid Group commonCost tabulate pairs gather)
variable {Z : Sheet} {T : Computed.Book} {L : Leaves}

def chargeBook (q U : ℕ) (T : Computed.Book) (L : Leaves) : Prices :=
  ⟨L.full,L.off,
   fun s => First.tabulate (Rounded.robust q T U s (near L s)),
   near L,fun s t => First.pairs (Rounded.detour q T U s t (near L s) (near L t)),
   fun s t => First.gather (combined L s t)⟩

theorem chargeBook_ok (C : Covered q U L)
    (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) (V : Computed.Valid q Z T) :
    Paid q U (chargeBook q U T L) where
  full := C.full
  off := C.off
  near s t a b _ := by
    simp only [chargeBook]
    exact near_ok C s t _ _
  far s t := by
    simp only [chargeBook,First.tabulate_eq]
    exact far_ok C H P V s t
  inc s := by
    simp only [chargeBook,First.tabulate_eq]
    exact Rounded.smoothed_mono _ _
  joint s t a b h := by
    simp only [chargeBook,First.pairs_eq]
    exact joint_ok C H P V h s t
  shared s t := by
    simp only [chargeBook,First.gather_eq]
    exact combined_ok C s t

noncomputable def quick (q U : ℕ) (Z : Sheet) : Leaves :=
  ⟨fun s => First.tabulate (Rounded.shortSelf q Z U s false),
   fun s => First.tabulate (Rounded.shortSelf q Z U s true),
   First.together q Z U⟩

theorem quick_ok (Z : Sheet) (H : standing q U Paired.start (Card.main q Z).offer)
    (P : Proper (Card.main q Z).offer) : Covered q U (quick q U Z) where
  full s a := by
    simpa only [quick,First.tabulate_eq,Bool.false_eq_true] using Rounded.shortSelf_ok Z H P s false a
  off s a := by
    simpa only [quick,First.tabulate_eq,eq_self] using Rounded.shortSelf_ok Z H P s true a
  common s t a b h _ := First.together_ok Z H P s t a b h

theorem by_sheet (E : Card.Earned q 6 Z) (V : Computed.Valid q Z T) (U : ℕ) :
    Paid q U (chargeBook q U T (quick q U Z)) :=
  let H := Card.final_earned E U
  let P := Card.proper (Card.front q Z) E.smooth 0 0
  chargeBook_ok (quick_ok Z H P) H P V

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Index packed second-leaf tables and check all three supported tariffs.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open Pair54.Flow (force)
open Live.High.Up (Table)

def column (U : ℕ) (s flag : Bool) :=
  Nat.add (if U=16 then s.toNat else 2) (cond flag 3 0)

def index (n x : ℕ) :=
  cond (Nat.ble n 12) (Nat.add (Nat.div (Nat.mul n (Nat.add n 1)) 2) x) (Nat.add n 78)

def amount (M : Sheet) (U : ℕ) (s flag : Bool) : Table := fun x b c =>
  if x=0 ∧ b<16 then 0 else
    Invoice.Fast.extract M (column U s flag) (index (Nat.add x b) x) c

def proof (q : ℕ) (Z M : Sheet) (U : ℕ) (s : Bool) (x b c : ℕ) :=
  Nat.beq (amount M U s false x b c) (direct q Z U s false x b c) &&
  Nat.beq (amount M U s true x b c) (direct q Z U s true x b c)

def level (q : ℕ) (Z M : Sheet) (n : ℕ) :=
  Fixed.all (Nat.add n 1) fun x => force (Nat.sub n x) fun b =>
    Fixed.all (Nat.add (Nat.sub q n) 1) fun c =>
      proof q Z M 16 false x b c && proof q Z M 16 true x b c && proof q Z M 32 false x b c

def Verified (q : ℕ) (Z M : Sheet) := ∀ n ≤ q, level q Z M n = true

variable {Z M : Sheet} {x b c : ℕ}

theorem extract_eq (V : Verified q Z M) (h : x+b+c ≤ q) :
    proof q Z M 16 false x b c = true ∧ proof q Z M 16 true x b c = true ∧
    proof q Z M 32 false x b c = true := by
  have E := V (x+b) (by omega)
  rw [level] at E
  have v := Fixed.all_true E (show x<x+b+1 by omega)
  simp only [Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.add_sub_cancel_left] at v
  have a := Fixed.all_true v (show c < q-(x+b)+1 by omega)
  simp only [Bool.and_eq_true] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Lift each verified leaf amount to the corresponding full or off-diagonal bound.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open First (Prices Paid Group commonCost tabulate pairs gather)
variable {Z M : Sheet} {T : Computed.Book}

theorem paid_at (E : Card.Earned q 6 Z) (U : ℕ) (s flag : Bool) (a : Marks q)
    (h : proof q Z M U s (population a 0) (population a 1) (population a 2) = true) :
    leaves U s s a a (flag=true) ≤ Rounded.unit (amount M U s flag) (population a) := by
  have K := Rounded.shortSelf_ok Z (Card.final_earned E U)
    (Card.proper (Card.front q Z) E.smooth 0 0) s flag a
  rw [←direct_eq] at K
  simp only [proof,Bool.and_eq_true,Nat.beq_eq] at h
  rw [Rounded.unit]
  cases flag
  · rw [h.1]; exact K
  rw [h.2]; exact K

theorem paid (E : Card.Earned q 6 Z) (V : Verified q Z M) (U : ℕ) (s flag : Bool) (a : Marks q) :
    leaves U s s a a (flag=true) ≤ Rounded.unit (amount M U s flag) (population a) := by
  have K := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at K
  have R := extract_eq V (show population a 0+population a 1+population a 2 ≤ q by omega)
  by_cases u : U=16
  · subst U
    cases s
    · exact paid_at E _ _ _ a R.1
    exact paid_at E _ _ _ a R.2.1
  have A : amount M U s flag = amount M 32 false flag := by
    funext x b c
    simp only [amount,column,if_neg u,if_neg (by decide : (32:ℕ)≠16)]
  rw [leaves_wide u,A]
  exact paid_at E _ _ _ a R.2.2

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Install the full and off-diagonal second leaf amounts in the common price theorem.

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

namespace Rated
open Invoice.Fast (Card Sheet)
open First (Prices Paid Group commonCost tabulate pairs gather)
open Pair54.Flow (force)
variable {Z M : Sheet} {T : Computed.Book}

noncomputable def common (q U : ℕ) (Z : Sheet) (s t : Bool) : Group := fun x y z c =>
  if (x=0 ∧ y+z<16) ∨ (y=0 ∧ x+z<16) then 0 else
    force (q-x-y-z-c) fun d =>
      Matched.matched U s t Z x y z c d +
      force (y+z) fun b => force (x+z) fun n => apart q Z U s t x b y n c d

theorem common_eq (q U : ℕ) (Z : Sheet) (s t : Bool) :
    common q U Z s t = First.together q Z U s t := by
  funext x y z c
  simp only [common,First.together,Live.Radix.force_eq,apart_eq,Rounded.shared]

noncomputable def store (q U : ℕ) (Z M : Sheet) : Leaves :=
  ⟨fun s => First.tabulate (amount M U s false),fun s => First.tabulate (amount M U s true),
   common q U Z⟩

theorem store_ok (E : Card.Earned q 6 Z) (V : Verified q Z M) (U : ℕ) :
    Covered q U (store q U Z M) where
  full s a := by
    simpa only [store,First.tabulate_eq,Bool.false_eq_true] using paid E V U s false a
  off s a := by
    simpa only [store,First.tabulate_eq,eq_self] using paid E V U s true a
  common s t a b h _ := by
    simpa only [store,common_eq] using First.together_ok Z (Card.final_earned E U)
      (Card.proper (Card.front q Z) E.smooth 0 0) s t a b h

noncomputable def listed (q U : ℕ) (Z M : Sheet) (T : Computed.Book) :=
  chargeBook q U T (store q U Z M)

theorem listed_ok (E : Card.Earned q 6 Z) (V : Verified q Z M)
    (J : Computed.Valid q Z T) (U : ℕ) : Paid q U (listed q U Z M T) :=
  chargeBook_ok (store_ok E V U) (Card.final_earned E U)
    (Card.proper (Card.front q Z) E.smooth 0 0) J

end Rated

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect ordered root counts by relation and isolate coincident first leaves.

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

abbrev Task := Bool → Bool → Root.Numbers

def run (U q : ℕ) (d : Fin 4) (f : Root.Numbers) :=
  Root.accumulate (Root.pairs U d) f q 0 0 0 0 0 0

def blend (U : ℕ) (d : Fin 4) (f : Bool → Bool → ℕ) :=
  if U=16 then
    if d=0 then 10*f false false + 6*f true true
    else if d=1 then 0
    else if d=2 then 40*f false false + 30*f false true + 30*f true false + 12*f true true
    else 50*f false false + 30*f false true + 30*f true false + 18*f true true
  else
    (if d=0 then U else if d=1 then (if U=32 then 0 else 64)
      else if d=2 then (if U=32 then 480 else 1920)
      else (if U=32 then 512 else 2048)) * f false false

def group (U q : ℕ) (d : Fin 4) (F : Task) :=
  blend U d (fun s t => run U q d (F s t))

def meeting (U : ℕ) (W : Prices) (q : ℕ) : Task := fun s t x b c n m _ =>
  Fixed.crop (rankDen*rankDen)
    (meetScan U s t (W.shared s t) x b n m (c-(n+m)) (q-x-b-c))

theorem blend_2 (U : ℕ) (f : Bool → Bool → ℕ) :
    blend U 2 f = if U=16 then
      40*f false false + 30*f false true + 30*f true false + 12*f true true
    else (if U=32 then 480 else 1920)*f false false := by
  simp only [blend,if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (2:Fin 4)≠1),if_true]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Distribute the root population recurrence over separate payable terms.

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

def twice (f g : Root.Numbers) : Root.Numbers :=
  fun a b c x y z => f a b c x y z + g a b c x y z

def plus (F G : Task) : Task := fun s t => twice (F s t) (G s t)

theorem fold_cons (w : Root.Atom) (l : List Root.Atom) (f : Fin 4 → Fin 4 → ℕ) :
    Root.fold (w::l) f = cond (Nat.beq w.1 0) (Root.fold l f)
      (w.1*f w.2.1 w.2.2+Root.fold l f) := rfl

theorem fold_add (l : List Root.Atom) (f g : Fin 4 → Fin 4 → ℕ) :
    Root.fold l (fun i j => f i j + g i j) = Root.fold l f + Root.fold l g := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [fold_cons,fold_cons,fold_cons,ih]
    cases Nat.beq w.1 0 <;> simp only [cond_true,cond_false] <;> ring

theorem distribute (l : List Root.Atom) (f g : Root.Numbers) :
    Root.expand l (twice f g) = twice (Root.expand l f) (Root.expand l g) := by
  funext a b c x y z
  simp only [Root.expand,twice,Live.Radix.force_eq]
  rw [←fold_add]

theorem accumulation (l : List Root.Atom) (f g : Root.Numbers) (n : ℕ) :
    Root.accumulate l (twice f g) n =
      twice (Root.accumulate l f n) (Root.accumulate l g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Root.expand l (Root.accumulate l (twice f g) n) =
      twice (Root.expand l (Root.accumulate l f n)) (Root.expand l (Root.accumulate l g n))
    rw [ih,distribute]

theorem run_add (U q : ℕ) (d : Fin 4) (f g : Root.Numbers) :
    run U q d (twice f g) = run U q d f + run U q d g := by
  rw [run,accumulation]
  rfl

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Partition the canonical root sum into its four relations.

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

theorem blend_add (U : ℕ) (d : Fin 4) (f g : Bool → Bool → ℕ) :
    blend U d (fun s t => f s t + g s t) = blend U d f + blend U d g := by
  unfold blend
  split_ifs <;> ring

theorem add (U q : ℕ) (d : Fin 4) (F G : Task) :
    group U q d (plus F G) = group U q d F + group U q d G := by
  simp only [group,plus,run_add,blend_add]

theorem balance (hu : Pair54.Lane.Route U) (f : Root.Weights) :
    Root.collect U (fun d s t => f d (tagAt U s) (tagAt U t)) =
      blend U 0 (f 0) + blend U 1 (f 1) + blend U 2 (f 2) + blend U 3 (f 3) := by
  rcases hu with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [Root.collect,Root.collect16,Root.collect32,
      Root.collect64,tagAt,blend] <;> ring

theorem collected (hu : Pair54.Lane.Route U) (q : ℕ) (w : Root.Model) :
    Root.collect U (fun d s t => Root.run U q w d (tagAt U s) (tagAt U t)) =
      group U q 0 (w 0) + group U q 1 (w 1) + group U q 2 (w 2) + group U q 3 (w 3) := by
  exact balance hu (Root.run U q w)

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate the four root prices into their coincident and remaining leaf sums.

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

def side (q U : ℕ) (W : Prices) (d : Fin 4) : Task := fun s t x b c n m e =>
  if d=2 then scanFee q U W s t 2 (x+b) (n+m) (c-(n+m)) (q-x-b-c)
  else scanFee q U W s t 3 (x+b) (n+m) c e

noncomputable def axis (q U : ℕ) (W : Prices) (d : Fin 4) : Task := fun s _ x b c _ _ _ =>
  if d=0 then Rounded.axis false U q s (W.off s) x b c
  else Twin.matched (W.full s) x b c (q-x-b-c)

def rest (q U : ℕ) (W : Prices) : Task := fun s _ x b c _ _ _ =>
  sameFee U W s x b c (q-x-b-c)

theorem model0 (q U : ℕ) (W : Prices) :
    model q U W 0 = plus (axis q U W 0) (rest q U W) := by
  funext s t x b c n m e
  simp only [model,eq_self,if_true,plus,axis,rest,twice,identical,sameFee_eq]

theorem model1 (q U : ℕ) (W : Prices) :
    model q U W 1 = plus (axis q U W 1) (rest q 64 W) := by
  funext s t x b c n m e
  simp only [model,if_neg (by decide : (1:Fin 4)≠0),eq_self,if_true,plus,axis,rest,twice,twin,sameFee_eq]

theorem model2 (q U : ℕ) (W : Prices) :
    model q U W 2 = plus (meeting U W q) (side q U W 2) := by
  funext s t x b c n m e
  simp only [model,if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (2:Fin 4)≠1),
    eq_self,if_true,plus,twice,lower,meeting,side,scanFee_eq,meetScan_eq]

theorem model3 (q U : ℕ) (W : Prices) :
    model q U W 3 = side q U W 3 := by
  funext s t x b c n m e
  simp only [model,if_neg (by decide : (3:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠1),
    if_neg (by decide : (3:Fin 4)≠2),side,upper,scanFee_eq]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine independently bounded initial, coincident and remaining leaf contributions.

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

def twinGroup (U q : ℕ) (F : Task) :=
  if U=64 then 64*run U q 1 (F false false) else 0

theorem twinGroup_eq (hu : Pair54.Lane.Route U) (q : ℕ) (F : Task) :
    twinGroup U q F = group U q 1 F := by
  rcases hu with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [twinGroup,group,blend]

noncomputable def initial (U q : ℕ) (W : Prices) :=
  group U q 0 (axis q U W 0) + twinGroup U q (axis q U W 1)

def sides (U q : ℕ) (W : Prices) :=
  group U q 0 (rest q U W) + twinGroup U q (rest q 64 W) +
    group U q 2 (side q U W 2) + group U q 3 (side q U W 3)

theorem gross_eq (hu : Pair54.Lane.Route U) (q : ℕ) (W : Prices) :
    gross q U W = initial U q W + group U q 2 (meeting U W q) + sides U q W := by
  unfold gross weights
  rw [collected hu,model0,model1,model2,model3,add,add,add,
    initial,sides,twinGroup_eq hu,twinGroup_eq hu]
  omega

variable {W : Prices} [NeZero U]

theorem check (hu : Pair54.Lane.Route U) (V : Paid q U W)
    {w x y z : ℕ}
    (i : initial U q W * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U W q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q W * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (h : x+y+z ≤ w) :
    products U q ≤ (w:ℚ)/2^196 := by
  apply complete hu V
  rw [gross_eq hu,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add i j) k).trans ?_
  rw [←add_mul,←add_mul]
  exact Nat.mul_le_mul_right _ h

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share the passive table and the complete row in the adjacent-owner charge.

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
open Pair54.Flow (force)
open Live.High
open Up (Table)

noncomputable def passive (V : Table) (c d : ℕ) := Cache.outside 4 16 (Cache.low 3 16 V c) d

theorem passive_eq (V : Table) (c d : ℕ) : passive V c d = Up.back 0 V c d := by
  rw [Up.back,←Cache.outside_eq (r:=0) (by decide),←Cache.low_eq (r:=0) (by decide)]
  rfl

noncomputable def fastTwin (V : Table) (x b c d : ℕ) :=
  force (x+b) fun n => force d fun j =>
    if n < 16 ∧ (x=0 ∨ b=0) then 0
    else if n ≤ 6 then Fixed.crop (Matched.denom x b 0)
      (Matched.detect (Twin.checkedWords x b) (fun p => passive V c j p.1 0 p.2))
    else if n ≤ 12 then force (n+c+j) fun m =>
      Invoice.Fast.root (Cache.advance m 0 Cache.start2 V x b c * Cache.advance m 0 Cache.start2 V b x c)
    else Cache.roll (Live.High.hits 0) 16 (passive V c j) n 0 0 0

theorem fastTwin_eq (V : Table) (x b c d : ℕ) :
    fastTwin V x b c d = Twin.matched V x b c d := by
  simp only [fastTwin,Live.Radix.force_eq,Twin.matched,Twin.billed,Twin.small,
    Twin.cs,Twin.start,Twin.generous,passive_eq,Cache.roll_eq,Invoice.Fast.root_eq,
    show b+x=x+b from Nat.add_comm _ _]
  rfl

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use a weighted binomial sum for any two populated classes.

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
open Pair54.Flow (force choose)

abbrev Quad := ℕ → ℕ → ℕ → ℕ → ℕ

def unit (w v : ℕ) := cond (Nat.beq w 0) 0 (Nat.mul w v)

theorem unit_eq (w v : ℕ) : unit w v = w*v := by
  simp only [unit,cond_eq_ite,Nat.beq_eq,Nat.mul_eq]
  split <;> simp_all only [zero_mul]

def split (u v n : ℕ) (f : Amount) :=
  Fixed.roll (n+1) fun i => force (n-i) fun j =>
    unit (Pair54.Flow.choose n i * u^i * v^j) (f i j)

theorem split_sum (u v n : ℕ) (f : Amount) :
    split u v n f = ∑ i ∈ range (n+1), n.choose i * (u^i * v^(n-i) * f i (n-i)) := by
  simp only [split,Fixed.roll_eq,Live.Radix.force_eq,Live.Radix.choose_eq,unit_eq,mul_assoc]

theorem split_zero (u v : ℕ) (f : Amount) : split u v 0 f = f 0 0 := by
  simp [split_sum]

theorem split_step (u v n : ℕ) (f : Amount) :
    split u v (n+1) f =
      u * split u v n (fun i j => f (i+1) j) +
      v * split u v n (fun i j => f i (j+1)) := by
  rw [split_sum,Ranked.bin_step,split_sum,split_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-i by omega,pow_succ,pow_succ]
  ring

theorem split_linear (u v n a b : ℕ) (f g : Amount) :
    split u v n (fun i j => a*f i j + b*g i j) =
      a*split u v n f + b*split u v n g := by
  rw [split_sum,split_sum,split_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Factor a four-counter expectation into an outer binomial and two conditional binomials.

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

def charges (p : Pop) (f : Quad) : Amount := fun n m =>
  split (p 0) (p 1) n fun a b => split (p 2) (p 3) m (f a b)

def quad (p : Pop) (q : ℕ) (f : Quad) := split 1 1 q (charges p f)

theorem quad_zero (p : Pop) (f : Quad) : quad p 0 f = f 0 0 0 0 := by
  simp only [quad,split_zero,charges]

theorem charges_left (p : Pop) (f : Quad) (n m : ℕ) :
    charges p f (n+1) m =
      p 0 * charges p (fun a b c d => f (a+1) b c d) n m +
      p 1 * charges p (fun a b c d => f a (b+1) c d) n m := by
  simp only [charges,split_step]

theorem charges_right (p : Pop) (f : Quad) (n m : ℕ) :
    charges p f n (m+1) =
      p 2 * charges p (fun a b c d => f a b (c+1) d) n m +
      p 3 * charges p (fun a b c d => f a b c (d+1)) n m := by
  simp only [charges,split_step,split_linear]

theorem quad_step (p : Pop) (q : ℕ) (f : Quad) :
    quad p (q+1) f =
      (p 0 * quad p q (fun a b c d => f (a+1) b c d) +
       p 1 * quad p q (fun a b c d => f a (b+1) c d)) +
      (p 2 * quad p q (fun a b c d => f a b (c+1) d) +
       p 3 * quad p q (fun a b c d => f a b c (d+1))) := by
  simp only [quad,split_step,one_mul,charges_left,charges_right,split_linear]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Move the four-counter sum along the same increments as the sparse root recurrence.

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

def shifted (p : Pop) (f : Quad) (n i j k l : ℕ) :=
  quad p n fun a b c d => f (i+a) (j+b) (k+c) (l+d)

theorem shift_zero (p : Pop) (f : Quad) (i j k l : ℕ) :
    shifted p f 0 i j k l = f i j k l := by
  simp only [shifted,quad_zero,Nat.add_zero]

theorem unshift (p : Pop) (f : Quad) (n : ℕ) :
    shifted p f n 0 0 0 0 = quad p n f := by
  simp only [shifted,Nat.zero_add]

theorem shift_step (p : Pop) (f : Quad) (n i j k l : ℕ) :
    shifted p f (n+1) i j k l =
      (p 0 * shifted p f n (i+1) j k l + p 1 * shifted p f n i (j+1) k l) +
      (p 2 * shifted p f n i j (k+1) l + p 3 * shifted p f n i j k (l+1)) := by
  have E (a b : ℕ) : a+1+b = a+(b+1) := by omega
  simp only [shifted,quad_step,E]

theorem fold_succ (w : Root.Atom) (l : List Root.Atom) (f : Fin 4 → Fin 4 → ℕ) :
    Root.fold (w::l) f = w.1*f w.2.1 w.2.2+Root.fold l f := by
  rw [fold_cons]
  simp only [cond_eq_ite,Nat.beq_eq]
  split <;> simp_all only [zero_mul,zero_add]

theorem fold_nil (f : Fin 4 → Fin 4 → ℕ) : Root.fold [] f = 0 := rfl

theorem bump_zero (i j : Fin 4) (m : ℕ) (h : i ≠ j) : Root.bump i j m = m := by
  simp [Root.bump,cond_eq_ite,Nat.beq_eq,Fin.val_inj,h]

theorem bump_one (i : Fin 4) (m : ℕ) : Root.bump i i m = m+1 := by
  simp [Root.bump,Nat.add_comm]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read the four nonzero increments for equal or adjacent owners.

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

theorem weight3 (U : ℕ) : Live.weights U 3 = 32 := by
  unfold Live.weights
  split_ifs <;> rfl

theorem expand0 (U : ℕ) (f : Root.Numbers) (a b c x y z : ℕ) :
    Root.expand (Root.pairs U 0) f a b c x y z =
      Live.weights U 0 * f (a+1) b c (x+1) y z +
      (Live.weights U 1 * f a (b+1) c x (y+1) z +
      (Live.weights U 2 * f a b (c+1) x y (z+1) + 32 * f a b c x y z)) := by
  simp (disch := decide) only [Root.expand,Root.pairs,if_true,eq_self,fold_succ,
    fold_nil,Live.Radix.force_eq,bump_one,bump_zero,Nat.add_zero]

theorem expand1 (f : Root.Numbers) (a b c x y z : ℕ) :
    Root.expand (Root.pairs 64 1) f a b c x y z =
      Live.weights 64 0 * f (a+1) b c x (y+1) z +
      (Live.weights 64 1 * f a (b+1) c (x+1) y z +
      (Live.weights 64 2 * f a b (c+1) x y (z+1) + 32 * f a b c x y z)) := by
  simp (disch := decide) only [Root.expand,Root.pairs,if_neg (by decide : (1:Fin 4)≠0),
    if_true,eq_self,fold_succ,fold_nil,Live.Radix.force_eq,bump_one,bump_zero,Nat.add_zero]
  rfl

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reduce the coincident root expectation to four explicit weighted counters.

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

def single (q : ℕ) (f : Quad) : Root.Numbers :=
  fun a b c _ _ _ => f a b c (q-a-b-c)

theorem position0 (U q : ℕ) (f : Quad) (n i j k l x y z : ℕ) (h : i+j+k+l+n=q) :
    Root.accumulate (Root.pairs U 0) (single q f) n i j k x y z =
      shifted (Live.weights U) f n i j k l := by
  induction n generalizing i j k l x y z with
  | zero =>
    rw [shift_zero]
    change f i j k (q-i-j-k) = _
    rw [show q-i-j-k=l by omega]
  | succ n ih =>
    change Root.expand (Root.pairs U 0) (Root.accumulate (Root.pairs U 0) (single q f) n) i j k x y z = _
    rw [expand0,shift_step,weight3,
      ih (i+1) j k l (x+1) y z (by omega),ih i (j+1) k l x (y+1) z (by omega),
      ih i j (k+1) l x y (z+1) (by omega),ih i j k (l+1) x y z (by omega)]
    omega

theorem single0 (U q : ℕ) (f : Quad) :
    run U q 0 (single q f) = quad (Live.weights U) q f := by
  rw [run,position0 U q f q 0 0 0 0 0 0 0 (by omega),unshift]

theorem position1 (q : ℕ) (f : Quad) (n i j k l x y z : ℕ) (h : i+j+k+l+n=q) :
    Root.accumulate (Root.pairs 64 1) (single q f) n i j k x y z =
      shifted (Live.weights 64) f n i j k l := by
  induction n generalizing i j k l x y z with
  | zero =>
    rw [shift_zero]
    change f i j k (q-i-j-k) = _
    rw [show q-i-j-k=l by omega]
  | succ n ih =>
    change Root.expand (Root.pairs 64 1) (Root.accumulate (Root.pairs 64 1) (single q f) n) i j k x y z = _
    rw [expand1,shift_step,weight3,
      ih (i+1) j k l x (y+1) z (by omega),ih i (j+1) k l (x+1) y z (by omega),
      ih i j (k+1) l x y (z+1) (by omega),ih i j k (l+1) x y z (by omega)]
    omega

theorem single1 (q : ℕ) (f : Quad) :
    run 64 q 1 (single q f) = quad (Live.weights 64) q f := by
  rw [run,position1 q f q 0 0 0 0 0 0 0 (by omega),unshift]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the explicit four-counter sum on both types of coincident owner.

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

noncomputable def direct (U q : ℕ) (W : Prices) (s : Bool) :=
  quad (Live.weights U) q (fun x b c _ => Rounded.axis false U q s (W.off s) x b c)

noncomputable def double (q : ℕ) (W : Prices) :=
  quad (Live.weights 64) q (fastTwin (W.full false))

noncomputable def origin (U q : ℕ) (W : Prices) :=
  if U=16 then 10*direct U q W false + 6*direct U q W true
  else U*direct U q W false + (if U=64 then 64*double q W else 0)

theorem direct_eq (U q : ℕ) (W : Prices) (s : Bool) :
    direct U q W s = run U q 0 (axis q U W 0 s s) := by
  rw [direct,←single0]
  rfl

theorem double_eq (q : ℕ) (W : Prices) :
    double q W = run 64 q 1 (axis q 64 W 1 false false) := by
  have E : fastTwin (W.full false) = Twin.matched (W.full false) := by
    funext x b c d
    exact fastTwin_eq _ _ _ _ _
  rw [double,E,←single1]
  rfl

theorem origin_eq (hu : Pair54.Lane.Route U) (q : ℕ) (W : Prices) :
    origin U q W = initial U q W := by
  rcases hu with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [origin,initial,twinGroup,group,blend,direct_eq,double_eq]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read the paired population increments at two distinct direct groups.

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

theorem expand2 (U : ℕ) (f : Root.Numbers) (a b c x y z : ℕ) :
    Root.expand (Root.pairs U 2) f a b c x y z =
      (Live.weights U 0 * f (a+1) b c x y (z+1) +
      (Live.weights U 0 * f a b (c+1) (x+1) y z +
      (Live.weights U 1 * f a (b+1) c x y (z+1) +
      (Live.weights U 1 * f a b (c+1) x (y+1) z +
      ((Live.weights U 2-(Live.weights U 0+Live.weights U 1)) * f a b (c+1) x y (z+1) +
      32 * f a b c x y z))))) := by
  simp (disch := decide) only [Root.expand,Root.pairs,if_neg (by decide : (2:Fin 4)≠0),
    if_neg (by decide : (2:Fin 4)≠1),if_true,eq_self,
    fold_succ,fold_nil,Live.Radix.force_eq,bump_one,bump_zero,Nat.add_zero]

theorem expand3 (U : ℕ) (f : Root.Numbers) (a b c x y z : ℕ) :
    Root.expand (Root.pairs U 3) f a b c x y z =
      (Live.weights U 0 * f (a+1) b c x y z +
      (Live.weights U 0 * f a b c (x+1) y z +
      (Live.weights U 1 * f a (b+1) c x y z +
      (Live.weights U 1 * f a b c x (y+1) z +
      (Live.weights U 2 * f a b (c+1) x y z +
      Live.weights U 2 * f a b c x y (z+1)))))) := by
  simp (disch := decide) only [Root.expand,Root.pairs,if_neg (by decide : (3:Fin 4)≠0),
    if_neg (by decide : (3:Fin 4)≠1),if_neg (by decide : (3:Fin 4)≠2),
    fold_succ,fold_nil,Live.Radix.force_eq,bump_one,bump_zero,Nat.add_zero]

def copies (U : ℕ) := Live.weights U 0 + Live.weights U 1
def parallel (U : ℕ) : Pop :=
  ![copies U,copies U,Live.weights U 2-copies U,32]
def separate (U : ℕ) : Pop :=
  ![copies U,copies U,Live.weights U 2,Live.weights U 2]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Fold the two direct populations and the remaining same-parity labels.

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

def peer (q : ℕ) (f : Quad) : Root.Numbers :=
  fun a b c x y _ => f (a+b) (x+y) (c-(x+y)) (q-a-b-c)

theorem position2 (U q : ℕ) (f : Quad) (n i j k l x y z : ℕ)
    (h : i+j+k+l+n=q) (e : x+y≤k) :
    Root.accumulate (Root.pairs U 2) (peer q f) n i j k x y z =
      shifted (parallel U) f n (i+j) (x+y) (k-(x+y)) l := by
  induction n generalizing i j k l x y z with
  | zero =>
    rw [shift_zero]
    change f (i+j) (x+y) (k-(x+y)) (q-i-j-k) = _
    rw [show q-i-j-k=l by omega]
  | succ n ih =>
    change Root.expand (Root.pairs U 2) (Root.accumulate (Root.pairs U 2) (peer q f) n) i j k x y z = _
    rw [expand2,shift_step,
      ih (i+1) j k l x y (z+1) (by omega) e,
      ih i j (k+1) l (x+1) y z (by omega) (by omega),
      ih i (j+1) k l x y (z+1) (by omega) e,
      ih i j (k+1) l x (y+1) z (by omega) (by omega),
      ih i j (k+1) l x y (z+1) (by omega) (by omega),
      ih i j k (l+1) x y z (by omega) e]
    rw [show i+1+j=i+j+1 by omega,show x+1+y=x+y+1 by omega,
      show x+(y+1)=x+y+1 by omega,
      show k+1-(x+y+1)=k-(x+y) by omega,show k+1-(x+y)=k-(x+y)+1 by omega]
    simp [parallel,copies]
    ring

theorem single2 (U q : ℕ) (f : Quad) : run U q 2 (peer q f) = quad (parallel U) q f := by
  rw [run,position2 U q f q 0 0 0 0 0 0 0 (by omega) (by omega)]
  exact unshift _ _ _

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Fold opposite-parity labels into the remaining two direct and two side populations.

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

def opposite (f : Quad) : Root.Numbers :=
  fun a b c x y z => f (a+b) (x+y) c z

theorem position3 (U : ℕ) (f : Quad) (n i j k x y z : ℕ) :
    Root.accumulate (Root.pairs U 3) (opposite f) n i j k x y z =
      shifted (separate U) f n (i+j) (x+y) k z := by
  induction n generalizing i j k x y z with
  | zero => rw [shift_zero]; rfl
  | succ n ih =>
    change Root.expand (Root.pairs U 3) (Root.accumulate (Root.pairs U 3) (opposite f) n) i j k x y z = _
    rw [expand3,shift_step,ih,ih,ih,ih,ih,ih]
    rw [show i+1+j=i+j+1 by omega,show x+1+y=x+y+1 by omega]
    simp [separate,copies]
    ring

theorem single3 (U q : ℕ) (f : Quad) : run U q 3 (opposite f) = quad (separate U) q f := by
  rw [run,position3]
  exact unshift _ _ _

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reduce the side charges to three or four independent population counts.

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

theorem split_collapse (u v n : ℕ) (f : ℕ → ℕ) :
    split u v n (fun i j => f (i+j)) = (u+v)^n * f n := by
  induction n generalizing f with
  | zero => simp [split_zero]
  | succ n ih =>
    rw [split_step]
    have h := ih (fun i => f (i+1))
    simp only [show ∀ i j : ℕ, i+1+j=i+j+1 by intros; omega,←Nat.add_assoc]
    rw [h,pow_succ]
    ring

abbrev Three := ℕ → ℕ → ℕ → ℕ

def solo (p : Pop) (q : ℕ) (f : Three) :=
  split 1 1 q fun n m => (p 0+p 1)^n * split (p 2) (p 3) m (f n)

theorem quad_solo (p : Pop) (q : ℕ) (f : Three) :
    quad p q (fun a b => f (a+b)) = solo p q f := by
  unfold quad solo charges
  apply congrArg (split 1 1 q)
  funext n m
  exact split_collapse _ _ _ (fun k => split (p 2) (p 3) m (f k))

def self (U q : ℕ) (W : Prices) (s : Bool) :=
  solo (Live.weights U) q (sameBill U s (W.far s) (W.near s) (W.joint s s))

theorem self0 (U q : ℕ) (W : Prices) (s t : Bool) :
    run U q 0 (rest q U W s t) = self U q W s := by
  rw [self,←quad_solo,←single0]
  apply congrArg (run _ _ _)
  funext x b c i j k
  simp only [rest,sameFee,single,Live.Radix.force_eq]

theorem self1 (q : ℕ) (W : Prices) :
    run 64 q 1 (rest q 64 W false false) = self 64 q W false := by
  rw [self,←quad_solo,←single1]
  apply congrArg (run _ _ _)
  funext x b c i j k
  simp only [rest,sameFee,single,Live.Radix.force_eq]

theorem match2 (U q : ℕ) (W : Prices) (s t : Bool) :
    run U q 2 (side q U W 2 s t) = quad (parallel U) q (feeAt q U W s t 2) := by
  rw [←single2]
  apply congrArg (run _ _ _)
  funext x b c i j k
  simp only [side,eq_self,if_true,peer,scanFee,Live.Radix.force_eq]

theorem match3 (U q : ℕ) (W : Prices) (s t : Bool) :
    run U q 3 (side q U W 3 s t) = quad (separate U) q (feeAt q U W s t 3) := by
  rw [←single3]
  apply congrArg (run _ _ _)
  funext x b c i j k
  simp only [side,if_neg (by decide : (3:Fin 4)≠2),opposite,scanFee,Live.Radix.force_eq]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Propose the three rank tariffs on a common collection of passive averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

structure Coefficients where
  full : Array Flights
  off : Array Flights
  far : Array Flights
  close : Array Flights
  ranks : Array Mat

def build (M : Grid) : Elab.Command.CommandElabM Coefficients := do
  let ranks ← #[`Pair54.Row.Live.High.Cache.raw2,`Pair54.Row.Live.High.Cache.syn2,
    `Pair54.Row.Live.High.Cache.broad2].mapM Invoice.Fast.Draft.loadGrid
  let xs := Array.range (M.q+1)
  let ys := Array.range (min M.q 12 + 1)
  let f := xs.map fun x => Computed.Draft.draws (M.q-x) fun i j => M.quoted 0 0 x 0 i j false
  let g := ys.map fun x => Computed.Draft.draws (M.q-x) fun i j => M.quoted 0 0 x 0 i j true
  let u := ys.map fun x => Computed.Draft.draws (M.q-x) (M.far 0 x 0)
  let v := ys.map fun x => Computed.Draft.draws (M.q-x) fun i j => Id.run do
    let mut r := 0
    for k in [1:j+1] do r := max r (M.close 0 k x 0 i j)
    return r*r
  return ⟨f,g,u,v,ranks⟩

def passive (V : Array Flights) (c d x j : ℕ) := Computed.Draft.cell (Computed.Draft.row V x c d) 0 j

def allLabels (C : Coefficients) (n c d : ℕ) : ℕ := Id.run do
  let mut v := Computed.Draft.triangular n (passive C.full c d)
  for i in [:n] do v := Computed.Draft.advance true (n-i-1) v
  return 16*Computed.Draft.cell v 0 0

def fee (C : Coefficients) (z n x i j : ℕ) :=
  Invoice.Fast.Draft.term (Computed.Draft.cell (C.ranks[z]!) n x) (Invoice.Fast.Draft.slot n i j)

def two (C : Coefficients) (z n x : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let mut t := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let f := fee C z n x i j
      if f > 0 then t := t + f*g i j
  return Invoice.Fast.Draft.lower t (2^176)

theorem terminal_slot : Invoice.Fast.Draft.slot 12 12 0 = 90 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Propose both coincident-root menus using externally checkable scalar values.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def small (z n x : ℕ) (near : Bool) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let L := Rounded.choice (if z=2 then 32 else 16) (z==1)
  let k := if near then 17 else 16
  let mut total := 0
  for u in [:n+1] do
    for v in Book.sparse L true x (n-x) k u do
      let i := v%8
      let b := v/8%8
      let j := v/64%8
      let code := j+8*u+64*i
      let M := Book.sparse L true x (n-x) k b
      let f := (M.find? fun w => w%512==code).getD 0
      if f > 0 then
        total := total + Invoice.Fast.Draft.up ((v/512)*(f/512)) * (g u i*g b j)
  return Invoice.Fast.Draft.lower total (16^n*512^(2+x))

def different (C : Coefficients) (z n x c d : ℕ) : ℕ := Id.run do
  let g := passive C.far c d
  let h := fun i j => Invoice.Fast.Draft.up (passive C.close c d i j)
  if n ≤ 5 then return small z n x false g + small z n x true h
  let a := two C z n x fun i j =>
    Invoice.Fast.Draft.lower ((1024*(n-i-j)+14)*g i j*g i j) (1024*i+1)
  let mut b := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let f := Invoice.Fast.Draft.up (fee C z n x i j * fee C z n x j i)
      if f > 0 then b := b + f*h i j*h j i
  return a + Invoice.Fast.Draft.lower b (2^176)

def fill (q : ℕ) (C : Coefficients) : Mat := Id.run do
  let mut out := Invoice.Fast.Draft.matrix 6 107
  for n in [1:q+1] do
    if n > 12 then
      for c in [:q+1-n] do
        let v := allLabels C n c (q-n-c)
        for z in [:6] do out := Invoice.Fast.Draft.put out z (n+78) c v
    else
      for x in [1:n+1] do
        let k := n*(n+1)/2+x
        for c in [:q+1-n] do
          let d := q-n-c
          for z in [:3] do
            let a := different C z n x c d
            out := Invoice.Fast.Draft.put out z k c (a+two C z n x (passive C.full c d))
            out := Invoice.Fast.Draft.put out (z+3) k c (a+two C z n x (passive C.off c d))
  return out

theorem last_positions : index 12 12 = 90 ∧ index 28 28 < 107 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Expose a deterministic leaf-charge proposal and partitioned kernel checks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

elab "leafBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast ++ src.getId
  let M : Grid := ⟨q.getNat,false,false,false,← Invoice.Fast.Draft.loadGrid name⟩
  let C ← build M
  Pair54.Split.proofTable dst.getId ((fill M.q C).toList.map Array.toList)

open Pair54.Flow (force)
open Invoice.Fast (Sheet)

noncomputable def subrange (f : ℕ → Bool) (a b : ℕ) :=
  Fixed.all (Nat.sub b a) fun i => force (Nat.add i a) f

def VerifiedOn (f : ℕ → Bool) (a b : ℕ) := ∀ n, a ≤ n → n < b → f n = true

variable {f : ℕ → Bool} {a b c q : ℕ} {Z M : Sheet}
theorem atRange (h : subrange f a b = true) : VerifiedOn f a b := by
  intro n ha hb
  have E := Fixed.all_true h (show n-a < b-a by omega)
  simpa only [Pair54.Row.Live.Radix.force_eq,Nat.add_eq,Nat.sub_add_cancel ha] using E

theorem join (h : VerifiedOn f a b) (g : VerifiedOn f b c) : VerifiedOn f a c := by
  intro n ha hc
  by_cases hn : n < b
  · exact h n ha hn
  exact g n (by omega) hc

theorem leaf_verified (h : VerifiedOn (level q Z M) 0 (q+1)) : Verified q Z M :=
  fun n hn => h n (Nat.zero_le _) (Nat.lt_succ_of_le hn)

syntax "leafCuts%[" num,* "]" : term
macro_rules
  | `(leafCuts%[]) => `(atRange (by decide +kernel))
  | `(leafCuts%[$b:num]) => `(join (b := $b) (atRange (by decide +kernel)) (atRange (by decide +kernel)))
  | `(leafCuts%[$b:num, $rest:num,*]) =>
      `(join (b := $b) (atRange (by decide +kernel)) (leafCuts%[$rest,*]))

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Prepare the passive averages for the first-round proposal.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def first (c : Bool) (n : ℕ) (v : Mat) : Mat :=
  Computed.Draft.triangular n fun i j =>
    let a := Computed.Draft.cell v i j
    let b := Computed.Draft.cell v i (j+1)
    if c then Invoice.Fast.Draft.lower (12*a+3*b+Computed.Draft.cell v (i+1) j) 16
    else Invoice.Fast.Draft.lower (3*a+b) 4

def branches (q : ℕ) (g : ℕ → ℕ → ℕ) : Flights := Id.run do
  let mut out := #[]
  let mut L := Computed.Draft.triangular q g
  for c in [:q+1] do
    let mut line := #[L]
    let mut k := L
    for d in [:q-c] do
      k := first false (q-c-d-1) k
      line := line.push k
    out := out.push line
    if c < q then L := first true (q-c-1) L
  return out

abbrev FlightsByRoot := Array Flights

def prepare (q : ℕ) (g : ℕ → ℕ → ℕ → ℕ) : FlightsByRoot :=
  (Array.range (q+1)).map fun x => branches (q-x) (g x)

def table (M : Mat) (z x b c : ℕ) :=
  if x=0 ∧ b<16 then 0 else Invoice.Fast.Draft.get M z (index (x+b) x) c

def forced (n : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let mut v := Computed.Draft.triangular n g
  for i in [:n] do v := first true (n-i-1) v
  return Computed.Draft.cell v 0 0

def paid (C : Mat) (n x : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  if x=0 ∧ n<16 then return 0
  if n>18 then return forced n g
  let v := Computed.Draft.cell C n x
  let mut z := 0
  for i in [:n+1] do
    for j in [:n+1-i] do
      let p := Invoice.Fast.Draft.term v (Invoice.Fast.Draft.slot n i j)
      if p > 0 then z := z + p*g i j
  return Invoice.Fast.Draft.lower z (2^176)

theorem first_traffic : Pair54.Row.Live.High.hits 0 = ![1,0,3,12] := by
  funext i
  fin_cases i <;> decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Propose five active-count aggregates for the initial charges.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def twin (C : Mat) (n x : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let b := n-x
  if n<16 ∧ (x=0 ∨ b=0) then return 0
  if n>12 then return forced n g
  if n>6 then return Invoice.Fast.Draft.up (paid C n x g * paid C n b g)
  let v := Twin.checkedWords x b
  let mut total := 0
  for i in [:49] do
    let a := (v >>> (104*i)) &&& (2^104-1)
    if a>0 then total := total+a*g (i%7) (i/7)
  return Invoice.Fast.Draft.lower total (16^n*512^(n+2))

def binomial (n k : ℕ) :=
  (Array.range k).foldl (fun r i => r*(n-i)/(i+1)) 1

def sidesAt (U n x : ℕ) :=
  if U=64 then binomial n x
  else if x=n then (if U=16 then 4 else 2)^x else 0

def costs (q U : ℕ) (C : Mat) (twice : Bool) (V : FlightsByRoot) : Array ℕ := Id.run do
  let mut out := #[]
  for n in [:q+1] do
    let mut total := 0
    for c in [:q-n+1] do
      let d := q-n-c
      let mut a := 0
      for x in [:n+1] do
        let w := sidesAt U n x
        if w>0 then
          let f := if twice then twin else paid
          a := a+w*f C n x (passive V c d)
      total := total + a*binomial (q-n) c*(if U=16 then 28 else 30)^c*32^d
    out := out.push (total*binomial q n)
  return out

def ready (M : Mat) (q : ℕ) : Elab.Command.CommandElabM Mat := do
  let C ← Invoice.Fast.Draft.loadGrid `Pair54.Row.Live.High.Cache.start2
  let mut out := #[]
  for z in [:3] do
    let V := prepare q (table M (z+3))
    if z=2 then
      out := out.push (costs q 32 C false V)
      out := out.push (costs q 64 C false V)
    else out := out.push (costs q 16 C false V)
  return out.push (costs q 64 C true (prepare q (table M 2)))

theorem direct_weights : sidesAt 64 6 2 = 15 ∧ sidesAt 16 6 6 = 4096 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Check the five proposed sums one active count at a time.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open First.Parts
open Pair54.Flow (force)
open Invoice.Fast (Sheet)

elab "initialBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated ++ src.getId
  let M ← Invoice.Fast.Draft.loadGrid name
  let S ← ready M q.getNat
  Pair54.Split.proofTable dst.getId (S.toList.map Array.toList)

def read (S : Sheet) (z n : ℕ) := ((S.getD z []).getD n 0)

noncomputable def feeAt (p : Pair54.Row.Live.Pop) (f : Quad) (q n : ℕ) :=
  force (q-n) fun m => Pair54.Flow.choose q n * charges p f n m

noncomputable def replay (q : ℕ) (M : Sheet) (z : ℕ) :=
  let U := if z<2 then 16 else if z=2 then 32 else 64
  let s := z==1
  let W := listed q U [] M ⟨[],[]⟩
  let f := if z=4 then fastTwin (W.full false)
    else fun x b c _ => Rounded.axis false U q s (W.off s) x b c
  feeAt (Pair54.Row.Live.weights U) f q

noncomputable def initialLevel (q : ℕ) (M S : Sheet) (n : ℕ) :=
  Fixed.all 5 fun z => Nat.beq (read S z n) (replay q M z n)

noncomputable def receipt (S : Sheet) (q z : ℕ) := Fixed.roll (q+1) (read S z)

theorem feeAt_sum (p : Pair54.Row.Live.Pop) (f : Quad) (q : ℕ) :
    Fixed.roll (q+1) (feeAt p f q) = First.Parts.quad p q f := by
  simp only [Fixed.roll_eq,feeAt,Pair54.Row.Live.Radix.force_eq,Pair54.Row.Live.Radix.choose_eq,
    First.Parts.quad,split_sum,one_pow,one_mul]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Reassemble the first three certified root totals.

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

namespace Rated.Plan
open First.Parts
open Invoice.Fast (Sheet)
variable {M S : Sheet}

abbrev Signed (q : ℕ) (M S : Sheet) := VerifiedOn (initialLevel q M S) 0 (q+1)

theorem replay_eq (A : Signed q M S) {z : ℕ} (h : z<5) :
    receipt S q z = Fixed.roll (q+1) (replay q M z) := by
  simp only [receipt,Fixed.roll_eq]
  refine sum_congr rfl fun n hn => ?_
  have t := A n (Nat.zero_le _) (mem_range.mp hn)
  rw [initialLevel] at t
  have e := Fixed.all_true t h
  exact Nat.eq_of_beq_eq_true e

theorem raw_eq (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    receipt S q 0 = First.Parts.direct 16 q (listed q 16 Z M T) false := by
  rw [replay_eq A (by decide : 0<5)]
  unfold replay
  exact feeAt_sum _ _ _

theorem syn_eq (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    receipt S q 1 = First.Parts.direct 16 q (listed q 16 Z M T) true := by
  rw [replay_eq A (by decide : 1<5)]
  unfold replay
  exact feeAt_sum _ _ _

theorem broad_eq (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    receipt S q 2 = First.Parts.direct 32 q (listed q 32 Z M T) false := by
  rw [replay_eq A (by decide : 2<5)]
  unfold replay
  exact feeAt_sum _ _ _

end Rated.Plan

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reassemble both owner-64 charges and add the root totals.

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

namespace Rated.Plan
open First.Parts
open Invoice.Fast (Sheet)
variable {M S : Sheet}

theorem broad64_eq (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    receipt S q 3 = First.Parts.direct 64 q (listed q 64 Z M T) false := by
  rw [replay_eq A (by decide : 3<5)]
  unfold replay
  exact feeAt_sum _ _ _

theorem twin_eq (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    receipt S q 4 = double q (listed q 64 Z M T) := by
  rw [replay_eq A (by decide : 4<5)]
  unfold replay
  exact feeAt_sum _ _ _

def subtotal (U q : ℕ) (S : Sheet) :=
  if U=16 then 10*receipt S q 0 + 6*receipt S q 1
  else if U=32 then 32*receipt S q 2
  else 64*receipt S q 3 + 64*receipt S q 4

theorem subtotal_eq (hu : Pair54.Lane.Route U) (A : Signed q M S) (Z : Sheet) (T : Computed.Book) :
    subtotal U q S = First.Parts.initial U q (listed q U Z M T) := by
  rw [←origin_eq hu]
  rcases hu with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [subtotal,origin,raw_eq A Z T,syn_eq A Z T,broad_eq A Z T,
      broad64_eq A Z T,twin_eq A Z T]

end Rated.Plan

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read common pointwise upper bounds for both owner tariffs.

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

namespace Board
open Pair54.Flow (force)
open Invoice.Fast (Sheet)
open Live.High.Up (Table)

def axis (U : ℕ) (far : Bool) :=
  Nat.add (if U=16 then 0 else 2) (cond far 1 0)

def slot (q x b : ℕ) := Nat.add (Nat.mul x (Nat.add q 1)) b

def item (q : ℕ) (B : Sheet) (U : ℕ) (far : Bool) : Table := fun x b c =>
  Computed.get B (axis U far) (slot q x b) c

def rate (q : ℕ) (B : Sheet) (U : ℕ) (far : Bool) : Table := fun x b c =>
  cond (Nat.ble (Nat.add (Nat.add x b) c) q) (item q B U far x b c) (2^512)

theorem inside {x b c : ℕ} (h : x+b+c≤q) (B : Sheet) (U : ℕ) (far : Bool) :
    rate q B U far x b c = item q B U far x b c := by
  simp only [rate,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,if_pos h]

theorem outside {x b c : ℕ} (h : q<x+b+c) (B : Sheet) (U : ℕ) (far : Bool) :
    rate q B U far x b c = 2^512 := by
  simp only [rate,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,if_neg (not_le_of_gt h)]

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check monotonicity on adjacent entries and extend it to all counters.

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

namespace Board
open Pair54.Flow (force)
open Invoice.Fast (Sheet)
open Live.High.Up (Table)

def edges (F : Table) (x b c : ℕ) :=
  Nat.ble (F x b c) (force (Nat.add b 1) (fun j => F x j c)) &&
  Nat.ble (F x b c) (force (Nat.add c 1) (F x b))

def Good (q : ℕ) (F : Table) := ∀ x b c, x+b+c≤q → edges F x b c = true

variable {B : Sheet}

theorem steps (H : Good q (rate q B U true)) (x b c : ℕ) :
    rate q B U true x b c ≤ rate q B U true x (b+1) c ∧
    rate q B U true x b c ≤ rate q B U true x b (c+1) := by
  by_cases e : x+b+c ≤ q
  · simpa only [edges,Bool.and_eq_true,Nat.ble_eq,Live.Radix.force_eq,Nat.add_eq]
      using H _ _ _ e
  rw [outside (by omega : q<x+b+c),outside (by omega : q<x+(b+1)+c),
    outside (by omega : q<x+b+(c+1))]
  exact ⟨le_rfl,le_rfl⟩

theorem mono (H : Good q (rate q B U true)) (x : ℕ) {b c u v : ℕ} (h : b≤u) (p : c≤v) :
    rate q B U true x b c ≤ rate q B U true x u v := by
  have E : Monotone (fun i => rate q B U true x i c) :=
    monotone_nat_of_le_succ (fun i => (steps H x i c).1)
  have D : Monotone (rate q B U true x u) :=
    monotone_nat_of_le_succ (fun j => (steps H x u j).2)
  exact (E h).trans (D p)

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the smoothed charge from its unsmoothed entries and adjacent comparisons.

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

namespace Board
open Pair54.Flow (force)
open Invoice.Fast (Sheet)
open Live.High.Up (Table)
open Rated (near store)
variable {M B : Sheet} {T : Computed.Book}

def claim (q : ℕ) (M B : Sheet) (T : Computed.Book) (U : ℕ) (s : Bool) (x b c : ℕ) :=
  let n := Rated.near (store q U [] M) s
  Nat.ble (n x b c) (item q B U false x b c) &&
    Nat.ble (Rounded.combined q T U s n x b c) (item q B U true x b c)

def Supports (q : ℕ) (M B : Sheet) (T : Computed.Book) (U : ℕ) :=
  ∀ s x b c, x+b+c≤q → claim q M B T U s x b c = true

theorem lower (H : Supports q M B T U) (s : Bool) (x b c : ℕ) (e : x+b+c≤q) :
    Rated.near (store q U [] M) s x b c ≤ rate q B U false x b c ∧
    Rounded.combined q T U s (Rated.near (store q U [] M) s) x b c ≤ rate q B U true x b c := by
  simpa only [claim,Bool.and_eq_true,Nat.ble_eq,inside e] using H s x b c e

theorem upper (H : Supports q M B T U) (G : Good q (rate q B U true))
    (s : Bool) (x b c : ℕ) (e : x+b+c≤q) :
    Rounded.robust q T U s (Rated.near (store q U [] M) s) x b c ≤ rate q B U true x b c := by
  unfold Rounded.robust Rounded.smoothed Separate.hull
  refine Separate.peak_le fun i hi => Separate.peak_le fun j hj => ?_
  exact (lower H s x i j (by omega)).2.trans (mono G x (by omega) (by omega))

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Inspect exactly the feasible triples for each of the three leaf columns.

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

namespace Board
open Pair54.Flow (force)
open Invoice.Fast (Sheet)
variable {M B : Sheet} {T : Computed.Book}

def sample (q : ℕ) (M B : Sheet) (T : Computed.Book) (x b c : ℕ) :=
  claim q M B T 16 false x b c && claim q M B T 16 true x b c &&
  claim q M B T 32 false x b c &&
    edges (rate q B 16 true) x b c && edges (rate q B 32 true) x b c

def level (q : ℕ) (M B : Sheet) (T : Computed.Book) (n : ℕ) :=
  Fixed.all (Nat.add n 1) fun x => force (Nat.sub n x) fun b =>
    Fixed.all (Nat.add (Nat.sub q n) 1) fun c => sample q M B T x b c

abbrev Valid (q : ℕ) (M B : Sheet) (T : Computed.Book) :=
  Rated.Plan.VerifiedOn (level q M B T) 0 (q+1)

theorem read (V : Valid q M B T) (x b c : ℕ) (h : x+b+c≤q) :
    sample q M B T x b c = true := by
  have E := V (x+b) (by omega) (by omega)
  rw [level] at E
  have D := Fixed.all_true E (show x<x+b+1 by omega)
  simp only [Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.add_sub_cancel_left] at D
  have K := Fixed.all_true D (show c<q-(x+b)+1 by omega)
  exact K

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover pointwise coverage and monotonicity at each owner count.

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

namespace Board
open Invoice.Fast (Sheet)
variable {M B : Sheet} {T : Computed.Book}

theorem claims (hu : Pair54.Lane.Route U) (V : Valid q M B T) : Supports q M B T U := by
  intro s x b c h
  have E := read V x b c h
  simp only [sample,Bool.and_eq_true] at E
  rcases hu with rfl|rfl|rfl
  · cases s
    · exact E.1.1.1.1
    exact E.1.1.1.2
  · cases s <;> exact E.1.1.2
  cases s <;> exact E.1.1.2

theorem growth (hu : Pair54.Lane.Route U) (V : Valid q M B T) : Good q (rate q B U true) := by
  intro x b c h
  have E := read V x b c h
  simp only [sample,Bool.and_eq_true] at E
  rcases hu with rfl|rfl|rfl
  · exact E.1.2
  · exact E.2
  exact E.2

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound both assigned rates on admissible traffic.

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

namespace Board
open Invoice.Fast (Sheet)
open Rated (listed)
open Rounded (readTable)
variable {M B : Sheet} {T : Computed.Book}

theorem near_eq (q U : ℕ) (Z M : Sheet) (s : Bool) :
    Rated.near (Rated.store q U Z M) s = Rated.near (Rated.store q U [] M) s := by
  simp only [Rated.near,Rated.store]

theorem close (hu : Pair54.Lane.Route U) (V : Valid q M B T) (Z : Sheet) (s : Bool) (a : Marks q) :
    Opening.read (readTable ((listed q U Z M T).near s)) a ≤
    Opening.read (readTable (rate q B U false)) a := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  simp only [listed,Rated.chargeBook,near_eq q U Z]
  exact Fixed.mono Fixed.one (lower (claims hu V) s (population a 0) (population a 1) (population a 2) (by omega)).1

theorem far (hu : Pair54.Lane.Route U) (V : Valid q M B T) (Z : Sheet) (s : Bool) (a : Marks q) :
    Opening.read (readTable ((listed q U Z M T).far s)) a ≤
    Opening.read (readTable (rate q B U true)) a := by
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  simp only [listed,Rated.chargeBook,First.tabulate_eq,near_eq q U Z]
  exact Fixed.mono Fixed.one (upper (claims hu V) (growth hu V) s (population a 0) (population a 1)
    (population a 2) (by omega))

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Install one pair of checked pointwise rates for all first labels.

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

namespace Board
open Invoice.Fast (Card Sheet)
open First (Prices Paid)
open Rated (listed)
variable {M B Z : Sheet} {T : Computed.Book}

noncomputable def amend (q U : ℕ) (Z M B : Sheet) (T : Computed.Book) : Prices :=
  { listed q U Z M T with
    near := fun _ => rate q B U false
    far := fun _ => rate q B U true }

theorem paid (hu : Pair54.Lane.Route U) (E : Paid q U (listed q U Z M T))
    (V : Valid q M B T) : Paid q U (amend q U Z M B T) where
  full := E.full
  off := E.off
  near s t a b h := (E.near s t a b h).trans (mul_le_mul
    (close hu V Z s a) (close hu V Z t b) (Fixed.nn _ _) (Fixed.nn _ _))
  far s t a b h := (E.far s t a b h).trans (mul_le_mul
    (far hu V Z s a) (far hu V Z t b) (Fixed.nn _ _) (Fixed.nn _ _))
  inc _ x _ _ _ _ h e := Fixed.mono _ (mono (growth hu V) x h e)
  joint := E.joint
  shared := E.shared

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine independently bounded initial, meeting and side sums after replacing the rates.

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

namespace Board
open Invoice.Fast (Card Sheet)
open First.Parts (sides group meeting)
open Rated (listed)
variable {M B Z S : Sheet} {T : Computed.Book}

theorem check (hu : Pair54.Lane.Route U) [NeZero U]
    (E : Card.Earned q 6 Z) (V : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (H : Valid q M B T) (A : Rated.Plan.Signed q M S)
    {w x y z : ℕ}
    (i : Rated.Plan.subtotal U q S * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U (listed q U Z M T) q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q (amend q U Z M B T) * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (h : x+y+z ≤ w) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu A Z T] at i
  exact First.Parts.check hu (paid hu (Rated.listed_ok E V J U) H) i j k h

end Board

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Distribute three- and four-population costs over independent upper terms.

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

theorem split_add (a b n : ℕ) (f g : Amount) :
    split a b n (fun i j => f i j + g i j) = split a b n f + split a b n g := by
  simpa only [one_mul] using split_linear a b n 1 1 f g

theorem quad_add (p : Pop) (q : ℕ) (f g : Quad) :
    quad p q (fun x y i j => f x y i j + g x y i j) = quad p q f + quad p q g := by
  have E : charges p (fun x y i j => f x y i j + g x y i j) =
      fun x y => charges p f x y + charges p g x y := by
    funext x y
    simp only [charges,split_add]
  rw [quad,E,split_add]
  rfl

theorem solo_add (p : Pop) (q : ℕ) (f g : Three) :
    solo p q (fun x i j => f x i j + g x i j) = solo p q f + solo p q g := by
  simp only [solo,split_add,mul_add]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate the same-root charge into common rates and small joint terms.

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
open Live.High.Up (Table)

def selfBond (g : Joined) (n c d : ℕ) :=
  if n=0 then 0 else if n≤7 then sameScan g n c d else 0

def selfBase (F N : Table) (n c d : ℕ) :=
  if n=0 then 0 else if n≤7 then Fixed.crop (Book.rowDen 2 n 0)
    (Book.squareScan Book.atlasF2 false false n 0 (farPay F c d))
  else tailNear 16 false N n c d + Rounded.estimate 16 false false false n 0 (farPay F c d)

theorem sameBill_split (U : ℕ) (s : Bool) (F N : Table) (g : Joined) :
    sameBill U s F N g = fun n c d => selfBase F N n c d + selfBond g n c d := by
  funext n c d
  simp only [sameBill,selfBase,selfBond]
  split_ifs
  · rw [zero_add]
  · rw [add_comm]
  rw [add_zero]
  rfl

theorem self_split (U q : ℕ) (W : Prices) (s : Bool) :
    self U q W s = solo (Live.weights U) q (selfBase (W.far s) (W.near s)) +
      solo (Live.weights U) q (selfBond (W.joint s s)) := by
  rw [self,sameBill_split,solo_add]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate the distinct-root charge into common rates and small joint terms.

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
open Live.High.Up (Table)

def sideBond (d : Fin 4) (g : Joined) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then closeFee d g n m c e else 0

noncomputable def sideBase (q : ℕ) (d : Fin 4) (F N : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then apartFee d F F n m c e
  else
    let x := c + (if d=2 then m else 0)
    let y := (if d=2 then c else e) + (if d=2 then n else 0)
    (if d=2 then 3 else 4) * legs q 16 false false N N n m x y +
    12 * legs q 16 false false F F n m x y

theorem legs_eq (q U : ℕ) (s t : Bool) (F : Table) :
    legs q U s t F F = legs q 16 false false F F := by
  funext n m c e
  simp only [legs,square,Rounded.axis,Bool.false_eq_true,if_false]

theorem feeAt_split (q U : ℕ) (W : Prices) (s t : Bool) (d : Fin 4)
    (e : W.far t = W.far s) (h : W.near t = W.near s) :
    feeAt q U W s t d = fun n m c f =>
      sideBase q d (W.far s) (W.near s) n m c f + sideBond d (W.joint s t) n m c f := by
  funext n m c f
  simp only [feeAt,sideBase,sideBond,e,h]
  by_cases a : n=0 ∨ m=0
  · simp only [if_pos a,zero_add]
  rw [if_neg a,if_neg a,if_neg a]
  by_cases b : n≤7 ∧ m≤7
  · simp only [if_pos b]
    exact add_comm _ _
  simp only [if_neg b,add_zero,legs_eq q U s t]

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the three common cost functions and their label-sensitive complements.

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
open Invoice.Fast (Sheet)
open Board (amend)

def box (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  (Rated.listed q U [] M T).joint

theorem box_eq (q U : ℕ) (Z M B : Sheet) (T : Computed.Book) :
    (amend q U Z M B T).joint = box q U M T := by
  funext s t
  simp only [amend,box,Rated.listed,Rated.chargeBook,Board.near_eq q U Z]

def mine (q U : ℕ) (B : Sheet) :=
  solo (Live.weights U) q (selfBase (Board.rate q B U true) (Board.rate q B U false))

noncomputable def others (q U : ℕ) (B : Sheet) (d : Fin 4) :=
  quad (if d=2 then parallel U else separate U) q
    (sideBase q d (Board.rate q B U true) (Board.rate q B U false))

def localJoint (q U : ℕ) (M : Sheet) (T : Computed.Book) (s : Bool) :=
  solo (Live.weights U) q (selfBond (box q U M T s s))

def remoteJoint (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (s t : Bool) :=
  quad (if d=2 then parallel U else separate U) q (sideBond d (box q U M T s t))

theorem self_eq (q U : ℕ) (Z M B : Sheet) (T : Computed.Book) (s : Bool) :
    self U q (amend q U Z M B T) s = mine q U B + localJoint q U M T s := by
  rw [self_split,box_eq]
  rfl

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect all weighted distinct-root terms.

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
open Invoice.Fast (Sheet)
open Board (amend)

theorem peer_eq (q U : ℕ) (Z M B : Sheet) (T : Computed.Book) (s t : Bool) :
    run U q 2 (side q U (amend q U Z M B T) 2 s t) =
      others q U B 2 + remoteJoint q U M T 2 s t := by
  rw [match2,feeAt_split q U (amend q U Z M B T) s t _ rfl rfl,quad_add,box_eq]
  rfl

theorem opposite_eq (q U : ℕ) (Z M B : Sheet) (T : Computed.Book) (s t : Bool) :
    run U q 3 (side q U (amend q U Z M B T) 3 s t) =
      others q U B 3 + remoteJoint q U M T 3 s t := by
  rw [match3,feeAt_split q U (amend q U Z M B T) s t _ rfl rfl,quad_add,box_eq]
  rfl

def repeats (U : ℕ) := if U=64 then 128 else U

noncomputable def basePrice (q U : ℕ) (B : Sheet) :=
  repeats U*mine q U B +
    blend U 2 (fun _ _ => others q U B 2) + blend U 3 (fun _ _ => others q U B 3)

def jointPrice (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  (if U=16 then 10*localJoint q U M T false + 6*localJoint q U M T true
   else repeats U*localJoint q U M T false) +
  blend U 2 (remoteJoint q U M T 2) + blend U 3 (remoteJoint q U M T 3)

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Decompose the remaining first-leaf bill into two independently verifiable terms.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace First.Parts
open Invoice.Fast (Sheet)
open Board (amend)

theorem sides_eq (hu : Pair54.Lane.Route U) (q : ℕ) (Z M B : Sheet) (T : Computed.Book) :
    sides U q (amend q U Z M B T) = basePrice q U B + jointPrice q U M T := by
  rcases hu with rfl|rfl|rfl <;>
    simp (config := {decide := true}) [sides,group,twinGroup,peer_eq,opposite_eq,self0,self1,
      self_eq,basePrice,jointPrice,repeats,blend] <;> ring

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reuse both 32-owner estimates for 64 owners by the exact multiplicity ratio.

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
open Invoice.Fast (Sheet)

theorem base_scale (q : ℕ) (B : Sheet) :
    basePrice q 64 B = 4*basePrice q 32 B := by
  have E : mine q 64 B = mine q 32 B := rfl
  have F : others q 64 B 2 = others q 32 B 2 := rfl
  have G : others q 64 B 3 = others q 32 B 3 := rfl
  simp (config := {decide := true}) [basePrice,repeats,blend,E,F,G]
  ring

theorem joint_scale (q : ℕ) (M : Sheet) (T : Computed.Book) :
    jointPrice q 64 M T = 4*jointPrice q 32 M T := by
  have E : localJoint q 64 M T false = localJoint q 32 M T false := rfl
  have F : remoteJoint q 64 M T 2 false false = remoteJoint q 32 M T 2 false false := rfl
  have G : remoteJoint q 64 M T 3 false false = remoteJoint q 32 M T 3 false false := rfl
  simp (config := {decide := true}) [jointPrice,repeats,blend,E,F,G]
  ring

end First.Parts

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Propose a monotone upper table from the leaf and separate opening tariffs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def get512 (T : Mat) (z k c : ℕ) :=
  ((Computed.Draft.cell T z k) >>> (512*c)) &&& (2^512-1)

def bound (M T : Mat) (q x b c : ℕ) (u : Bool) : ℕ × ℕ := Id.run do
  let mut n := 0
  let mut f := 0
  for z in [(if u then 2 else 0):(if u then 3 else 2)] do
    n := max n (Invoice.Fast.Draft.up (table M z x b c))
    if 0<x ∧ x+b≤Computed.limit q then
      f := max f (get512 T z (Computed.singleSlot x b) c)
  if 0<x ∧ x+b≤Computed.limit q then
    return (n,max f (Invoice.Fast.Draft.lower n 16))
  return (n,16*n)

def board (M T : Mat) (q : ℕ) : Mat := Id.run do
  let mut v := Invoice.Fast.Draft.matrix 4 ((q+1)^2)
  for u in [:2] do
    for x in [:q+1] do
      for b in [:q-x+1] do
        let k := Board.slot q x b
        for c in [:q-x-b+1] do
          let (n,f) := bound M T q x b c (u==1)
          let a := if b=0 then 0 else get512 v (2*u+1) (k-1) c
          let e := if c=0 then 0 else get512 v (2*u+1) k (c-1)
          v := Computed.Draft.inject v (2*u) k c n
          v := Computed.Draft.inject v (2*u+1) k c (max a (max e f))
  return v

theorem board_size : Board.slot 28 28 0 = 812 ∧ Computed.singleSlot 10 0 = 90 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Build a rate table from the two literal inputs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

elab "rateBook " leaves:ident singles:ident dst:ident q:num : command => do
  let a := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated ++ leaves.getId
  let b := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed ++ singles.getId
  let M ← Invoice.Fast.Draft.loadGrid a
  let F ← Invoice.Fast.Draft.loadGrid b
  let S := board M F q.getNat
  Pair54.Split.proofTable dst.getId (S.toList.map Array.toList)

theorem axes : Board.axis 16 false = 0 ∧ Board.axis 16 true = 1 ∧
    Board.axis 32 false = 2 ∧ Board.axis 64 true = 3 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
