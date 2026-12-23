-- 2026-12-18, Kasimir. Verify every input for the last-leaf branch.
-- Candidate numerals use Pair54.Split.proofTable from S54W.Project
-- (PiHiker from matejbester PR 974). All comparisons are kernel proofs.
import ShrincsGolfCandidate.Match.PairedRear
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check each group of eight guest values once.
-- Every label orientation and both powers use these same tables.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000

abbrev Guests := List (List (List ℕ))

def proposeGuests (l : ℕ) : Guests :=
  (pathWeights l).toList.map fun row => row.toList.map Array.toList

-- 2026-12-19, Kasimir. Split large proof numerals at 3840-bit intervals.
open Lean in
def guestNumeral (x : Nat) : Expr := Id.run do
  let width := 3840
  if x < 2^width then return mkRawNatLit x
  let mut acc : Option Expr := none
  for i in [:x.log2 / width + 1] do
    let y := (x >>> (width*i)) &&& (2^width-1)
    if y != 0 then
      let k := (y ^^^ (y-1)).log2
      let term := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit (y >>> k)) (mkRawNatLit (width*i+k))
      acc := some (match acc with
        | none => term
        | some z => mkApp2 (mkConst ``Nat.add) z term)
  return acc.getD (mkRawNatLit 0)

elab "lateGuests " name:ident d:num : command =>
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, guestNumeral⟩
  Split.proofTable name.getId (proposeGuests d.getNat)

elab "lateCols " name:ident e:num f:num d:num : command =>
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, guestNumeral⟩
  Split.proofTable name.getId (offerTable e.getNat f.getNat d.getNat)

def guest (A : Guests) (d s t : ℕ) : ℕ := (((A.getD s []).getD t []).getD d 0)

noncomputable def testGuests (A : Guests) (l d : ℕ) : Bool :=
  scan (edgeCount l) fun s => scan (edgeCount l) fun t =>
    Nat.beq (guest A d s t) (summary l d (depths s) (depths t))

def ExactGuests (A : Guests) (l : ℕ) :=
  ∀ d < 6, ∀ s < edgeCount l, ∀ t < edgeCount l,
    guest A d s t = summary l d (depths s) (depths t)

theorem exact_guests {A : Guests} {l : ℕ} (H : ∀ d < 6, testGuests A l d = true) :
    ExactGuests A l := by
  intro d hd s hs t ht
  have E := H d hd
  rw [testGuests] at E
  have F := scanned E hs
  have G := scanned F ht
  exact Nat.eq_of_beq_eq_true G

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Substitute the checked guest factors before
-- the alternating sum. Guest factors are shared by all table orientations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

abbrev Prepared := ℕ → Guests

def SubstGuests (J : Prepared) := ExactGuests (J 1) 1 ∧ ExactGuests (J 2) 2 ∧ ExactGuests (J 4) 4

def checkedTotal (A : Guests) (v : ReadBank) (h : Job) (l a b d : ℕ) :=
  let Z := if l = 1 then code else encoded
  Int.toNat (∑ s ∈ Z h.1, (-1:ℤ)^(depths s).card *
    ∑ t ∈ Z h.2, (-1:ℤ)^(depths t).card *
      ↑(inspectPower (item v s t) a b * guest A d s t))

theorem checkedTotal_eq {A : Guests} {l d : ℕ} (H : ExactGuests A l) (v : ReadBank)
    (h : Job) (a b : ℕ) (hd : d < 6) :
    checkedTotal A v h l a b d = recovered v h l a b d := by
  by_cases E : l = 1
  · subst l
    simp only [checkedTotal,recovered,if_true,stemMasks]
    apply congrArg Int.toNat
    refine sum_congr rfl fun s hs => ?_
    apply congrArg (_ * ·)
    refine sum_congr rfl fun t ht => ?_
    rw [H d hd s (reach_four hs) t (reach_four ht)]
  · simp only [checkedTotal,recovered,if_neg E,readMasks]
    apply congrArg Int.toNat
    refine sum_congr rfl fun s hs => ?_
    apply congrArg (_ * ·)
    refine sum_congr rfl fun t ht => ?_
    rw [H d hd s (by rw [edgeCount,if_neg E]; exact reach_eight hs)
      t (by rw [edgeCount,if_neg E]; exact reach_eight ht)]

def guestLevel (J : Prepared) (v : Batch) (k e f t l a b d : ℕ) :=
  if k = 1 then
    Flow.force (checkedTotal (J l) (v 0 e l) (0,e) l a b d) fun x =>
    Flow.force (checkedTotal (J l) (v e 0 l) (e,0) l a b d) fun y => massAt tagScore k t x y
  else Flow.force (checkedTotal (J l) (v e f l) (e,f) l a b d) fun x => massAt tagScore k t x x

theorem guestLevel_eq {J : Prepared} {l d : ℕ} (H : ExactGuests (J l) l)
    (v : Batch) (k e f t a b : ℕ) (hd : d < 6) :
    guestLevel J v k e f t l a b d = tier v k e f t l a b d := by
  simp only [guestLevel,tier,checkedTotal_eq H _ _ a b hd]

def settled (J : Prepared) (v : Batch) (k : ℕ) : Matrix := fun e f t a b d =>
  let w (l) := guestLevel J v k (opposite e) (opposite f) t l a b d
  if carries t then 2^190 * (w 1 + 2*w 2 + 4*w 4) / fullDen a b d else 0

theorem settled_eq {J : Prepared} {d : ℕ} (P : SubstGuests J)
    (v : Batch) (k e f t a b : ℕ) (hd : d < 6) :
    settled J v k e f t a b d = compiled v k e f t a b d := by
  simp only [settled,compiled,guestLevel_eq P.1 _ _ _ _ _ _ _ hd,
    guestLevel_eq P.2.1 _ _ _ _ _ _ _ hd,guestLevel_eq P.2.2 _ _ _ _ _ _ _ hd]

theorem settle_five {J : Prepared} {A : Fees} {v : Batch} {e f k a b d : ℕ}
    (P : SubstGuests J) (hd : d < 6)
    (h : sameFive A (settled J v k) e f a b d = true) :
    sameFive A (compiled v k) e f a b d = true := by
  simpa only [sameFive,settled_eq P _ _ _ _ _ _ _ hd] using h

theorem settle_grid {J : Prepared} {A : Fees} {v : Batch} {e f k : ℕ}
    (P : SubstGuests J)
    (H : ∀ a < 7, checkPiece A (settled J v k) e f a = true) :
    Agrees A (compiled v k) e f := by
  intro a b d ha hm t
  have E := H a (by omega)
  rw [checkPiece] at E
  have F := scanned E (show b < 7-a by omega)
  have G := scanned F (show d < 7-a-b by omega)
  rw [if_neg ha.ne'] at G
  exact on_five (settle_five P (by omega) G) t

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Move the six starting tables to their
-- ordinary arrangement by front order, retaining the pricing certificate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def keyed1 (x y : Fees) : Matrix := fun e _ => amountAt (if e=8 then x else y)

def keyed2 (a b c d : Fees) : Matrix :=
  fun e f => amountAt (if e=8 then (if f=8 then a else b) else (if f=8 then c else d))

theorem cert_one {M : Matrix} {x y : Fees} (C : Certified tagScore 1 M)
    (X : Agrees x M 8 0) (Y : Agrees y M 9 0) :
    Certified tagScore 1 (keyed1 x y) := by
  intro e f ho t ht a b d h hm
  have E := C e f ho t ht a b d h hm
  have F : f = 0 := ho.2
  subst f
  rcases ho.1 with rfl|rfl
  · rw [keyed1,if_pos rfl,X a b d h hm t]
    exact E
  · rw [keyed1,if_neg (by decide : (9:ℕ) ≠ 8),Y a b d h hm t]
    exact E

theorem cert_two {M : Matrix} {x y u v : Fees} (C : Certified tagScore 2 M)
    (X : Agrees x M 8 8) (Y : Agrees y M 8 9) (U : Agrees u M 9 8) (V : Agrees v M 9 9) :
    Certified tagScore 2 (keyed2 x y u v) := by
  intro e f ho t ht a b d h hm
  have E := C e f ho t ht a b d h hm
  have F : f = 8 ∨ f = 9 := ho.2
  rcases ho.1 with rfl|rfl <;> rcases F with rfl|rfl <;>
    simp only [keyed2,if_true,if_neg (by decide : (9:ℕ) ≠ 8),
      X a b d h hm t,Y a b d h hm t,U a b d h hm t,V a b d h hm t] <;> exact E

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Apply the same two-column inequality
-- directly to verified terminal matrices.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Radix Flow
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net units finalRule finalInvariant)
open Paired.Line.Late.Rear (tagScore Matrix Certified)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q n d k : ℕ} [NeZero U] {g : Laws}

def runMatrix (q k : ℕ) (g : Laws) (A : Matrix) :=
  advanceRows q k g (bank A)

theorem read_matrix {A : Matrix} (C : Certified tagScore k A) (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hk : k = 1 ∨ k = 2) (heads : Heads U k) (valid : Rules k g)
    {X : ℕ} (h : PairedRows.gather q U k (runMatrix q k g A 6) = X) :
    Replay.column U q k (runMatrix q k g A) = fun j => 64 * get X j.val := by
  have W := Replay.completed C (finish_grid hq (bank_good C) valid)
  have G : GridOk 79 (runMatrix q k g A 6) := by
    rw [runMatrix,show 6=4+2 by rfl,advanceRows]
    exact packed_ok _ _ _ _
  funext j
  rw [← h]
  exact congrArg (fun x => 64*x) (Replay.read_row (fun i => finalRule i tagScore)
    hu lq hq (finalInvariant q tagScore) hk heads W G j)

theorem matrix_slot {A B : Matrix} (ca : Certified tagScore 1 A) (cb : Certified tagScore 2 B)
    (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (one : Heads U 1) (two : Heads U 2) (valid : Rules 1 g ∧ Rules 2 g)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d)
    {X Y z : ℕ} (h : PairedRows.gather q U 1 (runMatrix q 1 g A 6) = X)
    (h' : PairedRows.gather q U 2 (runMatrix q 2 g B 6) = Y)
    (ok : z ≤ receipt n d X Y) :
    (z:ℚ)/2^196 ≤ PathClip.moment (scope U q false) prob (net t) := by
  refine Replay.final_bound hu lq hq one two ca cb
    (finish_grid hq (bank_good ca) valid.1)
    (finish_grid hq (bank_good cb) valid.2) ht hd hp ?_
  change z ≤ Replay.lateUnits U q n d (runMatrix q 1 g A) (runMatrix q 2 g B)
  rw [Replay.lateUnits,read_matrix ca hu lq hq (.inl rfl) one valid.1 h,
    read_matrix cb hu lq hq (.inr rfl) two valid.2 h']
  exact ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. Propose sweeps from the six verified endpoint
-- tables. These pure functions only construct numeral lists. Rows are
-- compared in the kernel with begin_row and advance_row before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def candidateCell (w : Fees) (x n d : ℕ) :=
  if x ≤ n ∧ 0 < n ∧ n+d ≤ 6 then
    let row := ((w.getD x []).getD (n-x) []).getD d []
    ((row.getD 0 0) <<< (384*3)) + ((row.getD 1 0) <<< (384*4)) +
    ((row.getD 2 0) <<< (384*6)) + ((row.getD 3 0) <<< (384*9)) +
    ((row.getD 4 0) <<< (384*22))
  else 0

-- 2026-12-22. Same values as `mixed`; `force` evaluates its body once
-- per smaller index in compiled code, so select both fields directly.
def mixedQ (m q h o : ℕ) (xs : List ℕ) (v : ℕ → Mat) :=
  down m (xs.foldr (fun x z => let i := x%16
    Nat.add (Nat.mul (x >>> 8) (((v i)[(q+1)*(i+(x >>> 4)%16)+h]!)[o]!)) z) 0) 176

def firstOrder (q : ℕ) (w : Fees) (front : Data) : Rows :=
  let next := (Array.range 8).map fun x =>
    swept q (Flow.cells q 7 fun n d _ => candidateCell w x n d)
  let m := mask 79
  Flow.cells q 7 fun a b h =>
    mixedQ m q h (q-a-b-h) (front[scoreSlot false a b a]!) fun i => next[i]!

def firstOffer (q k : ℕ) (books : Array (Data × Data)) (w : Array Fees) : Rows :=
  let orders := if k = 1 then #[0,1] else #[0,1,1,2]
  let rows := orders.mapIdx fun i j => firstOrder q w[i]! (books[j]!).1
  Flow.cells q 7 fun a b h =>
    let x := fun i : ℕ => atH rows[i]! a b h
    if k = 1 then down (mask 79) (x 0 + x 1) 1
    else down (mask 79) (x 0 + x 1 + x 2 + x 3) 2

open Lean in
def fromList {α : Type} (f : Expr → α) : Expr → List α
  | .app (.app _ e) t => f e :: fromList f t
  | _ => []

open Lean in
def loadNumbers (n : Name) : Elab.Command.CommandElabM Fees := do
  let .defnInfo c ← getConstInfo n | throwError "expected a constant endpoint table"
  let number := fun e => match e with
    | Expr.lit (.natVal x) => x
    | _ => 0
  return fromList (fromList (fromList (fromList number))) c.value

def lateRun (q k : ℕ) (w : Array Fees) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := firstOffer q k books w
  Split.proofTable `v1 v
  for d in [2:7] do
    v := advance q k books v
    Split.proofTable (Lean.Name.mkSimple s!"v{d}") v

elab "lateWaves " q:num k:num "[" names:ident,* "]" : command => do
  let nums ← names.getElems.mapM fun i => loadNumbers i.getId
  lateRun q.getNat k.getNat nums

theorem ignored (w : Fees) (x n d : ℕ) (h : 6 < n+d) : candidateCell w x n d = 0 := by
  rw [candidateCell,if_neg (fun r => h.not_ge r.2.2)]

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. Guest rows for all three separations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

lateGuests g1 1
theorem gg10 : testGuests g1 1 0 = true := by decide +kernel
theorem gg11 : testGuests g1 1 1 = true := by decide +kernel
theorem gg12 : testGuests g1 1 2 = true := by decide +kernel
theorem gg13 : testGuests g1 1 3 = true := by decide +kernel
theorem gg14 : testGuests g1 1 4 = true := by decide +kernel
theorem gg15 : testGuests g1 1 5 = true := by decide +kernel
theorem gg1 : ExactGuests g1 1 := by
  apply exact_guests
  intro d hd
  interval_cases d
  · exact gg10
  · exact gg11
  · exact gg12
  · exact gg13
  · exact gg14
  · exact gg15
lateGuests g2 2
theorem gg20 : testGuests g2 2 0 = true := by decide +kernel
theorem gg21 : testGuests g2 2 1 = true := by decide +kernel
theorem gg22 : testGuests g2 2 2 = true := by decide +kernel
theorem gg23 : testGuests g2 2 3 = true := by decide +kernel
theorem gg24 : testGuests g2 2 4 = true := by decide +kernel
theorem gg25 : testGuests g2 2 5 = true := by decide +kernel
theorem gg2 : ExactGuests g2 2 := by
  apply exact_guests
  intro d hd
  interval_cases d
  · exact gg20
  · exact gg21
  · exact gg22
  · exact gg23
  · exact gg24
  · exact gg25
lateGuests g4 4
theorem gg40 : testGuests g4 4 0 = true := by decide +kernel
theorem gg41 : testGuests g4 4 1 = true := by decide +kernel
theorem gg42 : testGuests g4 4 2 = true := by decide +kernel
theorem gg43 : testGuests g4 4 3 = true := by decide +kernel
theorem gg44 : testGuests g4 4 4 = true := by decide +kernel
theorem gg45 : testGuests g4 4 5 = true := by decide +kernel
theorem gg4 : ExactGuests g4 4 := by
  apply exact_guests
  intro d hd
  interval_cases d
  · exact gg40
  · exact gg41
  · exact gg42
  · exact gg43
  · exact gg44
  · exact gg45

noncomputable def prepaidTable : Prepared := fun l =>
  if l = 1 then g1 else if l=2 then g2 else g4

theorem prepaid_ok : SubstGuests prepaidTable := ⟨gg1,gg2,gg4⟩
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. All masked moments for one power.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace N08D1
lateCols table 0 8 1
theorem c0 : testLine table 0 8 1 0 = true := by decide +kernel
theorem c1 : testLine table 0 8 1 1 = true := by decide +kernel
theorem c2 : testLine table 0 8 1 2 = true := by decide +kernel
theorem c3 : testLine table 0 8 1 3 = true := by decide +kernel
theorem ok : Lines 0 8 1 table := lines4 c0 c1 c2 c3
end N08D1
namespace N08D2
lateCols table 0 8 2
theorem c0 : testLine table 0 8 2 0 = true := by decide +kernel
theorem c1 : testLine table 0 8 2 1 = true := by decide +kernel
theorem c2 : testLine table 0 8 2 2 = true := by decide +kernel
theorem c3 : testLine table 0 8 2 3 = true := by decide +kernel
theorem c4 : testLine table 0 8 2 4 = true := by decide +kernel
theorem c5 : testLine table 0 8 2 5 = true := by decide +kernel
theorem c6 : testLine table 0 8 2 6 = true := by decide +kernel
theorem c7 : testLine table 0 8 2 7 = true := by decide +kernel
theorem ok : Lines 0 8 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N08D2
namespace N08D4
lateCols table 0 8 4
theorem c0 : testLine table 0 8 4 0 = true := by decide +kernel
theorem c1 : testLine table 0 8 4 1 = true := by decide +kernel
theorem c2 : testLine table 0 8 4 2 = true := by decide +kernel
theorem c3 : testLine table 0 8 4 3 = true := by decide +kernel
theorem c4 : testLine table 0 8 4 4 = true := by decide +kernel
theorem c5 : testLine table 0 8 4 5 = true := by decide +kernel
theorem c6 : testLine table 0 8 4 6 = true := by decide +kernel
theorem c7 : testLine table 0 8 4 7 = true := by decide +kernel
theorem ok : Lines 0 8 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N08D4
namespace N80D1
lateCols table 8 0 1
theorem c0 : testLine table 8 0 1 0 = true := by decide +kernel
theorem c1 : testLine table 8 0 1 1 = true := by decide +kernel
theorem c2 : testLine table 8 0 1 2 = true := by decide +kernel
theorem c3 : testLine table 8 0 1 3 = true := by decide +kernel
theorem ok : Lines 8 0 1 table := lines4 c0 c1 c2 c3
end N80D1
namespace N80D2
lateCols table 8 0 2
theorem c0 : testLine table 8 0 2 0 = true := by decide +kernel
theorem c1 : testLine table 8 0 2 1 = true := by decide +kernel
theorem c2 : testLine table 8 0 2 2 = true := by decide +kernel
theorem c3 : testLine table 8 0 2 3 = true := by decide +kernel
theorem c4 : testLine table 8 0 2 4 = true := by decide +kernel
theorem c5 : testLine table 8 0 2 5 = true := by decide +kernel
theorem c6 : testLine table 8 0 2 6 = true := by decide +kernel
theorem c7 : testLine table 8 0 2 7 = true := by decide +kernel
theorem ok : Lines 8 0 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N80D2
namespace N80D4
lateCols table 8 0 4
theorem c0 : testLine table 8 0 4 0 = true := by decide +kernel
theorem c1 : testLine table 8 0 4 1 = true := by decide +kernel
theorem c2 : testLine table 8 0 4 2 = true := by decide +kernel
theorem c3 : testLine table 8 0 4 3 = true := by decide +kernel
theorem c4 : testLine table 8 0 4 4 = true := by decide +kernel
theorem c5 : testLine table 8 0 4 5 = true := by decide +kernel
theorem c6 : testLine table 8 0 4 6 = true := by decide +kernel
theorem c7 : testLine table 8 0 4 7 = true := by decide +kernel
theorem ok : Lines 8 0 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N80D4
namespace N09D1
lateCols table 0 9 1
theorem c0 : testLine table 0 9 1 0 = true := by decide +kernel
theorem c1 : testLine table 0 9 1 1 = true := by decide +kernel
theorem c2 : testLine table 0 9 1 2 = true := by decide +kernel
theorem c3 : testLine table 0 9 1 3 = true := by decide +kernel
theorem ok : Lines 0 9 1 table := lines4 c0 c1 c2 c3
end N09D1
namespace N09D2
lateCols table 0 9 2
theorem c0 : testLine table 0 9 2 0 = true := by decide +kernel
theorem c1 : testLine table 0 9 2 1 = true := by decide +kernel
theorem c2 : testLine table 0 9 2 2 = true := by decide +kernel
theorem c3 : testLine table 0 9 2 3 = true := by decide +kernel
theorem c4 : testLine table 0 9 2 4 = true := by decide +kernel
theorem c5 : testLine table 0 9 2 5 = true := by decide +kernel
theorem c6 : testLine table 0 9 2 6 = true := by decide +kernel
theorem c7 : testLine table 0 9 2 7 = true := by decide +kernel
theorem ok : Lines 0 9 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N09D2
namespace N09D4
lateCols table 0 9 4
theorem c0 : testLine table 0 9 4 0 = true := by decide +kernel
theorem c1 : testLine table 0 9 4 1 = true := by decide +kernel
theorem c2 : testLine table 0 9 4 2 = true := by decide +kernel
theorem c3 : testLine table 0 9 4 3 = true := by decide +kernel
theorem c4 : testLine table 0 9 4 4 = true := by decide +kernel
theorem c5 : testLine table 0 9 4 5 = true := by decide +kernel
theorem c6 : testLine table 0 9 4 6 = true := by decide +kernel
theorem c7 : testLine table 0 9 4 7 = true := by decide +kernel
theorem ok : Lines 0 9 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N09D4
namespace N90D1
lateCols table 9 0 1
theorem c0 : testLine table 9 0 1 0 = true := by decide +kernel
theorem c1 : testLine table 9 0 1 1 = true := by decide +kernel
theorem c2 : testLine table 9 0 1 2 = true := by decide +kernel
theorem c3 : testLine table 9 0 1 3 = true := by decide +kernel
theorem ok : Lines 9 0 1 table := lines4 c0 c1 c2 c3
end N90D1
namespace N90D2
lateCols table 9 0 2
theorem c0 : testLine table 9 0 2 0 = true := by decide +kernel
theorem c1 : testLine table 9 0 2 1 = true := by decide +kernel
theorem c2 : testLine table 9 0 2 2 = true := by decide +kernel
theorem c3 : testLine table 9 0 2 3 = true := by decide +kernel
theorem c4 : testLine table 9 0 2 4 = true := by decide +kernel
theorem c5 : testLine table 9 0 2 5 = true := by decide +kernel
theorem c6 : testLine table 9 0 2 6 = true := by decide +kernel
theorem c7 : testLine table 9 0 2 7 = true := by decide +kernel
theorem ok : Lines 9 0 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N90D2
namespace N90D4
lateCols table 9 0 4
theorem c0 : testLine table 9 0 4 0 = true := by decide +kernel
theorem c1 : testLine table 9 0 4 1 = true := by decide +kernel
theorem c2 : testLine table 9 0 4 2 = true := by decide +kernel
theorem c3 : testLine table 9 0 4 3 = true := by decide +kernel
theorem c4 : testLine table 9 0 4 4 = true := by decide +kernel
theorem c5 : testLine table 9 0 4 5 = true := by decide +kernel
theorem c6 : testLine table 9 0 4 6 = true := by decide +kernel
theorem c7 : testLine table 9 0 4 7 = true := by decide +kernel
theorem ok : Lines 9 0 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N90D4
noncomputable def tables1 : Batch := collectSolo
  (links N08D1.table N08D2.table N08D4.table)
  (links N80D1.table N80D2.table N80D4.table)
  (links N09D1.table N09D2.table N09D4.table)
  (links N90D1.table N90D2.table N90D4.table)
theorem ready1 : Authorize 1 tables1 := ready_one
  ⟨N08D1.ok,N08D2.ok,N08D4.ok⟩
  ⟨N80D1.ok,N80D2.ok,N80D4.ok⟩
  ⟨N09D1.ok,N09D2.ok,N09D4.ok⟩
  ⟨N90D1.ok,N90D2.ok,N90D4.ok⟩
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. All masked moments for one power.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace N88D1
lateCols table 8 8 1
theorem c0 : testLine table 8 8 1 0 = true := by decide +kernel
theorem c1 : testLine table 8 8 1 1 = true := by decide +kernel
theorem c2 : testLine table 8 8 1 2 = true := by decide +kernel
theorem c3 : testLine table 8 8 1 3 = true := by decide +kernel
theorem ok : Lines 8 8 1 table := lines4 c0 c1 c2 c3
end N88D1
namespace N88D2
lateCols table 8 8 2
theorem c0 : testLine table 8 8 2 0 = true := by decide +kernel
theorem c1 : testLine table 8 8 2 1 = true := by decide +kernel
theorem c2 : testLine table 8 8 2 2 = true := by decide +kernel
theorem c3 : testLine table 8 8 2 3 = true := by decide +kernel
theorem c4 : testLine table 8 8 2 4 = true := by decide +kernel
theorem c5 : testLine table 8 8 2 5 = true := by decide +kernel
theorem c6 : testLine table 8 8 2 6 = true := by decide +kernel
theorem c7 : testLine table 8 8 2 7 = true := by decide +kernel
theorem ok : Lines 8 8 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N88D2
namespace N88D4
lateCols table 8 8 4
theorem c0 : testLine table 8 8 4 0 = true := by decide +kernel
theorem c1 : testLine table 8 8 4 1 = true := by decide +kernel
theorem c2 : testLine table 8 8 4 2 = true := by decide +kernel
theorem c3 : testLine table 8 8 4 3 = true := by decide +kernel
theorem c4 : testLine table 8 8 4 4 = true := by decide +kernel
theorem c5 : testLine table 8 8 4 5 = true := by decide +kernel
theorem c6 : testLine table 8 8 4 6 = true := by decide +kernel
theorem c7 : testLine table 8 8 4 7 = true := by decide +kernel
theorem ok : Lines 8 8 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N88D4
namespace N89D1
lateCols table 8 9 1
theorem c0 : testLine table 8 9 1 0 = true := by decide +kernel
theorem c1 : testLine table 8 9 1 1 = true := by decide +kernel
theorem c2 : testLine table 8 9 1 2 = true := by decide +kernel
theorem c3 : testLine table 8 9 1 3 = true := by decide +kernel
theorem ok : Lines 8 9 1 table := lines4 c0 c1 c2 c3
end N89D1
namespace N89D2
lateCols table 8 9 2
theorem c0 : testLine table 8 9 2 0 = true := by decide +kernel
theorem c1 : testLine table 8 9 2 1 = true := by decide +kernel
theorem c2 : testLine table 8 9 2 2 = true := by decide +kernel
theorem c3 : testLine table 8 9 2 3 = true := by decide +kernel
theorem c4 : testLine table 8 9 2 4 = true := by decide +kernel
theorem c5 : testLine table 8 9 2 5 = true := by decide +kernel
theorem c6 : testLine table 8 9 2 6 = true := by decide +kernel
theorem c7 : testLine table 8 9 2 7 = true := by decide +kernel
theorem ok : Lines 8 9 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N89D2
namespace N89D4
lateCols table 8 9 4
theorem c0 : testLine table 8 9 4 0 = true := by decide +kernel
theorem c1 : testLine table 8 9 4 1 = true := by decide +kernel
theorem c2 : testLine table 8 9 4 2 = true := by decide +kernel
theorem c3 : testLine table 8 9 4 3 = true := by decide +kernel
theorem c4 : testLine table 8 9 4 4 = true := by decide +kernel
theorem c5 : testLine table 8 9 4 5 = true := by decide +kernel
theorem c6 : testLine table 8 9 4 6 = true := by decide +kernel
theorem c7 : testLine table 8 9 4 7 = true := by decide +kernel
theorem ok : Lines 8 9 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N89D4
namespace N98D1
lateCols table 9 8 1
theorem c0 : testLine table 9 8 1 0 = true := by decide +kernel
theorem c1 : testLine table 9 8 1 1 = true := by decide +kernel
theorem c2 : testLine table 9 8 1 2 = true := by decide +kernel
theorem c3 : testLine table 9 8 1 3 = true := by decide +kernel
theorem ok : Lines 9 8 1 table := lines4 c0 c1 c2 c3
end N98D1
namespace N98D2
lateCols table 9 8 2
theorem c0 : testLine table 9 8 2 0 = true := by decide +kernel
theorem c1 : testLine table 9 8 2 1 = true := by decide +kernel
theorem c2 : testLine table 9 8 2 2 = true := by decide +kernel
theorem c3 : testLine table 9 8 2 3 = true := by decide +kernel
theorem c4 : testLine table 9 8 2 4 = true := by decide +kernel
theorem c5 : testLine table 9 8 2 5 = true := by decide +kernel
theorem c6 : testLine table 9 8 2 6 = true := by decide +kernel
theorem c7 : testLine table 9 8 2 7 = true := by decide +kernel
theorem ok : Lines 9 8 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N98D2
namespace N98D4
lateCols table 9 8 4
theorem c0 : testLine table 9 8 4 0 = true := by decide +kernel
theorem c1 : testLine table 9 8 4 1 = true := by decide +kernel
theorem c2 : testLine table 9 8 4 2 = true := by decide +kernel
theorem c3 : testLine table 9 8 4 3 = true := by decide +kernel
theorem c4 : testLine table 9 8 4 4 = true := by decide +kernel
theorem c5 : testLine table 9 8 4 5 = true := by decide +kernel
theorem c6 : testLine table 9 8 4 6 = true := by decide +kernel
theorem c7 : testLine table 9 8 4 7 = true := by decide +kernel
theorem ok : Lines 9 8 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N98D4
namespace N99D1
lateCols table 9 9 1
theorem c0 : testLine table 9 9 1 0 = true := by decide +kernel
theorem c1 : testLine table 9 9 1 1 = true := by decide +kernel
theorem c2 : testLine table 9 9 1 2 = true := by decide +kernel
theorem c3 : testLine table 9 9 1 3 = true := by decide +kernel
theorem ok : Lines 9 9 1 table := lines4 c0 c1 c2 c3
end N99D1
namespace N99D2
lateCols table 9 9 2
theorem c0 : testLine table 9 9 2 0 = true := by decide +kernel
theorem c1 : testLine table 9 9 2 1 = true := by decide +kernel
theorem c2 : testLine table 9 9 2 2 = true := by decide +kernel
theorem c3 : testLine table 9 9 2 3 = true := by decide +kernel
theorem c4 : testLine table 9 9 2 4 = true := by decide +kernel
theorem c5 : testLine table 9 9 2 5 = true := by decide +kernel
theorem c6 : testLine table 9 9 2 6 = true := by decide +kernel
theorem c7 : testLine table 9 9 2 7 = true := by decide +kernel
theorem ok : Lines 9 9 2 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N99D2
namespace N99D4
lateCols table 9 9 4
theorem c0 : testLine table 9 9 4 0 = true := by decide +kernel
theorem c1 : testLine table 9 9 4 1 = true := by decide +kernel
theorem c2 : testLine table 9 9 4 2 = true := by decide +kernel
theorem c3 : testLine table 9 9 4 3 = true := by decide +kernel
theorem c4 : testLine table 9 9 4 4 = true := by decide +kernel
theorem c5 : testLine table 9 9 4 5 = true := by decide +kernel
theorem c6 : testLine table 9 9 4 6 = true := by decide +kernel
theorem c7 : testLine table 9 9 4 7 = true := by decide +kernel
theorem ok : Lines 9 9 4 table := lines8 c0 c1 c2 c3 c4 c5 c6 c7
end N99D4
noncomputable def tables2 : Batch := collectJobs
  (links N88D1.table N88D2.table N88D4.table)
  (links N89D1.table N89D2.table N89D4.table)
  (links N98D1.table N98D2.table N98D4.table)
  (links N99D1.table N99D2.table N99D4.table)
theorem ready2 : Authorize 2 tables2 := ready_two
  ⟨N88D1.ok,N88D2.ok,N88D4.ok⟩
  ⟨N89D1.ok,N89D2.ok,N89D4.ok⟩
  ⟨N98D1.ok,N98D2.ok,N98D4.ok⟩
  ⟨N99D1.ok,N99D2.ok,N99D4.ok⟩
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
