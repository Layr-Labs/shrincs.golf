import ShrincsGolfCandidate.Match.PairedCandidates
-- 2026-12-18, Kasimir. Replay the paired last-leaf prices before use.
import ShrincsGolfCandidate.Match.PairedLastCommon
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def classOf (i : ℕ) := if i < 2 then i else if i < 4 then 2 else 3

def subtotal (r : ℕ) (xs : List ℕ) (v : ℕ → ℕ → ℕ) :=
  xs.foldr (fun x z => force (x%16) fun i =>
    if classOf i = r then force ((x >>> 4)%16) fun j =>
      Nat.add (Nat.mul (x >>> 8) (v i j)) z
    else z) 0

def whole (xs : List ℕ) (v : ℕ → ℕ → ℕ) :=
  xs.foldr (fun x z => force (x%16) fun i => force ((x >>> 4)%16) fun j =>
    Nat.add (Nat.mul (x >>> 8) (v i j)) z) 0

theorem subtotal_eq (xs : List ℕ) (v : ℕ → ℕ → ℕ) :
    subtotal 0 xs v + subtotal 1 xs v + subtotal 2 xs v + subtotal 3 xs v = whole xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subtotal,whole,List.foldr_cons,force_eq] at ih ⊢
    have H (i : ℕ) : classOf i = 0 ∨ classOf i = 1 ∨ classOf i = 2 ∨ classOf i = 3 := by
      unfold classOf
      split_ifs <;> omega
    rcases H (x%16) with h|h|h|h <;> norm_num [h] at ih ⊢ <;> omega

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
def chunk (q : ℕ) (g : Laws) (s : ℕ → Rows) (e f r : ℕ) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
    subtotal r (g false e f a b a) fun x t =>
      force (x+t) fun p => Stripe.sweep 79 7 (s x) i o p

def recombine (q : ℕ) (r s t u : Rows) :=
  Flow.cells q 7 fun a b h =>
    down (mask 79) (atH r a b h + atH s a b h + atH t a b h + atH u a b h) 176

def column (q : ℕ) (g : Laws) (s : ℕ → Rows) (e f : ℕ) :=
  Flow.cells q 7 fun a b h => force h fun i => force (q-a-b-i) fun o =>
    mixBin (g false e f a b a) i o s

theorem collect (q e f : ℕ) (g : Laws) (s : ℕ → Rows) :
    recombine q (chunk q g s e f 0) (chunk q g s e f 1)
      (chunk q g s e f 2) (chunk q g s e f 3) = column q g s e f := by
  unfold recombine column
  apply agree
  intro a b i hb h
  simp only [chunk,at_cells _ _ _ _ _ _ hb,if_pos h,force_eq]
  rw [subtotal_eq]
  simp only [whole,mixBin,Stripe.dotFast,force_eq]
end

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section

variable {q k n e f : ℕ} {u : Store} {s : ℕ → Rows} {v x y z w : Rows} {g : Laws}

theorem checked_column {r p t a : Rows}
    (h0 : Flow.same (chunk q g s e f 0) r = true)
    (h1 : Flow.same (chunk q g s e f 1) p = true)
    (h2 : Flow.same (chunk q g s e f 2) t = true)
    (h3 : Flow.same (chunk q g s e f 3) a = true)
    (hc : Flow.same (recombine q r p t a) w = true) :
    Flow.same (column q g s e f) w = true := by
  rw [← collect, show chunk q g s e f 0 = r from beq_iff_eq.mp h0,
    show chunk q g s e f 1 = p from beq_iff_eq.mp h1,
    show chunk q g s e f 2 = t from beq_iff_eq.mp h2,
    show chunk q g s e f 3 = a from beq_iff_eq.mp h3]
  exact hc

def join4 (q : ℕ) (x y z v : Rows) :=
  Flow.cells q 7 fun a b h =>
    mean4 (atH x a b h) (atH y a b h) (atH z a b h) (atH v a b h)

theorem begin1 (hx : Flow.same (column q g (startAt q u 8 0) 8 0) x = true)
    (hy : Flow.same (column q g (startAt q u 9 0) 9 0) y = true)
    (hu : Flow.same (join1 q x y) w = true) :
    advanceRows q 1 g u 1 = w := by
  apply begin_row
  suffices waveF q 1 g (startAt q u) = join1 q x y by rwa [this]
  rw [← show column q g (startAt q u 8 0) 8 0 = x from beq_iff_eq.mp hx,
      ← show column q g (startAt q u 9 0) 9 0 = y from beq_iff_eq.mp hy]
  unfold waveF join1
  apply agree
  intro a b i hb h
  simp only [column,at_cells _ _ _ _ _ _ hb,if_pos h,force_eq,if_true]
theorem begin2 (hx : Flow.same (column q g (startAt q u 8 8) 8 8) x = true)
    (hy : Flow.same (column q g (startAt q u 8 9) 8 9) y = true)
    (hz : Flow.same (column q g (startAt q u 9 8) 9 8) z = true)
    (hv : Flow.same (column q g (startAt q u 9 9) 9 9) v = true)
    (hu : Flow.same (join4 q x y z v) w = true) :
    advanceRows q 2 g u 1 = w := by
  apply begin_row
  suffices waveF q 2 g (startAt q u) = join4 q x y z v by rwa [this]
  rw [← show column q g (startAt q u 8 8) 8 8 = x from beq_iff_eq.mp hx,
      ← show column q g (startAt q u 8 9) 8 9 = y from beq_iff_eq.mp hy,
      ← show column q g (startAt q u 9 8) 9 8 = z from beq_iff_eq.mp hz,
      ← show column q g (startAt q u 9 9) 9 9 = v from beq_iff_eq.mp hv]
  unfold waveF join4
  apply agree
  intro a b i hb h
  simp only [column,at_cells _ _ _ _ _ _ hb,if_pos h,force_eq,show (2:ℕ) ≠ 1 by decide,if_false]
end

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def offerParts (q : ℕ) (front : Data) (next : Array Mat) (d t : ℕ)
    : Lean.Elab.Command.CommandElabM Rows := do
  for r in [:4] do
    let row := Flow.cells q 7 fun a b h =>
      subtotal r (front[scoreSlot false a b a]!) fun i j =>
        ((next[i]!)[(q+1)*(i+j)+h]!)[q-a-b-h]!
    CandidateRows.propose (Lean.Name.mkSimple s!"s{d}_{t}_{r}") row
  let row := Flow.cells q 7 fun a b h =>
    mixed q h (q-a-b-h) (front[scoreSlot false a b a]!) fun i => next[i]!
  CandidateRows.propose (Lean.Name.mkSimple s!"p{d}_{t}") row
  return row

def chunkRun (q k n : ℕ) (w : Array Fees) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let orders := if k = 1 then #[0,1] else #[0,1,1,2]
  let mut start : Array Rows := #[]
  for t in [:orders.size] do
    let next := (Array.range 8).map fun x =>
      swept q (Flow.cells q 7 fun a b _ => candidateCell w[t]! x a b)
    start := start.push (← offerParts q (books[orders[t]!]!).1 next 1 t)
  let mut v := Flow.cells q 7 fun a b h =>
    let x := fun i : ℕ => atH start[i]! a b h
    if k = 1 then down (mask 79) (x 0 + x 1) 1
    else down (mask 79) (x 0 + x 1 + x 2 + x 3) 2
  CandidateRows.propose `v1 v
  for d in [2:n+1] do
    let bg := swept q v
    let mut rows : Array Rows := #[]
    for t in [:books.size] do
      let (front,rear) := books[t]!
      let next := (Array.range 8).map fun x =>
        let odd := Flow.cells q 7 fun a b h =>
          if x ≤ a then
            mixed q h (q-a-b-h) (rear[scoreSlot true a b x]!) (fun _ => bg)
          else 0
        swept q odd
      rows := rows.push (← offerParts q front next d t)
    v := Flow.cells q 7 fun a b h =>
      let x := fun i : ℕ => atH rows[i]! a b h
      if k = 1 then down (mask 79) (x 0 + x 1) 1
      else down (mask 79) (x 0 + 2*x 1 + x 2) 2
    CandidateRows.propose (Lean.Name.mkSimple s!"v{d}") v

elab "lateChunks " q:num k:num n:num "[" names:ident,* "]" : command => do
  let nums ← names.getElems.mapM fun i => loadNumbers i.getId
  chunkRun q.getNat k.getNat n.getNat nums

theorem column_part (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) :
    column q g (waveR q g v e f) e f = part q g v e f := rfl

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Accumulate disjoint index groups before the
-- original rounding. The dot product is adapted from S54W.Decoded7.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow Radix
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000


open Lean in
def firstRows (n : Name) : Elab.Command.CommandElabM Rows := do
  let .defnInfo c ← getConstInfo n | throwError "expected the certified reference rows"
  let number := fun e => match e with
    | Expr.lit (.natVal x) => x
    | _ => 0
  return fromList (fromList number) c.value

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-19, Kasimir. Restrict proposed passive draws to reachable
-- populations. Store the number of trailing zero fields separately.
-- The original kernel comparisons against every full row are unchanged.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace FastProposal

def restore (n r : ℕ) := Nat.shiftLeft (CandidateRows.read n) (384*r)

-- 2026-12-20, Kasimir. Use the smallest sufficient field width from a
-- short list. Join three pieces before restoring the 384-bit spacing.
def lower (w k : Nat) :=
  (2^(384*128)-1) / (2^(768*k)-1) * (2^(w*k)-1)

def place (w k n : Nat) :=
  let lo := Nat.land n (lower w k)
  Nat.add lo (Nat.shiftLeft (Nat.sub n lo) ((384-w)*k))

def readFields (w x : Nat) :=
  place w 1 (place w 2 (place w 4 (place w 8 (place w 16 (place w 32 (place w 64 x))))))

def joinFields (w a b c : Nat) :=
  Nat.add a (Nat.shiftLeft (Nat.add b (Nat.shiftLeft c (27*w))) (27*w))

def readThree (w r a b c : Nat) :=
  Nat.shiftLeft (readFields w (joinFields w a b c)) (384*r)

def bands := #[80,96,112,128,144,160,176,184,197].map fun w =>
  let bits := ((2^(384*79)-1) / (2^384-1)) * (2^w-1)
  let positions := #[1,2,4,8,16,32,64].map fun k => (lower w k,(384-w)*k)
  (w, bits, positions, 2^(27*w)-1)

open Lean in
def numeral (x : Nat) : Expr := Id.run do
  if x < 2^384 then return mkRawNatLit x
  let r := (x ^^^ (x-1)).log2 / 384
  let raw := x >>> (384*r)
  for (w, bits, positions, cut) in bands do
    if (raw &&& bits) != raw then continue
    let y := positions.foldl (fun x p =>
      let lo := x &&& p.1
      lo + ((x-lo) >>> p.2)) raw
    let a := y &&& cut
    let b := (y >>> (27*w)) &&& cut
    let c := y >>> (54*w)
    let z := positions.foldr (fun p y =>
      let lo := y &&& p.1
      lo + ((y-lo) <<< p.2)) (joinFields w a b c)
    if (z <<< (384*r)) == x then
      return mkApp5 (mkConst ``readThree) (mkRawNatLit w) (mkRawNatLit r)
        (mkRawNatLit a) (mkRawNatLit b) (mkRawNatLit c)
  return mkRawNatLit x

theorem boundaries : readThree 128 1 7 11 15 =
    7 * 2^384 + 11 * 2^(384*28) + 15 * 2^(384*55) := by decide +kernel

open Lean in
def propose (key : Name) (grid : Rows) : Elab.Command.CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ key
  let word := mkConst ``Nat
  let list := fun t => mkApp (mkConst ``List [.zero]) t
  let row := fun (xs : List Nat) => Flow.mkListLit word (xs.map numeral)
  let value := Flow.mkListLit (list word) (grid.map row)
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := list (list word),
      value := ShareCommon.shareCommon' value, hints := .regular 1, safety := .safe })

open Lean in
def tables (k : ℕ) : Elab.Command.CommandElabM (Array (Data × Data)) := do
  let names := if k = 1 then #[`Book80,`Book90] else #[`Book88,`Book89,`Book99]
  let get := fun n => do
    let name := `Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan ++ n
    return (← Last.firstRows name).toArray
  names.mapM fun n => do
    return (← get (n ++ `fore), ← get (n ++ `aft))

def passive (q x : ℕ) (v : Rows) : Mat := Id.run do
  let mut out : Mat := #[]
  let m := mask 79
  let amounts := (Array.range (q+1)).map fun o => (outs o).toArray
  for i in [:8] do
    if i == 0 || i < x then
      for _ in [:q+1] do out := out.push (Array.replicate (q+1) 0)
      continue
    let big := mask (79*(8-i))
    let mut col := (Array.range (q+1-i)).map (Stripe.column 79 7 v i)
    for h in [:q+1] do
      let mut line := Array.replicate (q+1) 0
      let mut low : Array ℕ := #[]
      let top := q+1-i-h
      for e in [:top] do
        let z := col[e]!
        low := low.push (z &&& m)
        col := col.set! e (down big (7*z + (z >>> (384*79))) 3)
      for o in [q-h-7:top] do
        let w := amounts[o]!
        let mut acc := 0
        for e in [:o+1] do acc := acc + w[e]! * low[e]!
        line := line.set! o (down m acc (3*o))
      out := out.push line
  return out

-- Direct field selection, see Last.mixedQ (same values).
def one (q : ℕ) (front rear : Data) (bg : Mat) : Rows :=
  let m := mask 79
  let next := (Array.range 8).map fun x =>
    let odd := Flow.cells q 7 fun a b h =>
      if x ≤ a then
        Last.mixedQ m q h (q-a-b-h) (rear[scoreSlot true a b x]!) (fun _ => bg)
      else 0
    passive q x odd
  Flow.cells q 7 fun a b h =>
    Last.mixedQ m q h (q-a-b-h) (front[scoreSlot false a b a]!) fun i => next[i]!

def rounds (q k d₀ n : ℕ) (v₀ : Rows) (parts : Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let books ← tables k
  let mut v := v₀
  propose (Lean.Name.mkSimple s!"v{d₀}") v
  for d in [d₀+1:n+1] do
    let bg := passive q 0 v
    let grid := books.map fun p => one q p.1 p.2 bg
    if parts then
      for i in [:grid.size-1] do
        propose (Lean.Name.mkSimple s!"p{d}_{i}") grid[i]!
    v := Flow.cells q 7 fun a b h =>
      let x := fun i : ℕ => atH grid[i]! a b h
      if k = 1 then down (mask 79) (x 0 + x 1) 1
      else down (mask 79) (x 0 + 2*x 1 + x 2) 2
    propose (Lean.Name.mkSimple s!"v{d}") v

elab "lastStrip " q:num k:num b:num table:ident : command => do
  if b.getNat > 1 then throwError "expected a full or per-order check"
  let u ← Last.firstRows table.getId
  rounds q.getNat k.getNat 1 6 (Flow.cells q.getNat 7 (atH u)) (b.getNat != 0)

theorem first_two : restore (1 + 2^197) 1 = 2^384 + 2^768 := by decide +kernel

end FastProposal
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-20, Kasimir. Use the indexed sweep for one order at a time.
-- The target remains the original part, including both floors.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

-- 2026-12-20, Kasimir. Reduce each coefficient with a single List.rec,
-- forcing only the row index and the combined column index.
namespace Direct
def dot (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :=
  down (mask 79) (List.rec (motive := fun _ => ℕ) 0 (fun x _ rest =>
    force (Nat.mod x 16) fun i =>
    force (Nat.add i (Nat.mod (Nat.shiftRight x 4) 16)) fun a =>
      Nat.add (Nat.mul (Nat.shiftRight x 8) (Quick.sweep (v i) h o a)) rest) xs) 176

theorem dot_eq : mixBin = dot := by
  rw [Quick.dot_eq]
  funext xs h o v
  unfold Quick.dot Stripe.dotFast dot
  apply congrArg (fun z => down (mask 79) z 176)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    simp only [Radix.force_eq]
    rfl

def rear (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :=
  Flow.cells q 7 fun a b h =>
    if x ≤ a then
      force h fun i => force (q-a-b-i) fun o =>
        dot (g true e f a b x) i o (fun _ => v)
    else 0
def front (q k : ℕ) (g : Laws) (s : Halves) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => dot (g false e f a b a) i o (s e f)
      if k = 1 then mean2 (val 8 0) (val 9 0) else
        mean4 (val 8 8) (val 8 9) (val 9 8) (val 9 9)

open Radix.PairedRows in
theorem go {q k n : ℕ} {u v : Rows} {g : Laws}
    (h : grids q k g n = v)
    (hu : Flow.same (front q k g (rear q g v)) u = true) :
    grids q k g (n+1) = u := by
  have E : waveR q g v = rear q g v := by
    funext e f x
    simp only [waveR,rear,dot_eq]
  have F : waveF q k g = front q k g := by
    funext s
    simp only [waveF,front,dot_eq]
  apply shared h
  rw [E,F]
  exact hu
end Direct

def indexedPart (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      Direct.dot (g false e f a b a) i o (Direct.rear q g v e f)

theorem indexed_rear (q : ℕ) (g : Laws) (v : Rows) : waveR q g v = Direct.rear q g v := by
  funext a b x
  simp only [waveR, Direct.rear, Direct.dot_eq]

theorem part_indexed (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) :
    part q g v e f = indexedPart q g v e f := by
  unfold part indexedPart
  apply congrArg (Flow.cells q 7)
  funext a b h
  simp only [point, indexed_rear, Direct.dot_eq]

theorem checkPart {q e f : ℕ} {g : Laws} {v u : Rows}
    (h : Flow.same (indexedPart q g v e f) u = true) :
    Flow.same (part q g v e f) u = true := by
  rw [part_indexed]
  exact h

def indexedSquare (q : ℕ) (g : Laws) (v : Rows) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => Direct.dot (g false e f a b a) i o (Direct.rear q g v e f)
      mean4 (val 8 8) (val 8 9) (val 8 9) (val 9 9)

theorem checkSquare {q : ℕ} {g : Laws} {v u : Rows}
    (h : Flow.same (indexedSquare q g v) u = true) :
    Flow.same (squareStep q g v) u = true := by
  simp only [squareStep, Direct.dot_eq, indexed_rear]
  exact h

theorem checkBoth {q k : ℕ} {g : Laws} {v u : Rows}
    (h : Flow.same (Direct.front q k g (Direct.rear q g v)) u = true) :
    Flow.same (waveF q k g (waveR q g v)) u = true := by
  simp only [waveF, Direct.dot_eq, indexed_rear]
  exact h

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-20, Kasimir. Evaluate the final component of the mean
-- directly in the kernel when checking the combined grid.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
theorem last_value (q e f : ℕ) (g : Laws) (v : Flow.Rows) :
    Flow.same (part q g v e f) (indexedPart q g v e f) = true :=
  beq_iff_eq.mpr (part_indexed q g v e f)
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- Grid checks in recursor form, proved equal to the forms above.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
noncomputable section
namespace Direct
def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α :=
  Nat.rec (motive := fun _ => List α → List α) (fun t => t) (fun k r t => r (f k :: t)) n []

theorem tab_eq {α : Type} (n : ℕ) (f : ℕ → α) : tab n f = (List.range n).map f := by
  have H : ∀ t, Nat.rec (motive := fun _ => List α → List α) (fun t => t)
      (fun k r t => r (f k :: t)) n t = (List.range n).map f ++ t := by
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; exact (ih _).trans (by simp [List.range_succ])
  exact (H []).trans (List.append_nil _)

def cellsR (q l : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Rows :=
  tab (8*(l+1)) fun i => if i < 8 || i/8+i%8 > l then [] else tab (q+1-i/8-i%8) (f (i/8) (i%8))

theorem cellsR_eq : cellsR = Flow.cells := by funext q l f; simp only [cellsR, Flow.cells, tab_eq]

def eqL (x : List ℕ) : List ℕ → Bool :=
  List.rec (fun y => List.rec true (fun _ _ _ => false) y)
    (fun a _ r y => List.rec false (fun b t _ => cond (Nat.beq a b) (r t) false) y) x

def eqR (x : Rows) : Rows → Bool :=
  List.rec (fun y => List.rec true (fun _ _ _ => false) y)
    (fun a _ r y => List.rec false (fun b t _ => cond (eqL a b) (r t) false) y) x

theorem eqL_ok : ∀ (x y : List ℕ), eqL x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by change false = true at h; cases h
  | a :: x, b :: y, h => by
    change cond (Nat.beq a b) (eqL x y) false = true at h
    cases hab : Nat.beq a b <;> rw [hab] at h
    · cases h
    · rw [Nat.eq_of_beq_eq_true hab, eqL_ok x y h]

theorem eqR_ok : ∀ (x y : Rows), eqR x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by change false = true at h; cases h
  | a :: x, b :: y, h => by
    change cond (eqL a b) (eqR x y) false = true at h
    cases hab : eqL a b <;> rw [hab] at h
    · cases h
    · rw [eqL_ok a b hab, eqR_ok x y h]

theorem same_of {x y : Rows} (h : eqR x y = true) : Flow.same x y = true := by
  rw [eqR_ok x y h]; exact beq_iff_eq.mpr rfl

-- Kernel cache keys: the entries of one coefficient list share their low 64 bits with the
-- entries of many other lists, and a literal is hashed by its low 64 bits only. `keyOf` gives
-- every entry its own key (list code and position) without changing its value.
def keyOf (x _u : ℕ) : ℕ := x
def keyList (t : ℕ) (xs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x _ r k => force (Nat.succ k) fun k1 => keyOf x k :: r k1) xs t
theorem keyList_eq (xs : List ℕ) : ∀ t, keyList t xs = xs := by
  induction xs with
  | nil => intro t; rfl
  | cons x xs ih =>
    intro t
    show force (Nat.succ t) (fun k1 => keyOf x t :: keyList k1 xs) = x :: xs
    rw [Radix.force_eq, ih]; rfl
def keyMix (u v : ℕ) : ℕ := Nat.add (Nat.mul u 64) v
def lawKeys (g : Laws) : Laws := fun r e f a b x =>
  force (Nat.mul (keyMix (keyMix (keyMix (keyMix (keyMix (cond r 1 2) e) f) a) b) x) 256)
    fun t => keyList t (g r e f a b x)
theorem lawKeys_eq (g : Laws) : lawKeys g = g := by
  funext r e f a b x
  simp only [lawKeys, Radix.force_eq, keyList_eq]

def colD (v : Rows) (i e : ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun j _ t =>
    Nat.add (Up.fetch (Up.fetch v (ix i j) []) e 0) (Nat.shiftLeft t (384*79))) (tab (8-i) id)

theorem colD_eq : colD = Quick.col := by
  funext v i e
  rw [colD, Quick.col, tab_eq, List.map_id]
  induction List.range (8-i) with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, ← ih]

def sweepD (v : Rows) (h o i : ℕ) :=
  down (mask 79) (Quick.sumAt (tab (o+1) fun e => choose o e * 7^(o-e)) (fun e => Nat.land
    (Nat.rec (motive := fun _ => ℕ) (colD v i e) (fun _ z => down (mask (79*(8-i)))
      (Nat.add (Nat.mul 7 z) (Nat.shiftRight z (384*79))) 3) h) (mask 79)) 0) (3*o)

def dotS0 (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :=
  down (mask 79) (List.rec (motive := fun _ => ℕ) 0 (fun x _ rest =>
    force (Nat.mod x 16) fun i =>
    force (Nat.add i (Nat.mod (Nat.shiftRight x 4) 16)) fun a =>
      Nat.add (Nat.mul (Nat.shiftRight x 8) (sweepD (v i) h o a)) rest) xs) 176

-- The body of `force` written out: one constant less to unfold per list entry and pass.
def dotS (xs : List ℕ) (h o : ℕ) (v : ℕ → Rows) :=
  down (mask 79) (List.rec (motive := fun _ => ℕ) 0 (fun x _ rest =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun i _ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun a _ =>
        Nat.add (Nat.mul (Nat.shiftRight x 8) (sweepD (v i) h o a)) rest)
        (Nat.add (Nat.add i (Nat.mod (Nat.shiftRight x 4) 16)) 1))
      (Nat.add (Nat.mod x 16) 1)) xs) 176

theorem dotS_old : dotS = dotS0 := by
  funext xs h o v; simp only [dotS, dotS0, Radix.force_eq]

theorem dotS_eq : dotS = dot := by
  rw [dotS_old]
  funext xs h o v; simp only [dotS0, dot, sweepD, Quick.sweep, Quick.roll, colD_eq, tab_eq, outs]

def dotV0 (xs : List ℕ) (h o : ℕ) (v : Rows) :=
  down (mask 79) (List.rec (motive := fun _ => ℕ) 0 (fun x _ rest =>
    force (Nat.add (Nat.mod x 16) (Nat.mod (Nat.shiftRight x 4) 16)) fun a =>
      Nat.add (Nat.mul (Nat.shiftRight x 8) (sweepD v h o a)) rest) xs) 176

def dotV (xs : List ℕ) (h o : ℕ) (v : Rows) :=
  down (mask 79) (List.rec (motive := fun _ => ℕ) 0 (fun x _ rest =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun a _ =>
      Nat.add (Nat.mul (Nat.shiftRight x 8) (sweepD v h o a)) rest)
      (Nat.add (Nat.add (Nat.mod x 16) (Nat.mod (Nat.shiftRight x 4) 16)) 1)) xs) 176

theorem dotV_old : dotV = dotV0 := by
  funext xs h o v; simp only [dotV, dotV0, Radix.force_eq]

def rearD (q : ℕ) (g : Laws) (v : Rows) (e f x : ℕ) :=
  cellsR q 7 fun a b h =>
    if x ≤ a then force h fun i => force (q-a-b-i) fun o => dotV (g true e f a b x) i o v else 0

-- `force x f = f x` as a rewrite that is not a `rfl` lemma: `simp` then builds a congruence
-- proof instead of asking the kernel for one definitional equality of the two loop bodies (which it
-- cannot decide in reasonable time or memory).
theorem force_cases {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

theorem rearD_eq : rearD = rear := by
  funext q g v e f x
  simp only [rearD, rear, cellsR_eq, show ∀ xs h o, dotV xs h o v = dot xs h o (fun _ => v)
    from fun _ _ _ => by rw [← dotS_eq, dotV_old, dotS_old]; simp only [dotV0, dotS0, force_cases]]

def frontD (q k : ℕ) (g : Laws) (s : Halves) :=
  cellsR q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => dotS (g false e f a b a) i o (s e f)
      if k = 1 then mean2 (val 8 0) (val 9 0) else
        mean4 (val 8 8) (val 8 9) (val 9 8) (val 9 9)

open Radix.PairedRows in
theorem gf {q k n : ℕ} {u v : Rows} {g : Laws} (h : grids q k g n = v)
    (hu : eqR (frontD q k (lawKeys g) (rearD q (lawKeys g) v)) u = true) : grids q k g (n+1) = u :=
  have hu : eqR (frontD q k g (rearD q g v)) u = true := by rw [lawKeys_eq] at hu; exact hu
  go h (by rw [← rearD_eq, show front = frontD by
    funext q k g s; simp only [frontD, front, cellsR_eq, dotS_eq]]; exact same_of hu)
end Direct

open Direct

def squareD (q : ℕ) (g : Laws) (v : Rows) :=
  cellsR q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => dotS (g false e f a b a) i o (rearD q g v e f)
      mean4 (val 8 8) (val 8 9) (val 8 9) (val 9 9)

theorem fastSquare {q : ℕ} {g : Laws} {v u : Rows} (h : eqR (squareD q (lawKeys g) v) u = true) :
    Flow.same (squareStep q g v) u = true :=
  have h : eqR (squareD q g v) u = true := by rw [lawKeys_eq] at h; exact h
  checkSquare (by rw [show indexedSquare q g v = squareD q g v by
    simp only [squareD, indexedSquare, cellsR_eq, dotS_eq, rearD_eq]]; exact same_of h)

def partD (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) :=
  cellsR q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o => dotS (g false e f a b a) i o (rearD q g v e f)

theorem partD_eq (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) : part q g v e f = partD q g v e f := by
  rw [part_indexed]; simp only [partD, indexedPart, cellsR_eq, dotS_eq, rearD_eq]

theorem fastPart {q e f : ℕ} {g : Laws} {v u : Rows} (h : eqR (partD q (lawKeys g) v e f) u = true) :
    Flow.same (part q g v e f) u = true := by rw [lawKeys_eq] at h; rw [partD_eq]; exact same_of h

theorem fast_value (q e f : ℕ) (g : Laws) (v : Rows) :
    Flow.same (part q g v e f) (partD q (lawKeys g) v e f) = true := by
  rw [lawKeys_eq]; exact beq_iff_eq.mpr (partD_eq q g v e f)

theorem fastBoth {q k : ℕ} {g : Laws} {v u : Rows} (h : eqR (frontD q k (lawKeys g) (rearD q (lawKeys g) v)) u = true) :
    Flow.same (waveF q k g (waveR q g v)) u = true :=
  have h : eqR (frontD q k g (rearD q g v)) u = true := by rw [lawKeys_eq] at h; exact h
  checkBoth (by rw [← rearD_eq, show Direct.front = frontD by
    funext q k g s; simp only [frontD, Direct.front, cellsR_eq, dotS_eq]]; exact same_of h)
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
