import ShrincsGolfCandidate.Match.PairedBasis
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Store proposed score coefficients in adjacent
-- 197-bit fields. Kernel comparisons still use the full 384-bit spacing.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace CandidateRows

def lower (k : Nat) : Nat :=
  (2^(384*128)-1) / (2^(768*k)-1) * (2^(197*k)-1)

def expand (k x : Nat) :=
  let lo := Nat.land x (lower k)
  Nat.add lo (Nat.shiftLeft (Nat.sub x lo) (187*k))

def read (x : Nat) :=
  expand 1 (expand 2 (expand 4 (expand 8 (expand 16 (expand 32 (expand 64 x))))))

def fold (k x : Nat) :=
  let lo := Nat.land x (lower k)
  Nat.add lo (Nat.shiftRight (Nat.sub x lo) (187*k))

def save (x : Nat) :=
  fold 64 (fold 32 (fold 16 (fold 8 (fold 4 (fold 2 (fold 1 x))))))

open Lean in
def propose (key : Name) (grid : Rows) : Elab.Command.CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ key
  let word := mkConst ``Nat
  let list := fun t => mkApp (mkConst ``List [.zero]) t
  let encode := fun (x : Nat) =>
    if x < 2^384 then mkRawNatLit x else
    let y := save x
    if read y == x then mkApp (mkConst ``read) (mkRawNatLit y) else mkRawNatLit x
  let row := fun (xs : List Nat) => Flow.mkListLit word (xs.map encode)
  let value := Flow.mkListLit (list word) (grid.map row)
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := list (list word),
      value := ShareCommon.shareCommon' value, hints := .regular 1, safety := .safe })

end CandidateRows
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
def narrowRows (q k n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := origin q k
  CandidateRows.propose `v0 v
  for d in [:n] do
    let bg := swept q v
    let rows := books.map fun p => one q p.1 p.2 bg
    for i in [:rows.size] do
      CandidateRows.propose (Lean.Name.mkSimple s!"p{d+1}_{i}") rows[i]!
    v := Flow.cells q 7 fun a b h =>
      let x := fun i : ℕ => atH rows[i]! a b h
      if k = 1 then down (mask 79) (x 0 + x 1) 1
      else down (mask 79) (x 0 + 2*x 1 + x 2) 2
    CandidateRows.propose (Lean.Name.mkSimple s!"v{d+1}") v

elab "narrowScores " q:num k:num n:num : command => narrowRows q.getNat k.getNat n.getNat

def narrowWave (q k n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := origin q k
  CandidateRows.propose `v0 v
  for d in [:n] do
    v := advance q k books v
    CandidateRows.propose (Lean.Name.mkSimple s!"v{d+1}") v

elab "narrowWaves " q:num k:num n:num : command => narrowWave q.getNat k.getNat n.getNat
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
