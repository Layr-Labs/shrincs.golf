import Lean
import ShrincsGolfCandidate.Sparse2928.Proof.NumericFast

/-! Pure Lean generation of untrusted numeric witnesses. Each elaborated result is an array of
natural literals. The scalar semantics and all claims about the literal arrays are checked in
separate modules. This alternative requires no external executable, data file, or file path. -/
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Generate
open Lean Meta Elab Term

def reencode (src n x : Nat) : Nat := Id.run do
  let mut out:=0
  for j in [0:n] do
    out:=out+(Fast.dig src x j <<< (832*j))
  return out

def wide (n : Nat) (f : Nat→Nat) : Nat := Id.run do
  let mut out:=0
  for j in [0:n] do out:=out+(f j <<< (832*j))
  return out

structure Tables where
  p : Vec
  a : Vec
  w : Vec
  k : Mat
  ends : Vec
  deriving Inhabited

def build : Tables := Id.run do
  let p:=Fast.bins 16 66
  let a:=Fast.bins 4 66
  let terminal:=Fast.bins 8 66
  let w:=Fast.wgt p 66
  let k:=Fast.cols 66 p w
  let ends:=tab 67 (fun m=>round (sum (m+1) (fun v=>Fast.dig 704 (terminal.getD m 0) v*localHi true m v)))
  return ⟨p,a,w,k,ends⟩

structure Snapshots where
  state : Mat
  diagonal : Mat
  temp : Mat
  deriving Inhabited

def snap (t : Tables) (q : Nat) : Snapshots := Id.run do
  let mut old:=tab (q+1) (fun z=>Fast.pack 512 (z+1) (t.ends.getD · 0))
  let toRows (r : Vec) := tab (q+1) (fun z=>reencode 512 (z+1) (r.getD z 0))
  let mut states:=#[toRows old]
  let mut diagonals : Mat := #[#[]]
  let mut temps : Mat := #[#[]]
  for _ in [0:10] do
    let ds:=tab (q+1) (fun b=>Fast.pack 512 (q-b+1) (fun j=>Fast.dig 512 (old.getD (j+b) 0) j))
    let ts:=tab (q+1) (fun z=>
      let weights:=t.p.getD (q-z) 0
      Fast.roundpack (sum (q-z+1) (fun b=>Fast.dig 704 weights b*ds.getD b 0)) (Fast.ones 512 (z+1)))
    old:=tab (q+1) (fun z=>
      let c:=t.k.getD z #[]
      let v:=ts.getD z 0
      Fast.roundpack (sum (z+1) (fun j=>c.getD j 0*Fast.dig 512 v j)) (Fast.ones 512 (z+1)))
    diagonals:=diagonals.push (tab (q+1) (fun b=>reencode 512 (q-b+1) (ds.getD b 0)))
    temps:=temps.push (toRows ts)
    states:=states.push (toRows old)
  return ⟨states,diagonals,temps⟩

initialize tableCache : IO.Ref (Option Tables) ← IO.mkRef none
initialize snapCache : IO.Ref (Option (Nat×Snapshots)) ← IO.mkRef none

private def tables : IO Tables := do
  if let some t ← tableCache.get then return t
  let t:=build
  tableCache.set (some t)
  return t

private def cachedSnap (t : Tables) (q : Nat) : IO Snapshots := do
  if let some (k,v) ← snapCache.get then
    if k=q then return v
  let v:=snap t q
  snapCache.set (some (q,v))
  return v

/-- Roles 0–2 give the two binomial arrays and terminal row. Roles 3–4 select kernel rows or
columns at a given height. Roles 5–7 select an occupancy's state, diagonal or temporary band. -/
elab "computedFixture " role:num index:num iteration:num : term => do
  let t ← tables
  let z:=index.getNat
  let r:=iteration.getNat
  unless z≤66 && r≤10 do throwError "out-of-range replay witness"
  let v : Vec ← match role.getNat with
    | 0 => pure (tab 67 (fun i=>reencode 704 (i+1) (t.p.getD i 0)))
    | 1 => pure (tab 67 (fun i=>reencode 704 (i+1) (t.a.getD i 0)))
    | 2 => pure #[wide 67 (t.ends.getD · 0)]
    | 3 => pure (tab (z+1) (fun m=>reencode 704 (z+1) (Fast.krow t.p t.w z m)))
    | 4 => pure (tab (z+1) (fun j=>reencode 512 (z+1) (read t.k z j)))
    | 5 => pure ((←cachedSnap t z).state.getD r #[])
    | 6 => pure ((←cachedSnap t z).diagonal.getD r #[])
    | 7 => pure ((←cachedSnap t z).temp.getD r #[])
    | _ => throwError "unknown replay witness role"
  mkArrayLit (mkConst ``Nat) (v.toList.map mkRawNatLit)

end ShrincsGolfCandidate.Sparse2928.Numeric.Generate
