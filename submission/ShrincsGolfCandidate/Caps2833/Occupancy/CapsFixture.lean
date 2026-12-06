import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessSmall
import ShrincsGolfCandidate.Caps2833.Occupancy.LiteWeights

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights.Light.TraceGen
open Lean Meta Elab Term
set_option autoImplicit false
set_option exponentiation.threshold 2000000
private def ones (s n:Nat):Nat:=(2^(s*n)-1)/(2^s-1)
private def roundpack (x u:Nat):Nat:=(((x+(2^224-1)*u) >>> 224) &&& ((2^256-1)*u))
private def mask256 : Nat := 2 ^ 256 - 1

private def reencFast (src n x : Nat) : Nat := Id.run do
  let mut r := x
  let mut out := 0
  for j in [0 : n] do
    let cell := r &&& mask256
    if cell != 0 then
      out := out + (cell <<< (832 * j))
    r := r >>> src
  return out

private def pack704 (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0 : n] do
    let v := f j
    if v != 0 then
      out := out + (v <<< (704 * j))
  return out

private def pack512 (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut out := 0
  for j in [0 : n] do
    let v := f j
    if v != 0 then
      out := out + (v <<< (512 * j))
  return out

private def round2pack704 (x n : Nat) : Nat :=
  let u := ones 704 n
  ((x + (unit * unit - 1) * u) >>> 448) &&& (mask256 * u)


private def buildRowGL704 (r : Bool) (j : Nat) (b16 : Mat) (p704 : Vec) (z m : Nat) : Nat :=
  if m ≤ 10 then
    let aLen := z - m + 1
    let bm := b16.getD m #[]
    let bzm := b16.getD (z - m) #[]
    let prod := Id.run do
      let mut acc := 0
      for v in [0 : m + 1] do
        let w := bm.getD v 0
        if w != 0 then
          let poly := pack704 aLen fun a =>
            bzm.getD a 0 * gl r j v (m - v) (z - m - a)
          acc := acc + ((w * poly) <<< (704 * v))
      return acc
    round2pack704 prod (z + 1)
  else
    let prod := (p704.getD m 0 <<< 224) * p704.getD (z - m) 0
    round2pack704 prod (z + 1)

private def transpose704to512 (z : Nat) (rows704 : Vec) : Vec := Id.run do
  let mut cols : Vec := Array.replicate (z + 1) 0
  for m in [0 : z + 1] do
    let mut r := rows704.getD m 0
    let shift := 512 * m
    for j in [0 : z + 1] do
      let cell := r &&& mask256
      if cell != 0 then
        cols := cols.set! j (cols.getD j 0 + (cell <<< shift))
      r := r >>> 704
  return cols


private def columns (r:Bool) (j q:Nat) (b16:Mat) (p704:Vec):Mat:=Id.run do
 let w:=tab (q+1) fun m=>pack704 (m+1) fun v=>read b16 m v*gu r j m v
 return tab (q+1) fun z=>transpose704to512 z (tab (z+1) fun m=>
   if j=5 then round2pack704 (w.getD m 0 * p704.getD (z-m) 0) (z+1)
   else buildRowGL704 r j b16 p704 z m)
private structure F5Trace where
  state : Mat
  diagonal : Mat
  temp : Mat
  deriving Inhabited

private def extractDiags512 (q : Nat) (cur : Vec) : Vec := Id.run do
  let mut ds : Vec := Array.replicate (q + 1) 0
  for i in [0 : q + 1] do
    let mut r := cur.getD i 0
    for j in [0 : i + 1] do
      let cell := r &&& mask256
      if cell != 0 then
        let b := i - j
        ds := ds.set! b (ds.getD b 0 + (cell <<< (512 * j)))
      r := r >>> 512
  return ds

private def runTrace (b16 : Mat) (q : Nat) (ends : Vec) (ks : Array Mat) : F5Trace := Id.run do
  let mut cur : Vec := tab (q + 1) fun z => pack512 (z + 1) (ends.getD · 0)
  let toWide (v : Vec) : Vec := tab (q + 1) fun z => reencFast 512 (z + 1) (v.getD z 0)
  let mut states : Mat := #[toWide cur]
  let mut diags : Mat := #[#[]]
  let mut temps : Mat := #[#[]]
  for kCols in ks do
    let ds := extractDiags512 q cur
    let ts := tab (q + 1) fun z => Id.run do
      let wRow := b16.getD (q - z) #[]
      let mut acc := 0
      for b in [0 : q - z + 1] do
        let w := wRow.getD b 0
        if w != 0 then
          acc := acc + w * ds.getD b 0
      return roundpack acc (ones 512 (z + 1))
    cur := tab (q + 1) fun z => Id.run do
      let c := kCols.getD z #[]
      let mut r := ts.getD z 0
      let mut acc := 0
      for j in [0 : z + 1] do
        let v := r &&& mask256
        if v != 0 then
          acc := acc + c.getD j 0 * v
        r := r >>> 512
      return roundpack acc (ones 512 (z + 1))
    diags := diags.push (tab (q + 1) fun b => reencFast 512 (q - b + 1) (ds.getD b 0))
    temps := temps.push (toWide ts)
    states := states.push (toWide cur)
  return ⟨states,diags,temps⟩
private def build (r upper:Bool) (q:Nat):F5Trace:=Id.run do
 let b16:=bins 16 q
 let p704:=tab (q+1) fun n=>pack704 (n+1) (read b16 n)
 let j:=if upper then 5 else 11
 let d:=if upper then 16 else 8
 let ends:=tab (q+1) fun m=>rounded (sum (m+1) fun v=>weight d m v * gu r j m v)
 let ks:=(List.range j).toArray.map fun i=>columns r (j-1-i) q b16 p704
 return runTrace b16 q ends ks

initialize capCache : IO.Ref (Option (Nat × F5Trace)) ← IO.mkRef none
private def fetch (r upper:Bool) (q:Nat):IO F5Trace:=do
 let k:=4*q + (if r then 2 else 0) + (if upper then 1 else 0)
 if let some (k',v) ← capCache.get then
   if k'=k then return v
 let v:=build r upper q
 capCache.set (some (k,v))
 return v

/-- Propose raw integer arrays for the checked transition. This computation contributes no proof terms. -/
elab "capsFixture " route:num upper:num load:num stage:num kind:num : term => do
 let q:=load.getNat
 let i:=stage.getNat
 unless route.getNat≤1 && upper.getNat≤1 && q≤63 && i≤11 do throwError "invalid trace coordinates"
 let t ← fetch (route.getNat=1) (upper.getNat=1) q
 let a:Vec ← match kind.getNat with
   | 0 => pure (t.state.getD i #[])
   | 1 => pure (t.diagonal.getD i #[])
   | 2 => pure (t.temp.getD i #[])
   | _ => throwError "unknown trace field"
 mkArrayLit (mkConst ``Nat) (a.toList.map mkRawNatLit)

end F5Caps2833.Occupancy.NumericWeights.Light.TraceGen
