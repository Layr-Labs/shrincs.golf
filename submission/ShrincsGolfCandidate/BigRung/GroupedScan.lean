import ShrincsGolfCandidate.BigRung.Spec.Program

/-! The grouped verifier searches among the 106 possible remainders of each
counter. A successful result carries the winning counters and the recovered
public root. The forest and one-time paths are evaluated once. -/
namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

def base (c : Nat) := c/106*106

def layerRoot (L : LayerP) (i q : Nat) (digits : List Nat)
    (part : List (BitVec 129) × List (BitVec 128)) : Prog (BitVec 128) := do
  let ends ← (List.range L.l).mapM fun c =>
    walk (wordAH 2 i 0 q) c (L.radix c-1-digits.getD c 0) (part.1.getD c 0) (digits.getD c 0)
  let a ← ask (packQuery (wordAH 3 i 0 q) ends)
  climb (onodeWord i) q part.2 0 (T128 a) L.h

def forestRoot (f : Gen.DigestFields) (p : SigParts) : Prog (BitVec 128) := do
  let roots ← (List.range frozen.kt).mapM fun t =>
    verifyTree frozen f.idx t (f.cs.getD t 0) (frozen.unrankCodeword (f.ranks.getD t 0))
      (p.fparts.getD t ([],[]))
  return T128 (← ask (rootsQuery (wordAF 12 0 0 f.idx) roots))

def scanLayers (idx : Nat) (p : SigParts) : Nat → BitVec 128 → Nat →
    Prog (Option (List Nat × BitVec 128))
  | _, msg, 0 => pure (some ([],msg))
  | i, msg, n+1 => do
    let L := frozen.layer i
    let q := idx / 2^frozen.off i
    match ← search (layerInput i q msg) (decodeDigits L) (base (p.ctrs.getD i 0)) 106 with
    | none => pure none
    | some (c,x) =>
      let node ← layerRoot L i q x (p.lparts.getD i ([],[]))
      match ← scanLayers idx p (i+1) node n with
      | none => pure none
      | some (cs,top) => pure (some (c::cs,top))

def scan (msg : Message) (p : SigParts) : Prog (Option (Nat × List Nat × BitVec 128)) := do
  match ← search (digestInput p.R msg) frozen.parseDigest (base p.dctr) 106 with
  | none => pure none
  | some (c,f) =>
    let node ← forestRoot f p
    match ← scanLayers f.idx p 0 node frozen.d with
    | none => pure none
    | some (cs,top) => pure (some (c,cs,top))

end ShrincsGolfCandidate.BigRung.GroupedSpec
