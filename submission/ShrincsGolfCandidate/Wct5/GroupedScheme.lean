import ShrincsGolfCandidate.Wct5.Scheme
import ShrincsGolfCandidate.Wct5.GroupedWire

namespace ShrincsGolfCandidate.Wct5.GroupedScheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

/-- Each accepting layer records the exact raw counter used in its accepted hash. -/
def collectHt (nodes : Fin TOTAL_NODES → Node) (starts : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option (Node × (Nat → Nat)))
  | 0, _, cur => pure (some (cur, fun _ => 0))
  | rem+1, pos, cur => do
    let l := D_LAYERS-(rem+1)
    let hl := htHeight l
    let tree := pos/2^hl
    let leaf := pos%2^hl
    let start := (starts ⟨l,by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
    let found ← searchLoop (fun c => wireHWots l tree leaf c cur) decodeWots 8 start
    match found with
    | none => pure none
    | some (ctr, digits) =>
      let vf := fun ci => if h : ci < HT_L then (digits ⟨ci,h⟩).val else 0
      let base := htSigBase l
      let next ← verifyTreeM false l tree leaf hl vf
        (sliceNodes nodes base HT_L) (sliceNodes nodes (base+HT_L) hl)
      return (← collectHt nodes starts rem tree next).map fun (root, rest) =>
        (root, fun i => if i=l then ctr else rest i)

def baseWire (s : Short) := amend s (fun _ => 0)

/-- The final comparison consists entirely of public codec operations. For eight-counter
    searches from a valid group base it follows from the lane layout and search bounds. -/
def finish (s : Short) (p : ParsedSig) (f : Nat) (cs : Nat → Nat) : Option Long :=
  let o : Offsets := fun lane => BitVec.ofNat 3 (if lane=0 then f else cs (lane-1))
  let w := amend s o
  let q : ParsedSig := {p with ctrFts := BitVec.ofNat 28 f, ctrsHt := fun i => BitVec.ofNat 24 (cs i.val)}
  if f < 2^28 ∧ (∀ i : Fin D_LAYERS, cs i.val < 2^24) ∧ decodeSig w = some q then some w else none

def expand (msg : Message) (pk : PublicKey) (s : Short) : OracleComp HashSpec (Option Long) := do
  match decodeSig (baseWire s) with
  | none => pure none
  | some p =>
    let found ← searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 8 p.ctrFts.toNat
    match found with
    | none => pure none
    | some (f,posBv,coords) =>
      let roots ← verifyWctLoop posBv.toNat coords p.nodes WCT_K []
      let fr ← hQuery (wireForestRoot posBv.toNat roots)
      match ← collectHt p.nodes p.ctrsHt D_LAYERS posBv.toNat (ansNode fr) with
      | none => pure none
      | some (top,cs) => if nodeLo top = pk then pure (finish s p f cs) else pure none

theorem finish_spec (s : Short) (p : ParsedSig) (f : Nat) (cs : Nat → Nat) (w : Long)
    (accepted : finish s p f cs = some w) :
    pack w = s ∧ f < 2^28 ∧ (∀ i : Fin D_LAYERS, cs i.val < 2^24) ∧
    decodeSig w = some {p with ctrFts := BitVec.ofNat 28 f, ctrsHt := fun i => BitVec.ofNat 24 (cs i.val)} := by
  unfold finish at accepted
  dsimp only at accepted
  split at accepted
  next valid =>
    injection accepted with hw
    subst w
    exact ⟨pack_amend _ _,valid⟩
  next => contradiction

end ShrincsGolfCandidate.Wct5.GroupedScheme
