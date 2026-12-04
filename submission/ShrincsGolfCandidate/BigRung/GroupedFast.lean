import ShrincsGolfCandidate.BigRung.GroupedSpec

namespace ShrincsGolfCandidate.BigRung.GroupedSpec
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung.Spec

def verdict (pk : PublicKey) : Option (List Nat × BitVec 128) → Prog Bool
  | none => pure false
  | some (_,node) => pure (node == pk)

def fastParts (m : Message) (pk : PublicKey) (p : SigParts) : Prog Bool := do
  match ← search (digestInput p.R m) frozen.parseDigest (base p.dctr) 106 with
  | none => pure false
  | some (_,f) =>
    let node ← forestRoot f p
    scanLayers f.idx p 0 node frozen.d >>= verdict pk

def fast (m : Message) (pk : PublicKey) (s : GroupedWire.Short) : Prog Bool :=
  match decodeSig frozen (GroupedWire.expand0 s) with
  | none => pure false
  | some p => fastParts m pk p

def result (b : Bool) : Option Unit := if b then some () else none

/-- Dropping the recovered counters from the return value preserves the whole oracle program. -/
theorem verify_fast (m : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    programs .verify (m,pk,s) = result <$> fast m pk s := by
  change (fun y => y.map (fun _ => ())) <$> expand m pk s = _
  unfold fast expand
  cases hd : decodeSig frozen (GroupedWire.expand0 s) with
  | none => rfl
  | some p =>
    simp only [scan, fastParts, map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext d
    cases d with
    | none => rfl
    | some a =>
      rcases a with ⟨c,f⟩
      simp only [bind_assoc]
      congr 1
      funext node
      congr 1
      funext v
      cases v with
      | none => rfl
      | some z =>
        rcases z with ⟨cs,top⟩
        by_cases same : top=pk <;> simp [verdict,result,same]

end ShrincsGolfCandidate.BigRung.GroupedSpec
