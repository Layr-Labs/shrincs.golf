import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignTree

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 500000

/-- The last guard in each row starts from its separately addressed PRF seed.
An interior row also commits the addressed owner in the next row. -/
def guardedLeaf {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (who i : Nat) (next : Option Table) : M (Label × Label) := do
  let a := BitVec.ofNat 64 (r.pos.val+2^48*who)
  let d := Fin.last shape.depth
  let seed ← V3.Spec.queryH (Frames.seedRequest (Frames.seed sk) 1 s.val i 0 a)
  let (tip,opening) ← expose 3 s.val i d.val a (loNode129 seed) (shape.caps d) (r.word.val d)
  let q := match next with
    | none => Frames.stepRequest 4 s.val i 0 0 a tip
    | some roots => Frames.pairRequest 4 s.val i 0 a tip (roots ((who%16)*16+i))
  let answer ← V3.Spec.queryH q
  return (loNode129 answer,opening)

def guardLevel {shape : GuardShape} (s : Fin 11) (r : OpenRow shape) (who : Nat)
    (acc : Table × List Label) (j : Fin shape.depth) : M (Table × List Label) := do
  let address := BitVec.ofNat 64 (r.pos.val+2^48*who)
  let ends ← gather (2^(j.val+1)) fun i=>expose 3 s.val i.val j.val address (acc.1 i.val)
    (shape.caps j.castSucc) (r.word.val j.castSucc)
  let tips := extend zero (fun i=>(ends i).1)
  let openings := extend zero (fun i=>(ends i).2)
  let parents ← gather (2^j.val) fun i=>parent 5 s.val (2*i.val) j.val address
    (tips (2*i.val)) (tips (2*i.val+1))
  let ix := r.edge.val/2^(shape.depth-1-j.val)
  return (extend zero parents,openings (ix^^^1)::acc.2)

def guardedRow {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (who : Nat) (next : Option Table) : M (Label × List Label) := do
  let leaves ← gather (2^shape.depth) fun i=>guardedLeaf sk s r who i.val next
  let first := (extend zero (fun i=>(leaves i).1),[(leaves r.edge).2])
  let (roots,openings) ← (List.finRange shape.depth).reverse.foldlM (guardLevel s r who) first
  return (roots 0,openings)

def owners {shape : GuardShape} (sk : SecretKey) (s : Fin 11) (r : OpenRow shape)
    (count : Nat) (next : Option Table) : M (Table × List Label) := do
  let rows ← gather count fun i=>guardedRow sk s r i.val next
  return (extend zero (fun i=>(rows i).1),extend [] (fun i=>(rows i).2) r.owner.addr)

def forestMiddle (sk : SecretKey) (t : SampleTape.Fields) (acc : Table × List Label)
    (s : Fin 10) : M (Table × List Label) := do
  let (roots,openings) ← owners sk s.castSucc (SampleTape.middleRow t s) (if s.val=0 then 64 else 256) (some acc.1)
  return (roots,acc.2 ++ openings)

def forestSign (sk : SecretKey) (t : SampleTape.Fields) : M (Label × List Label) := do
  let terminal ← owners sk (Fin.last 10) (SampleTape.terminalRow t) 256 none
  let (roots,openings) ← (List.finRange 10).reverse.foldlM (forestMiddle sk t) terminal
  let i := (Owner.initial t.2.1.1 t.2.1.2).addr
  let (root,path) ← merkle 6 0 (BitVec.ofNat 64 t.1.val) 0 6 i roots
  return (root, openings ++ path)

end ShrincsGolfCandidate.Sparse2928.PublicSign
