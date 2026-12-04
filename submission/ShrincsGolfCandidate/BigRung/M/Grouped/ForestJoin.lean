import ShrincsGolfCandidate.BigRung.M.Grouped.Layers
import ShrincsGolfCandidate.BigRung.M.Ver.StartRoot
import ShrincsGolfCandidate.BigRung.M.Grouped.DigestRetry
namespace ShrincsGolfCandidate.BigRung.M.Grouped.ForestJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Ver.Start
open Spec (SigFlat digestIndex Admissible partsOf)

def afterRoots (v : Inputs) (flat : SigFlat) (idx : Nat) (roots : List (BitVec 128)) : Spec.Prog Bool := do
  let a ← Spec.ask (Spec.rootsQuery (Spec.wordAF 12 0 0 idx) roots)
  Layers.layerRest flat idx v.pk 0 (Spec.T128 a) 4

def afterSearch (v : Inputs) (flat : SigFlat) : Option (Nat × Spec.Gen.DigestFields) → Spec.Prog Bool
  | none => pure false
  | some (_,f) => do
    let root ← GroupedSpec.forestRoot f (partsOf flat)
    Layers.layerRest flat f.idx v.pk 0 root 4

theorem afterSearch_good (v : Inputs) (flat : SigFlat) (n : Nat) (d : BitVec 256) :
    afterSearch v flat (some (n,decodedDigest d)) =
      forestProg flat d >>= afterRoots v flat (digestIndex d).toNat := by
  unfold afterSearch GroupedSpec.forestRoot
  simp only [bind_assoc]
  rfl

variable {im : Riscv.Image} (B : Blocks im) (H : Hash) {v : Inputs}

theorem root_layers (inner : Layers.LayerStep B H) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat)
    (base : ∀ i : Fin 4, Spec.layerCounter flat i %106=0) (d : BitVec 256)
    (r : Fin 4 → BitVec 128) (s : MachineState) (pc : s.pc=B.entry+180) (hs : Keep v s)
    (data : Parsed d s) (roots : Roots r 4 s) :
    Finish B H s 472304 (afterRoots v flat (digestIndex d).toNat (List.ofFn r)) := by
  obtain ⟨u,run,pu,ku,ix,ux,node⟩ := Ver.Start.root_prepare B H d r s pc hs data roots
  have rest := Layers.layers_run B H inner flat hu base _ (digestIndex d).isLt 4 0 rfl u ku ix pu ux
  rw [node] at rest
  unfold afterRoots
  apply Finish.bind (d := 472033) run
  rw [Spec.eval_ask]
  exact rest

theorem forest (inner : Layers.LayerStep B H) (htree : TreeHyp im B.vtree)
    (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (base : ∀ i : Fin 4, Spec.layerCounter flat i %106=0)
    (d : BitVec 256) (hd : Admissible d) (n : Nat) (s : MachineState) (pc : s.pc=B.entry+124)
    (hs : Keep v s) (data : Parsed d s) : Finish B H s 552861 (afterSearch v flat (some (n,decodedDigest d))) := by
  rw [afterSearch_good]
  obtain ⟨t,rt,pt,kt,dt,roots⟩ := forest_run B htree H flat hu d hd s pc hs data
  apply Finish.bind (d := 472304) rt
  rw [forest_eval]
  exact root_layers B H inner flat hu base d _ t pt kt dt roots

end ShrincsGolfCandidate.BigRung.M.Grouped.ForestJoin
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.ForestJoin.forest
