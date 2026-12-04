import ShrincsGolfCandidate.BigRung.M.Grouped.ForestJoin
import ShrincsGolfCandidate.BigRung.GroupedWire

namespace ShrincsGolfCandidate.BigRung.M.Grouped.VerifyCore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver.Start (Inputs Keep Run Finish Blocks TreeHyp)
open Spec (digestCounter randomizer partsOf SigFlat)
open Image (verifyImage)

def input (m : Message) (pk : PublicKey) (s : GroupedWire.Short) : Inputs := ⟨m,pk,GroupedWire.expand0 s⟩

theorem logical_input (m : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∃ flat, Spec.unpack (input m pk s).sig=some flat := by
  have decoded := GroupedWire.decodeSig_expandWith s 0 []
  erw [Spec.decodeSig_bridge (GroupedWire.expandWith s 0 [])] at decoded
  cases hu : Spec.unpack (input m pk s).sig with
  | some flat => exact ⟨flat,rfl⟩
  | none =>
    change Spec.unpack (GroupedWire.expandWith s 0 [])=none at hu
    rw [hu] at decoded
    contradiction

theorem finish (B : Blocks verifyImage) (H : Hash) (entry : B.entry=0x1000) (hashEntry : B.hn.entry=0x1138)
    (inner : Layers.LayerStep B H) (tree : TreeHyp verifyImage B.vtree)
    (m : Message) (pk : PublicKey) (short : GroupedWire.Short)
    (flat : SigFlat) (hu : Spec.unpack (input m pk short).sig=some flat)
    (initial t : MachineState) (load : Steps verifyImage initial 1439 1478 t)
    (pc : t.pc=0x1014) (reg : t.getReg .x9=5328) (keep : Keep (input m pk short) t) :
    let v := input m pk short
    Finish B H initial 594870 (DigestRun.groupSearch v (randomizer flat) (digestCounter flat) 106 >>=
      ForestJoin.afterSearch v flat) := by
  let v := input m pk short
  have decoded : Spec.decodeSig Spec.frozen (GroupedWire.expand0 short) = some (partsOf flat) := by
    erw [Spec.decodeSig_bridge (GroupedWire.expand0 short)]
    change (Spec.unpack (input m pk short).sig).map _=_
    rw [hu]; rfl
  obtain ⟨aligned,bound,_,layers⟩ := GroupedWire.base_counters short (partsOf flat) decoded
  change digestCounter flat%106=0 at aligned
  change digestCounter flat < 2^25 at bound
  have byLayer (i : Fin 4) : Spec.layerCounter flat i %106=0 := by
    have h := (layers i).1
    change ((List.ofFn (Spec.layerCounter flat)).getD i.val 0)%106=0 at h
    rwa [Ver.Start.getD_fn] at h
  obtain ⟨a,ra,ready⟩ := DigestRun.first B H flat hu t (entry ▸ pc) keep reg
  obtain ⟨u,ru,post⟩ := DigestRun.trials B H entry hashEntry (n:=digestCounter flat) 106
    (by decide) (by decide) (by omega) (by omega) ready
  let g := DigestRun.groupSearch v (randomizer flat) (digestCounter flat) 106
  have loadRun : Run H verifyImage initial t 1478 [] := ⟨1439,1478,.of_steps load,by decide,le_rfl⟩
  have front : Run H verifyImage initial u 42009 (Spec.qtrace H g) :=
    (loadRun.cat ra).cat ru
  apply Finish.bind (d:=552861) front
  change Finish B H u 552861 (ForestJoin.afterSearch v flat (Spec.eval H g))
  change DigestRun.SearchEnd B v H (randomizer flat) (Spec.eval H g) u at post
  cases out : Spec.eval H g with
  | none =>
    rw [out] at post
    change u.pc=B.entry+268 at post
    exact (Ver.Start.finish_no B post).le (by decide)
  | some p =>
    obtain ⟨n,f⟩ := p
    rw [out] at post
    obtain ⟨pt,kt,hd,parsed,hf⟩ := post
    rw [hf]
    exact ForestJoin.forest B H inner tree flat hu byLayer _ hd n u pt kt parsed

end ShrincsGolfCandidate.BigRung.M.Grouped.VerifyCore
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.VerifyCore.finish
