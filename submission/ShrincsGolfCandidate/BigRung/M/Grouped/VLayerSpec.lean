import ShrincsGolfCandidate.BigRung.M.Ver.VLAYERPre
import ShrincsGolfCandidate.BigRung.GroupedScan

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Spec (LAYERS layer frozen)
open Rv (read128 RegsPreserved)
open Ver.VLAYER

def vlayerProg (s : MachineState) (i : Fin LAYERS) : Spec.Prog (Option (Nat × BitVec 128)) := do
  let L := frozen.layer i
  let q := qOf s i
  let trial ← Spec.search (Spec.layerInput i q (read128 s 0xc8)) (Spec.decodeDigits L) (ctrOf s i) 106
  match trial with
  | none => pure none
  | some (c,digits) =>
    let node ← GroupedSpec.layerRoot L i q digits (valsOf s i,pathOf s i)
    pure (some (c,node))

structure VLayerPost (H : Hash) (i : Fin LAYERS) (s t : MachineState) : Prop where
  res : t.getReg .x10 = if (Spec.eval H (vlayerProg s i)).isSome then 0 else 1
  node : ∀ c n, Spec.eval H (vlayerProg s i) = some (c,n) → read128 t 0xc8 = n
  frame : ∀ a, ¬ Writes a → t.getMem a = s.getMem a
  z176 : t.getMem 176 = 0
  z184 : t.getMem 184 = 0
  regs : RegsPreserved s t clobbers
end ShrincsGolfCandidate.BigRung.M.Grouped
