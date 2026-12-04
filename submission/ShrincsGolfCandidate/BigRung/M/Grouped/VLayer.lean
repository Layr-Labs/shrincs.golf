import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerJoin
import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerScan

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv (Reaches)
open Image (verifyImage)
open Ver.VLAYER
open Spec (LAYERS)

theorem vlayer_tree (H : Hash) (i : Fin LAYERS) (s : MachineState)
    (pc : s.pc=0x161c) (hs : Pre i s) (base : ctrOf s i %106=0) (bound : ctrOf s i<2^23) :
    ∃ t k cy, Reaches H verifyImage s t k cy (Spec.qtrace H (vlayerProg s i)) ∧
      k≤30000 ∧ cy≤118000 ∧ t.pc=s.getReg .x1 ∧ VLayerPost H i s t :=
  vlayer_of_scan H i s hs (VLayerScan.scan H i s pc hs base bound)

end ShrincsGolfCandidate.BigRung.M.Grouped
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.vlayer_tree
