import ShrincsGolfCandidate.Caps2833.WirePackSimplex

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem digit4 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 4=W (digitAt r m 4 31) := by
  exact lifted s (quotientAddr s 4) (ma 2) (m.quotients 2/quotientBase) (qaddr4 r m sp s f) (src.qWord 2) (quotient_small v 2)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem cap_4 : ∀u : Bool,qHigh u 2<2^32 := by decide +kernel
private theorem logical_4 (r : Bool) : baseAt r 4 31=qHigh r 2 := by
   simp only [baseAt,show (4:Fin 5).val=4 by rfl,if_true,tailRad,if_neg (by decide : ¬31<29),if_pos (by decide : 31<33)]
theorem radix4 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 4)).zeroExtend 64=W (baseAt r 4 31) := by
  exact (lifted s (radixAddr s 4) (qa r 2) (qHigh r 2) (raddr4 r m sp s f) (src.qRadixWord 2) (cap_4 r)).trans (congrArg W (logical_4 r).symm)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem args4 : ArgumentRule 4 := by
  intro r m v sp s f src
  exact ⟨digit4 r m sp s v f src,(qaddr4 r m sp s f) ▸ safeQ4,(raddr4 r m sp s f) ▸ safeR4 r,radix4 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem digit5 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 5=W (digitAt r m 4 30) := by
  exact lifted s (quotientAddr s 5) (ma 1) (m.quotients 1/quotientBase) (qaddr5 r m sp s f) (src.qWord 1) (quotient_small v 1)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem cap_5 : ∀u : Bool,qHigh u 1<2^32 := by decide +kernel
private theorem logical_5 (r : Bool) : baseAt r 4 30=qHigh r 1 := by
   simp only [baseAt,show (4:Fin 5).val=4 by rfl,if_true,tailRad,if_neg (by decide : ¬30<29),if_pos (by decide : 30<33)]
theorem radix5 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 5)).zeroExtend 64=W (baseAt r 4 30) := by
  exact (lifted s (radixAddr s 5) (qa r 1) (qHigh r 1) (raddr5 r m sp s f) (src.qRadixWord 1) (cap_5 r)).trans (congrArg W (logical_5 r).symm)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem args5 : ArgumentRule 5 := by
  intro r m v sp s f src
  exact ⟨digit5 r m sp s v f src,(qaddr5 r m sp s f) ▸ safeQ5,(raddr5 r m sp s f) ▸ safeR5 r,radix5 r m sp s f src⟩

end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem digit6 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (v : Valid r m) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) : supplied s 6=W (digitAt r m 4 29) := by
  exact lifted s (quotientAddr s 6) (ma 0) (m.quotients 0/quotientBase) (qaddr6 r m sp s f) (src.qWord 0) (quotient_small v 0)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


private theorem cap_6 : ∀u : Bool,qHigh u 0<2^32 := by decide +kernel
private theorem logical_6 (r : Bool) : baseAt r 4 29=qHigh r 0 := by
   simp only [baseAt,show (4:Fin 5).val=4 by rfl,if_true,tailRad,if_neg (by decide : ¬29<29),if_pos (by decide : 29<33)]
theorem radix6 (r : Bool) (m : Material) (sp : Nat) (s : MachineState) (f : SimplexRank.Fixed r m sp s) (src : Inputs (sp+32) r m s) :
    (s.getWord32 (radixAddr s 6)).zeroExtend 64=W (baseAt r 4 29) := by
  exact (lifted s (radixAddr s 6) (qa r 0) (qHigh r 0) (raddr6 r m sp s f) (src.qRadixWord 0) (cap_6 r)).trans (congrArg W (logical_6 r).symm)
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem args6 : ArgumentRule 6 := by
  intro r m v sp s f src
  exact ⟨digit6 r m sp s v f src,(qaddr6 r m sp s f) ▸ safeQ6,(raddr6 r m sp s f) ▸ safeR6 r,radix6 r m sp s f src⟩
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem arg_values (i : Fin 7) : ArgumentRule i := by
  fin_cases i
  · exact args0
  · exact args1
  · exact args2
  · exact args3
  · exact args4
  · exact args5
  · exact args6
#print axioms arg_values
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end
