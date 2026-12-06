import ShrincsGolfCandidate.Caps2833.Signer.FinalPack
import ShrincsGolfCandidate.Caps2833.WirePackGroupsAll

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
theorem packed_actual (s : MachineState) (r : Bool) (m : Material) (pos : Word)
    (pc:s.pc=0x1e10#64) (stk:s.getReg .x2=sp) (ra:s.getMem slot=0x1018#64)
    (constants:constantsAt signImage s) (valid:Valid r m) (position:s.getMem 0x1100#64=pos)
    (route:decide (62*2^30≤pos.toNat)=r) (salt:saltAt s m.salt) (nodes:outputAt s r m) :
    ∃ t k c,Steps signImage s k c t ∧ k≤c ∧ c≤300017 ∧ t.pc=0x1018#64 ∧ t.getReg .x2=0xe00000#64 ∧
      represents t (some (encode r m)) :=
  packed WireCodec.pack_wire_spec s r m pos pc stk ra constants valid position route salt nodes
#print axioms packed_actual
end ShrincsGolfCandidate.Caps2833.Signer.Final
