import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateSetup

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private first_header from ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem dispatch_loaded (u:MachineState) (atSetup:u.pc=0x2454#64) (l lf tree:Nat) (ch:Fin 23) (n v:Nat)
    (w:CaptureWork u l lf tree ch) (d0:u.getReg .x5=0#64)
    (cap:u.getReg .x25=BitVec.ofNat 64 n) (positive:0<n) (small:n<70)
    (vAt:(u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v) :
    Steps signImage u 24 30 (enter (withSeed u)) ∧
    Saving (enter (withSeed u)) (ChainModel.header l lf ch 0) (.ofNat 64 tree) (nodeOf v) ch 1 n ∧
    atNode (enter (withSeed u)) ch 0=nodeOf v := by
  obtain ⟨init,ready⟩:=setup_loaded u atSetup l lf tree ch n v w d0 cap positive small vAt
  obtain ⟨next,inv,stored⟩:=dispatch_only (withSeed u) l lf tree ch n v ready positive small
  exact ⟨init.trans next,inv,stored⟩

#check dispatch_loaded
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
