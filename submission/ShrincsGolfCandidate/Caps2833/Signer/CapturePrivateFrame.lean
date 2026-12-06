import ShrincsGolfCandidate.Caps2833.Signer.CaptureRegisters
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateFrame

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private before from ShrincsGolfCandidate.Caps2833.Signer.CaptureHeader
open private memory from ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateFrame
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open private same_inputs from ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateStart

private theorem from_dispatch (u:MachineState) (p:u.pc=0x2454#64) (l lf tree:Nat) (ch:Fin 23) (w:CaptureWork u l lf tree ch)
    (x:Word) (hx:Outside x) (exc:∀j:Fin 3,x≠location ch 0 j): (enter (withSeed u)).getMem x=u.getMem x:=by
  obtain ⟨_,here,pointer⟩:=before u p w.stack w.last ch w.index w.pathWidth w.selected
  obtain ⟨_,_,_,keep,_⟩:=seed_write (setup u) here ch.val ch.isLt pointer
  have node:(withSeed u).getMem x=(setup u).getMem x:=keep x (by simpa [location] using exc 0) (exc 1) (exc 2)
  exact node.trans (memory (b2454 u) w.stack w.last x hx)

theorem initial_memory (s:MachineState) (p:s.pc=0x2410#64) (l lf tree:Nat) (ch:Fin 23) (w:CaptureWork s l lf tree ch)
    (i:Fin 23552) (src:SeedLoad.Source s i) (x:Word) (hx:Outside x)
    (exc:∀j:Fin 3,x≠location ch 0 j) : (startCapture s).getMem x=s.getMem x :=by
  let u:=SeedLoad.finish s
  obtain ⟨_,atSetup,_,_,_,_⟩:=SeedLoad.fetch s p i src
  have facts:=same_inputs s l lf tree ch w
  exact from_dispatch u atSetup l lf tree ch facts x hx exc

#check initial_memory
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
