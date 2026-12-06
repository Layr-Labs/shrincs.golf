import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateDispatch

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private first_header from ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem same_inputs (s:MachineState) (l lf tree ch:Nat) (w:CaptureWork s l lf tree ch) :
    CaptureWork (SeedLoad.finish s) l lf tree ch :=
  ⟨w.stack,w.last,w.selected,w.pathWidth,w.nodeWidth,w.radix,w.factor,w.stride,w.head,w.treeWord,w.index⟩

theorem start_chain (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552)
    (l lf tree : Nat) (ch : Fin 23) (n v : Nat) (w : CaptureWork s l lf tree ch) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v) :
    Steps signImage s 36 45 (startCapture s) ∧
    Saving (startCapture s) (ChainModel.header l lf ch 0) (.ofNat 64 tree) (nodeOf v) ch 1 n ∧
    atNode (startCapture s) ch 0=nodeOf v := by
  let u:=SeedLoad.finish s
  obtain ⟨fetch,atSetup,d0,c0,v0,_⟩:=SeedLoad.fetch s pc i src
  have vAt:(u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v:=v0.trans value
  obtain ⟨run,inv,atZero⟩:=dispatch_loaded u atSetup l lf tree ch n v (same_inputs s l lf tree ch w) d0 (c0.trans cap) positive small vAt
  exact ⟨fetch.trans run,inv,atZero⟩

#check start_chain
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
