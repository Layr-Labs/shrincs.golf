import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateStart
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
theorem start_reg (s:MachineState) (r:Reg) (h:r ∉ registerChanges) : (startCapture s).getReg r=s.getReg r := by
  have q2410 (u:MachineState) : (b2410 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2410Sym.res.st) (by decide +kernel) u _ r h
  have q2428 (u:MachineState) : (b2428 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2428Sym.res.st) (by decide +kernel) u _ r h
  have q243c (u:MachineState) : (b243c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b243cSym.res.st) (by decide +kernel) u _ r h
  have q2450 (u:MachineState) : (b2450 u).getReg r=u.getReg r:=
    (setPC_regsPreserved registerChanges _ _ r h).trans (setReg_regsPreserved (clob:=registerChanges) (rd:=.x25) (by decide) u _ r h)
  have q2454 (u:MachineState) : (b2454 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2454Sym.res.st) (by decide +kernel) u _ r h
  have q2464 (u:MachineState) : (b2464 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2464Sym.res.st) (by decide +kernel) u _ r h
  have q248c (u:MachineState) : (b248c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b248cSym.res.st) (by decide +kernel) u _ r h
  have q2490 (u:MachineState) : (b2490 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b2490Sym.res.st) (by decide +kernel) u _ r h
  have q249c (u:MachineState) : (b249c u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b249cSym.res.st) (by decide +kernel) u _ r h
  have q24a0 (u:MachineState) : (b24a0 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b24a0Sym.res.st) (by decide +kernel) u _ r h
  exact (q24a0 _).trans ((q249c _).trans ((q2490 _).trans ((q248c _).trans ((q2464 _).trans ((q2454 _).trans ((q2450 _).trans ((q243c _).trans ((q2428 _).trans (q2410 s)))))))))

#check start_reg
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
