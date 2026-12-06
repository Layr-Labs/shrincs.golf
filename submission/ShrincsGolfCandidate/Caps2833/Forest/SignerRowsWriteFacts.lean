import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBranch
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopData

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerTop (Facts Holds holds_nil holds_cons evaluate regval pcval checkOb inRange memoryOrigin memory_value valid store_frame)
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def flatPtr (i:Nat):Word:=w (0x680000+24*i)
def writeWindow (r i:Nat):List (Nat×Nat):=[(0x680000+6144*(r%2)+24*i,0x680000+6144*(r%2)+24*i+24)]
def writeFacts (i:Nat):Facts:=[(.x2,0xdffea0#64),(.x23,flatPtr i)]
def Check (j:Fin 512):Prop:=let f:=writeFacts j.val;let u:=b33e4Sym.res
 u.st.obl.all (checkOb f)=true ∧ u.st.mem.all (inRange f (0x680000+24*j.val) (0x680000+24*j.val+24))=true ∧
 (∀k:Fin 3,memoryOrigin f (flatPtr j.val+w (8*k.val)) u.st.mem=some (.ram (0xdfff58#64+w (8*k.val)))) ∧
 evaluate f (u.st.regs.get .x23)=some (flatPtr (j.val+1))
instance (j:Fin 512) : Decidable (Check j):=by unfold Check;infer_instance
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
