import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafArgs
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitStore
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafReady

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev bodyEntry (s:MachineState) (r:Bool) (k:Fin 4) := LeafBegin.ready (LeafPrologue.lengthState s) r k
structure Opened (s t:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) : Prop where
  pc : t.pc=0x2410#64
  zero : t.getReg .x30=0#64
  static : Private.Static t k.val lf tree (Pool.base r k lf) (params r k.val).len (LeafBegin.capSrc r k)
  initialPart : LeafPrefix.State t [] (params r k.val).len k.val lf tree
  output : t.getReg .x6=LeafHash.result
  ra : t.getReg .x1=s.getReg .x1
  saved : LeafHash.Saved s t
  mem (x:Word) (hx:LeafInitialize.away x) : t.getMem x=s.getMem x

private theorem quiet (s:MachineState) (r:Bool) (k:Fin 4) :
    (LeafBegin.ready s r k).getReg .x1=s.getReg .x1 ∧ (LeafBegin.ready s r k).getReg .x6=s.getReg .x6 :=by
  constructor
  · exact LeafBegin.unchanged s r k .x1 (by decide)
  · exact LeafBegin.unchanged s r k .x6 (by decide)

theorem private_open (s:MachineState) (pc:s.pc=0x2298#64) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s r k lf tree sel) (small:lf<2^20) (different:sel≠.ofNat 64 lf)
    (rom:(s.getWord32 (LeafPrologue.lenSlot r k)).toNat=(params r k.val).len) :
    let n:=34+(if LeafBegin.branch r k then 38 else 37)
    let c:=34+(if LeafBegin.branch r k then 47 else 46)
    Steps signImage s n c (bodyEntry s r k) ∧ Opened s (bodyEntry s r k) r k lf tree :=by
  let a:=LeafPrologue.lengthState s
  obtain ⟨envSteps,atPC,facts,link⟩:=enter s pc r k lf tree sel env small rom
  obtain ⟨steps,atBody⟩:=LeafBegin.steps a atPC r k facts.toInputs
  obtain ⟨vars,zero⟩:=LeafBegin.private_ready a r k lf tree sel facts.toInputs facts.privateMode facts.leaf facts.treeId
    facts.selection different facts.factor facts.header
  have initialPart:=LeafInitialize.empty a r k lf tree facts.stack facts.header facts.treeId (LeafInitialize.zeros s env.stack)
  have no:=quiet a r k
  exact ⟨envSteps.trans steps,atBody,zero,vars,initialPart,no.2.trans facts.output,no.1.trans link,
    LeafInitialize.ready_saves s r k env.stack,LeafInitialize.ready_memory s r k env.stack⟩

#check private_open
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
