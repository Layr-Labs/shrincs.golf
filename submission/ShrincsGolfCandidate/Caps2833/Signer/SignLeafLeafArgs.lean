import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSaved
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafState

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
structure Arguments (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word) : Prop where
  stack : s.getReg .x2=LeafPrologue.caller
  output : s.getReg .x10=LeafHash.result
  route : s.getReg .x11=if r then 1#64 else 0#64
  layerId : s.getReg .x12=.ofNat 64 k.val
  leaf : s.getReg .x13=.ofNat 64 lf
  treeId : s.getReg .x14=.ofNat 64 tree
  selection : s.getReg .x15=sel
  privateMode : s.getReg .x17=0#64

structure Before (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word) extends LeafBegin.Inputs s r k where
  leaf : s.getReg .x13=.ofNat 64 lf
  treeId : s.getReg .x14=.ofNat 64 tree
  selection : s.getReg .x15=sel
  privateMode : s.getReg .x17=0#64
  output : s.getReg .x6=LeafHash.result
  factor : s.getReg .x7=22193#64
  header : s.getReg .x8=.ofNat 64 (256*k.val+4096*lf)

-- This bound also suffices for all 318 mixed-top leaves and every 1024-leaf lower tree.
private theorem packed (k:Fin 4) (lf:Nat) (small:lf<2^20) :
    (((BitVec.ofNat 64 lf<<<32)>>>20)+(BitVec.ofNat 64 k.val<<<8))=BitVec.ofNat 64 (256*k.val+4096*lf):=by
  apply BitVec.eq_of_toNat_eq
  have sm:=k.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem enter (s:MachineState) (pc:s.pc=0x2298#64) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s r k lf tree sel) (small:lf<2^20)
    (rom:(s.getWord32 (LeafPrologue.lenSlot r k)).toNat=(params r k.val).len) :
    let t:=LeafPrologue.lengthState s
    Steps signImage s 34 34 t ∧ t.pc=0x2320#64 ∧ Before t r k lf tree sel ∧ t.getReg .x1=s.getReg .x1 :=by
  obtain ⟨step,branch,stack,ptr⟩:=LeafPrologue.call s pc env.stack r k env.route env.layerId
  have len:=LeafPrologue.read_length s r k env.stack rom ptr
  let v:=b2298 s
  let u:=b22c8 v
  have q:u.getReg .x8=s.getReg .x12<<<8:=rfl
  have site:u.getReg .x13=BitVec.ofNat 64 lf:=env.leaf
  have h8:(LeafPrologue.lengthState s).getReg .x8=.ofNat 64 (256*k.val+4096*lf):=by
    change (((u.getReg .x13<<<32)>>>20)+u.getReg .x8)=_
    rw [q,site,env.layerId,packed _ _ small]
  exact ⟨step,branch,⟨⟨stack,env.route,env.layerId,len⟩,env.leaf,env.treeId,env.selection,env.privateMode,env.output,rfl,h8⟩,rfl⟩

#check enter
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
