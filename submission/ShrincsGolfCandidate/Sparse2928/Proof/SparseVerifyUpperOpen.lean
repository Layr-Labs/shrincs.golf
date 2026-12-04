import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperWalk
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireStep
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperOpen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyWotsDigitStep VerifyUpperBlocks
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

shrincs_block address := symRunAux {} (Images.verifyCode.drop 858) 0x1d68 2 SymState.init
def readDigit (s : MachineState) := (s.setReg .x28 ((s.getWord32 (s.getReg .x10)).signExtend 64)).setPC (s.pc+4)
theorem read_steps (s : MachineState) (pc:s.pc=0x1d70) (ok:accessValid (s.getReg .x10) 4=true) :
    Steps Images.verifyImage s 1 1 (readDigit s) := by
  have get:fetch Images.verifyImage s=some (.base (.LW .x28 .x10 0)) := by unfold fetch;rw [pc];rfl
  apply Steps.step get _ (Steps.refl _)
  change (if memoryArgumentsValid s (.LW .x28 .x10 0) then _ else _) = _
  have ready:memoryArgumentsValid s (.LW .x28 .x10 0)=true := by change accessValid (s.getReg .x10+0) 4=true;simpa using ok
  rw [ready]
  change some ((s.setReg .x28 ((s.getWord32 (s.getReg .x10+0)).signExtend 64)).setPC (s.pc+4))=_
  exact congrArg (fun a : Word => some ((s.setReg .x28 ((s.getWord32 a).signExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)

def nodePin := pin (pin SymState.init .x2 sp) .x16 0xffe878
shrincs_block node := symRunAux {} (Images.verifyCode.drop 861) 0x1d74 13 nodePin
shrincs_block setHead := symRunAux {} (Images.verifyCode.drop 874) 0x1da8 5 SymState.init
def nodeOffset (j : Nat) := W (24*j)
def digitAfter (s:MachineState) := readDigit (address.res.toState s)

theorem addr (s : MachineState) (j : Fin 22) (reg:s.getReg .x14=W j.val) (buf:s.getReg .x20=0xffea88) :
    (address.res.toState s).getReg .x10=VerifyWotsBodies.slot j.val := by
  change s.getReg .x20+(s.getReg .x14<<<2#64)=_
  rw [reg,buf]
  exact (by decide +kernel : ∀ j:Fin 22,0xffea88#64+(W j.val<<<2#64)=VerifyWotsBodies.slot j.val) j

theorem digit (s : MachineState) (j : Fin 22) (v : Fin 71) (pc:s.pc=0x1d68) (reg:s.getReg .x14=W j.val)
    (buf:s.getReg .x20=0xffea88) (mem:VerifyDecodeReadback.read32 s.mem (VerifyWotsBodies.slot j.val)=(W v.val).truncate 32) :
    Steps Images.verifyImage s 3 3 (digitAfter s) ∧ (digitAfter s).getReg .x28=W v.val ∧
    (digitAfter s).mem=s.mem ∧ (∀ r:Reg, r∉[Reg.x10,.x28] → (digitAfter s).getReg r=s.getReg r) := by
  have addressRun:=block_steps address (codeAt_drop Images.verifyImage 0x1d68 858 rfl (by decide)) trivial (init_entry s pc)
  have a:=addr s j reg buf
  have ok : accessValid (VerifyWotsBodies.slot j.val) 4=true := VerifyWotsBodies.validSlot ⟨j.val,by omega⟩
  refine ⟨addressRun.trans (read_steps _ rfl (a ▸ ok)),?_,rfl,?_⟩
  · change ((address.res.toState s).getWord32 ((address.res.toState s).getReg .x10)).signExtend 64=_
    rw [a];change (VerifyDecodeReadback.read32 s.mem _).signExtend 64=_
    rw [mem]
    exact (by decide +kernel : ∀ c:Fin 71,((W c.val).truncate 32).signExtend 64=W c.val) v
  · intro r h;cases r <;> first | rfl | contradiction

theorem node_steps (s : MachineState) (j:Fin 22) (base: Fin 180)
    (baseR:s.getReg .x19=VerifyWirePayload.slot base) (jr:s.getReg .x14=W j.val)
    (stack:s.getReg .x2=sp) (zeros:s.getReg .x16=0xffe878) (pc:s.pc=0x1d74) :
    Steps Images.verifyImage s 13 13 (node.res.toState s) := by
  apply block_steps node (codeAt_drop Images.verifyImage 0x1d74 861 rfl (by decide)) _ (pin_entry (pin_entry (init_entry s pc) stack) zeros)
  simp only [Result.obligs,node.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,baseR,jr]
  clear s baseR jr stack zeros pc
  revert j base;decide +kernel

theorem off (s : MachineState) (j:Fin 22) (jr:s.getReg .x14=W j.val) : (node.res.toState s).getReg .x7=nodeOffset j.val := by
  change (s.getReg .x14<<<5#64)-(s.getReg .x14<<<3#64)=_
  rw [jr];exact (by decide +kernel : ∀ j:Fin 22,(W j.val<<<5#64)-(W j.val<<<3#64)=nodeOffset j.val) j

theorem source (s : MachineState) (a : Fin 180) (j:Fin 22) (jr:s.getReg .x14=W j.val)
    (ptr:s.getReg .x19+nodeOffset j.val=VerifyWirePayload.slot a) (x : Node129)
    (nodeData:s.getMem (VerifyWirePayload.slot a)=x.1 ∧ s.getMem (VerifyWirePayload.slot a+8)=x.2.1 ∧
      s.getMem (VerifyWirePayload.slot a+16)=topBit64 x.2.2) :
    let t:=node.res.toState s
    t.getReg .x10=x.1 ∧ t.getReg .x11=x.2.1 ∧ t.getReg .x12=topBit64 x.2.2 := by
  intro t
  have val:(s.getReg .x14<<<5#64)-(s.getReg .x14<<<3#64)=nodeOffset j.val := off s j jr
  change s.getMem (s.getReg .x19+((s.getReg .x14<<<5#64)-(s.getReg .x14<<<3#64)))=_ ∧
    s.getMem ((s.getReg .x19+((s.getReg .x14<<<5#64)-(s.getReg .x14<<<3#64)))+8)=_ ∧
    s.getMem ((s.getReg .x19+((s.getReg .x14<<<5#64)-(s.getReg .x14<<<3#64)))+16)=_
  rwa [val,ptr]

theorem afterNode_pc (s : MachineState) : (node.res.toState s).pc =
    (if s.getReg .x28=0 then 0x1d50 else 0x1da8) := by
  have eq:node.res.pc = E.ite .eq (.reg .x28) (.c 0) (.c 0x1d50) (.c 0x1da8) := rfl
  change node.res.pc.eval s=_
  rw [eq];simp [E.eval,CmpOp.eval]

theorem node_zeros (s:MachineState) :
    let t:=node.res.toState s
    t.getMem 0xffe860=s.getReg .x9 ∧ t.getMem 0xffe878=0 ∧
      t.getMem 0xffe880=0 ∧ t.getMem 0xffe888=0 ∧ t.getMem 0xffe890=0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperOpen
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperOpen.node_steps
