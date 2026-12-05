import ShrincsGolfCandidate.Bgs4.CarryMachine.GateBits
import ShrincsGolfCandidate.Bgs4.CarryMachine.GateData
import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.CarryRestore
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeDefs

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.WeakGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook HMsgCarry
open Machine.Rv Machine.Base
open CarryMachine.Images CarryMachine.GateData CarryMachine.GateBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev PC (i : Nat) : Word := 0x24b8#64 + BitVec.ofNat 64 (4*i)
theorem codeAt : CodeAt verifyImage (PC 0) weakCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def block (i n : Nat) : List (BitVec 32) := (weakCode.drop i).take n
shrincs_block zeroSym := symRun {} (block 0 3) 0x1000#64 7
shrincs_block restoreSym := symRun {} (block 3 28) 0x1000#64 32

def zeroState (s : MachineState) : MachineState :=
  zeroSym.res.st.toState s (zeroSym.res.pc.eval s+(PC 0-0x1000#64))
def restoreState (s : MachineState) : MachineState :=
  restoreSym.res.st.toState s (restoreSym.res.pc.eval s+(PC 3-0x1000#64))

def memWord (s : MachineState) (ans : BitVec 256) (n : Node) (a : Word) : Word :=
  if a = 0x4688#64 then nodeLo1 (CarryRestore.node n (answerByte ans))
  else if a = ADDR_DIG+8#64 then hMsgW1 (setByte ans 0)
  else if a = ADDR_DIG then hMsgW0 (setByte ans 0) else s.getMem a

theorem prefix_spec (ans : BitVec 256) (n : Node) (s : MachineState)
    (hpc : s.pc = PC 0) (hz : s.getHalfword 2970#64 = 0#16)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG+8#64) = hMsgW1 ans) (hn : s.getMem 0x4688#64 = nodeLo1 n) :
    ∃ t, Steps verifyImage s 32 32 t ∧ t.pc = Machine.AutoLayout.VR_PC_bgs_check_hmsg ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s t ∧ (∀ a, t.getMem a = memWord s ans n a) := by
  have hz' : s.getHalfword 2970#64 = 0#16 := hz
  have h0 := symRun_reloc zeroSym (show allPcIndep (block 0 3) = true from rfl)
    (CodeAt.sub codeAt 0 3 (by decide)) s hpc (by
      simp only [Result.obligs,zeroSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval])
  set u := zeroState s
  have hpu : u.pc = PC 3 := by
    simp only [u,zeroState,SymState.toState_pc,zeroSym.res,E.eval,BinOp.eval,CmpOp.eval]
    change (if bne ((s.getHalfword 2970#64).zeroExtend 64) 0#64 then 4228#64 else 4108#64)+(PC 0-0x1000#64)=PC 3
    rw [hz]; decide
  have hmu : ∀ a, u.getMem a = s.getMem a :=
    SymState.memEq_of_nil (show zeroSym.res.st.mem=[] from rfl) s _
  have hru : RegsPreserved [.x5,.x6,.x7,.x28] s u :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7,.x28] zeroSym.res.st.regs=true from rfl) s _
  have h1 := symRun_reloc restoreSym (show allPcIndep (block 3 28) = true from rfl)
    (CodeAt.sub codeAt 3 28 (by decide)) u hpu (by
      simp only [Result.obligs,restoreSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval])
  set v := restoreState u
  have hpv : v.pc = PC 31 := by change 0x1070#64+(PC 3-0x1000#64)=PC 31; decide
  have hrv : RegsPreserved [.x5,.x6,.x7,.x28] u v :=
    SymState.regsPreserved (show regFilePreserved [.x5,.x6,.x7,.x28] restoreSym.res.st.regs=true from rfl) u _
  have hmv : ∀ a, v.getMem a = memWord s ans n a := by
    intro a
    simp only [v,restoreState,SymState.toState_getMem,restoreSym.res,memEval,Addr.eval,E.eval,BinOp.eval,hmu]
    change (if a = 0x4688#64 then
      ((s.getMem 0x4688#64 &&& ~~~(65535#64 <<< (41 : Nat))) |||
        ((((s.getMem 0x1248#64 >>> (51 : Nat)) <<< (3 : Nat)) |||
          ((s.getMem 0x1240#64 >>> (24 : Nat)) &&& 7#64)) <<< (41 : Nat)))
      else if a = 0x1248#64 then (s.getMem 0x1248#64 <<< (13 : Nat)) >>> (13 : Nat)
      else if a = 0x1240#64 then s.getMem 0x1240#64 &&& ~~~(7#64 <<< (24 : Nat))
      else s.getMem a) = _
    rw [show s.getMem 0x1248#64 = hMsgW1 ans from hm1,
      show s.getMem 0x1240#64 = hMsgW0 ans from hm0,
      hn,answer_word,← CarryRestore.node_lo1,← word1_clear,← word0_clear]
    rfl
  have hf : fetch verifyImage v = some (.base (.JAL .x0 0x1ff528#21)) := by
    rw [CodeAt.fetch_at codeAt 31 0xd28ff06f#32 rfl v hpv]; rfl
  have hj : Steps verifyImage v 1 1 (v.setPC Machine.AutoLayout.VR_PC_bgs_check_hmsg) := by
    have hh := Machine.BuildTree.Steps.of_j0 hf
    rwa [hpv,show PC 31+signExtend21 0x1ff528#21=Machine.AutoLayout.VR_PC_bgs_check_hmsg by decide] at hh
  exact ⟨_,Steps.of_eq (h0.trans (h1.trans hj)) rfl rfl,rfl,(fun r hr => (hrv r hr).trans (hru r hr)),hmv⟩

end ShrincsGolfCandidate.Bgs4.CarryMachine.WeakGate
