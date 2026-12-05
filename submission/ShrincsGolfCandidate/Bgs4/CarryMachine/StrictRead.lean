import ShrincsGolfCandidate.Bgs4.CarryMachine.GateBits
import ShrincsGolfCandidate.Bgs4.CarryMachine.GateData
import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheMem

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook HMsgCarry
open Machine.Rv Machine.Base
open CarryMachine.Images CarryMachine.GateData CarryMachine.GateBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev PC (i : Nat) : Word := 0x3a20#64 + BitVec.ofNat 64 (4*i)
theorem codeAt : CodeAt signImage (PC 0) strictCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def block (i n : Nat) : List (BitVec 32) := (strictCode.drop i).take n
shrincs_block readSym := symRun {} (block 0 14) 0x1000#64 18

theorem readIndep : allPcIndep (block 0 14) = true := rfl
theorem readPres : regFilePreserved [.x5,.x6,.x7,.x28] readSym.res.st.regs = true := rfl

def readState (s : MachineState) : MachineState :=
  readSym.res.st.toState s (readSym.res.pc.eval s + (PC 0-0x1000#64))

def selectedAddr (ans : BitVec 256) : Word :=
  if ans.getLsbD 63 then 0x200028#64 else 0x200038#64

theorem selected_addr (ans : BitVec 256) :
    ((((hMsgW0 ans >>> (63 : Nat)) ^^^ 1#64) + 2#64) <<< (4 : Nat)) + 2097160#64 = selectedAddr ans := by
  rw [half_word]
  unfold selectedAddr
  cases ans.getLsbD 63 <;> rfl

theorem selected_valid (ans : BitVec 256) : accessValid (selectedAddr ans) 8 = true := by
  unfold selectedAddr
  cases ans.getLsbD 63 <;> decide

theorem selected_mem (cache : TopCache.Table) (ans : BitVec 256)
    (s : MachineState) (hc : Machine.CarryCache.CacheAt s cache) :
    s.getMem (selectedAddr ans) = nodeLo1 (TopCache.halves cache (!ans.getLsbD 63)) := by
  unfold selectedAddr TopCache.halves
  cases h : ans.getLsbD 63
  · exact (hc (8,1) (by constructor <;> decide)).2.2.1
  · exact (hc (8,0) (by constructor <;> decide)).2.2.1

theorem read_spec (cache : TopCache.Table) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = PC 0) (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG+8#64) = hMsgW1 ans) (hc : Machine.CarryCache.CacheAt s cache) :
    Steps signImage s 14 14 (readState s) ∧ (readState s).pc = PC 14 ∧
      (readState s).getReg .x6 = (selectedByte (TopCache.halves cache) ans).zeroExtend 64 ∧
      (readState s).getReg .x28 = (answerByte ans).zeroExtend 64 ∧
      (readState s).getReg .x7 = hMsgW1 ans ∧
      (readState s).getReg .x5 = ADDR_DIG ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s (readState s) ∧
      (∀ a, (readState s).getMem a = s.getMem a) := by
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hob : readSym.res.obligs s := by
    simp only [Result.obligs,readSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hm0']
    change accessValid (((((hMsgW0 ans >>> (63:Nat)) ^^^ 1#64)+2#64) <<< (4:Nat))+2097160#64) 8 = true
    rw [selected_addr]
    exact selected_valid ans
  have hs := symRun_reloc readSym readIndep (CodeAt.sub codeAt 0 14 (by decide)) s hpc hob
  refine ⟨hs,?_,?_,?_,?_,?_,SymState.regsPreserved readPres s _,
    SymState.memEq_of_nil (show readSym.res.st.mem = [] from rfl) s _⟩
  · change 0x1038#64+(PC 0-0x1000#64)=PC 14; decide
  · simp only [readState,SymState.toState_getReg,readSym.res,RegFile.get,E.eval,BinOp.eval,hm0']
    change (s.getMem (((((hMsgW0 ans >>> (63:Nat)) ^^^ 1#64)+2#64) <<< (4:Nat))+2097160#64) >>> (49:Nat)) &&& 255#64 = _
    rw [selected_addr,selected_mem cache ans s hc,node_word]
    rfl
  · simpa only [readState,SymState.toState_getReg,readSym.res,RegFile.get,E.eval,BinOp.eval,hm1',show (56#64).toNat % 64 = 56 by decide] using answer_word ans
  · simpa only [readState,SymState.toState_getReg,readSym.res,RegFile.get,E.eval,BinOp.eval] using hm1'

  · rfl

end ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
