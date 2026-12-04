import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowEntry
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 15000
set_option maxHeartbeats 550000

def pins (j : Nat):=pin (pin (pin SymState.init .x7 0xffffffff) .x24 (wn j)) .x25 0xffe810
shrincs_block pos0:=pathRun {} Images.verifyImage 0x1adc 10 0x1ab4 (pins 0)
shrincs_block pos1:=pathRun {} Images.verifyImage 0x1adc 10 0x1ab4 (pins 1)
shrincs_block pos2:=pathRun {} Images.verifyImage 0x1adc 10 0x1ab4 (pins 2)
shrincs_block pos3:=pathRun {} Images.verifyImage 0x1adc 10 0x1ab4 (pins 3)
def pos : Fin 4 → Result := ![pos0.res,pos1.res,pos2.res,pos3.res]
shrincs_block load3:=pathRun {} Images.verifyImage 0x1ae8 3 0x1adc SymState.init
def wp := pin pinned .x9 0xffe868
shrincs_block clear:=symRunAux {} (Images.verifyCode.drop 698) 0x1ae8 6 wp
shrincs_block warm:=symRunAux {} (Images.verifyCode.drop 704) 0x1b00 7 SymState.init

def loc (q : Word) : Word := ((q <<< 32) >>> 27) - ((q <<< 32) >>> 29)
theorem location (l : Fin 11) (j : Fin 4) : 0xffecc8 + loc (wn (baseSlot l.val)+wn j.val)=recordAddr l.val j.val := by
  revert l j;decide +kernel

structure Pointers (s : MachineState) (l : Fin 11) (j : Fin 4) : Prop where
  pc : s.pc=0x1ab4
  stack : s.getReg .x2=sp
  mask : s.getReg .x7=0xffffffff
  base : s.getReg .x8=0xffecc8
  zeroBuffer : s.getReg .x9=0xffe868
  offset : s.getReg .x13=wn (baseSlot l.val)
  slotNo : s.getReg .x24=wn j.val
  source : s.getReg .x25=0xffe810

theorem located (s : MachineState) (l : Fin 11) (j : Fin 4) (h : Pointers s l j) :
    let m:=(pos j).toState s
    Steps Images.verifyImage s 10 10 m ∧ m.pc=0x1adc ∧ m.getReg .x12=recordAddr l.val j.val ∧
      m.getReg .x6=(s.getWord32 (localDigit j.val)).signExtend 64 := by
  intro m
  have p:(pins j.val).toState s 0x1ab4=s:=pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.mask) h.slotNo) h.source
  have tr:Steps Images.verifyImage s 10 10 m := by
    fin_cases j
    · exact path_steps pos0 trivial p
    · exact path_steps pos1 trivial p
    · exact path_steps pos2 trivial p
    · exact path_steps pos3 trivial p
  have pointer : m.getReg .x12=s.getReg .x8+loc (s.getReg .x13+wn j.val) := by
    fin_cases j
    · change s.getReg .x8+loc (s.getReg .x13)=s.getReg .x8+loc (s.getReg .x13+0#64)
      rw [BitVec.add_zero]
    all_goals rfl
  refine ⟨tr,by fin_cases j <;> rfl,?_,by fin_cases j <;> rfl⟩
  rw [pointer,h.base,h.offset,location]

theorem words (s : MachineState) (l : Fin 11) (j : Fin 4) (pc:s.pc=0x1adc) (p:s.getReg .x12=recordAddr l.val j.val) :
    let t:=load3.res.toState s
    Steps Images.verifyImage s 3 3 t ∧ t.pc=0x1ae8 ∧ t.getReg .x11=s.getMem (recordAddr l.val j.val) ∧
      t.getReg .x10=s.getMem (recordAddr l.val j.val+8) ∧ t.getReg .x12=s.getMem (recordAddr l.val j.val+16) := by
  intro t
  have obl : load3.res.obligs s := by
    change accessValid (s.getReg .x12+16) 8=true ∧ accessValid (s.getReg .x12+8) 8=true ∧ accessValid (s.getReg .x12+0) 8=true
    rw [p]
    exact (by decide +kernel : ∀ l:Fin 11,∀ j:Fin 4,
      accessValid (recordAddr l.val j.val+16) 8=true ∧ accessValid (recordAddr l.val j.val+8) 8=true ∧ accessValid (recordAddr l.val j.val+0) 8=true) l j
  refine ⟨path_steps load3 obl (init_entry s pc),rfl,?_,?_,?_⟩
  · change s.getMem (s.getReg .x12)=_;rw [p]
  · change s.getMem (s.getReg .x12+8)=_;rw [p]
  · change s.getMem (s.getReg .x12+16)=_;rw [p]

end ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
