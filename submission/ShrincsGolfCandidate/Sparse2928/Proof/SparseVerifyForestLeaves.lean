import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
abbrev result : Word := 0xffeae8
def rowStart := pin pinned .x19 result
shrincs_block take := pathRun {} Images.verifyImage 0x1908 16 0x18c8 rowStart

def rowPack (n : Word) :=
  pin (pin (pin (pin (pin (pin pinned .x22 0xffe888) .x10 n) .x5 0) .x14 0) .x11 0xffe7f0) .x12 0xffe860
shrincs_block unary := pathRun {} Images.verifyImage 0 66 0x1908 (rowPack 1)
shrincs_block binary := pathRun {} Images.verifyImage 0 66 0x1908 (rowPack 2)

def count (hasChild : Bool) : Word := if hasChild then 2 else 1
def part (hasChild : Bool) : Result := if hasChild then binary.res else unary.res

structure Start (s : MachineState) (hasChild : Bool) : Prop where
  pc : s.pc=0x18c8
  stack : s.getReg .x2=sp
  output : s.getReg .x19=result
  endBuf : s.getReg .x22=0xffe888
  flag : ((s.getReg .x30)!=0)=hasChild

theorem toCopy (s : MachineState) (hasChild : Bool) (h : Start s hasChild) :
    let t:=take.res.toState s
    Steps Images.verifyImage s 16 16 t ∧ (rowPack (count hasChild)).toState t 0x1908=t := by
  intro t
  have tr:=path_steps take trivial (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.output)
  have exactCount : t.getReg .x10=count hasChild := by
    change (if BitVec.ult 0 (s.getReg .x30) then (1:Word) else 0)+1=count hasChild
    by_cases z:s.getReg .x30=0
    · have f : hasChild=false := by rw [←h.flag,z];rfl
      rw [z,f];rfl
    · have f : hasChild=true := by rw [←h.flag];simp;exact z
      have pos : BitVec.ult 0 (s.getReg .x30)=true := by
        apply decide_eq_true; change 0<(s.getReg .x30).toNat
        have ne : (s.getReg .x30).toNat≠0 := by intro e;apply z;apply BitVec.eq_of_toNat_eq;exact e
        omega
      rw [pos,f];rfl
  exact ⟨tr,pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry
    (init_entry t rfl) (show t.getReg .x2=sp from rfl)) (show t.getReg .x22=0xffe888 from h.endBuf)) exactCount)
      (show t.getReg .x5=0 from rfl)) (show t.getReg .x14=0 from rfl)) (show t.getReg .x11=0xffe7f0 from rfl))
      (show t.getReg .x12=0xffe860 from rfl)⟩

def ready (hasChild : Bool) (s : MachineState) : MachineState :=
  (part hasChild).toState (take.res.toState s)

theorem toHash (s : MachineState) (hasChild : Bool) (h : Start s hasChild) :
    let t:=ready hasChild s
    ∃ k, Steps Images.verifyImage s k k t ∧ k≤75 ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=0 ∧
      t.getReg .x10=BitVec.ofNat 64 src ∧ t.getReg .x11=64 ∧ t.getReg .x12=BitVec.ofNat 64 dst := by
  intro t
  obtain ⟨one,entered⟩:=toCopy s hasChild h
  cases hasChild with
  | false =>
    have two:=path_steps unary trivial entered
    exact ⟨_,one.trans two,by decide,path_ecall unary trivial rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    have two:=path_steps binary trivial entered
    exact ⟨_,one.trans two,by decide,path_ecall binary trivial rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestLeaves
