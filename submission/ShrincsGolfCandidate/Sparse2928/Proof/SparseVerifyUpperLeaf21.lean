import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperGather
import ShrincsGolfCandidate.V3.SignHtRefinement
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf21
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open VerifyUpperBlocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 45000

def start:=pin (pin (pin (pin (pin SymState.init .x10 0) .x11 0) .x14 0xffe600) .x12 0xffe870) .x23 21
shrincs_block loop := pathRun {} Images.verifyImage 0x1e4c 231 0x1e20 start
def slot (n k : Nat) : Word := BitVec.ofNat 64 (0xffe5f8+24*n+8*k)
def dest (n k : Nat) : Word := BitVec.ofNat 64 (0xffe868+16*n+8*k)
def acc (s : MachineState) : Nat→Word
  | 0=>0
  | n+1=>(s.getMem (slot n 2) <<< n) ||| acc s n

private theorem native_acc (s : MachineState) : (loop.res.toState s).getReg .x10=acc s 21 := by rfl

theorem acc_mask (s : MachineState) (ends : Fin 21→Node129) (bits : ∀ i : Fin 21,s.getMem (slot i.val 2)=topBit64 (ends i).2.2) :
    acc s 21=wotsTopMask ends := by
  have folded (n : Nat) (hn : n≤21) :
      acc s n=wotsTopMask (fun j : Fin n=>ends ⟨j.val,by omega⟩) := by
    induction n with
    | zero=>simp [acc,wotsTopMask]
    | succ n ih=>
      rw [acc,ih (by omega),bits ⟨n,by omega⟩,BitVec.or_comm]
      exact SignHtRefinement.wotsTopMask_snoc (fun j : Fin (n+1)=>ends ⟨j.val,by omega⟩) (by omega)
  exact folded 21 (by decide)

def held : Reg→Bool
  | .x10 | .x11 | .x12 | .x14 | .x15 | .x16 | .x17=>false
  | _=>true

structure Output (s t : MachineState) (ends : Fin 21→Node129) : Prop where
  pc : t.pc=0x1e4c
  mask : t.getReg .x10=wotsTopMask ends
  low (i : Fin 21) : t.getMem (dest i.val 0)=(ends i).1
  high (i : Fin 21) : t.getMem (dest i.val 1)=(ends i).2.1
  regs (r) : held r=true → t.getReg r=s.getReg r
  mem (a : Word) : a.toNat<0xffe868 ∨ 0xffe9b8≤a.toNat → t.getMem a=s.getMem a

private theorem copied0 (s : MachineState) (i : Fin 21) :
    (loop.res.toState s).getMem (dest i.val 0)=s.getMem (slot i.val 0) := by
  fin_cases i <;> rfl
private theorem copied1 (s : MachineState) (i : Fin 21) :
    (loop.res.toState s).getMem (dest i.val 1)=s.getMem (slot i.val 1) := by
  fin_cases i <;> rfl

theorem run (s : MachineState) (ends : Fin 21→Node129) (pc : s.pc=0x1e20) (mask : s.getReg .x10=0)
    (ix : s.getReg .x11=0) (src : s.getReg .x14=0xffe600) (dst : s.getReg .x12=0xffe870)
    (count : s.getReg .x23=21) (lo : ∀ i : Fin 21,s.getMem (slot i.val 0)=(ends i).1)
    (hi : ∀ i : Fin 21,s.getMem (slot i.val 1)=(ends i).2.1)
    (top : ∀ i : Fin 21,s.getMem (slot i.val 2)=topBit64 (ends i).2.2) :
    let t:=loop.res.toState s
    Steps Images.verifyImage s 231 231 t ∧ Output s t ends := by
  intro t
  refine ⟨path_steps loop trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) mask) ix) src) dst) count),rfl,
    (native_acc s).trans (acc_mask s ends top),fun i=>(copied0 s i).trans (lo i),fun i=>(copied1 s i).trans (hi i),?_,?_⟩
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact count.symm | rfl
  · intro a ha;exact result_frame_outside_constants loop.res s 0xffe868 0xffe9b8 a ha (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf21
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLeaf21.run
