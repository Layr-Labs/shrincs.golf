import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.Sparse2928.Proof.SparseFrames
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

abbrev sp : Word := 0xff7960
abbrev src : Nat := 0xffdc98
abbrev dst : Nat := 0xffde58
def layout := pin (pin SymState.init .x2 sp) .x24 (BitVec.ofNat 64 src)
shrincs_block call := pathRun {} Images.signImage 0 14 0x22c8 layout

private theorem entered (s : MachineState) (pc : s.pc=0x22c8) (stack : s.getReg .x2=sp)
    (buffer : s.getReg .x24=BitVec.ofNat 64 src) : layout.toState s 0x22c8=s :=
  pin_entry (pin_entry (init_entry s pc) stack) buffer

private theorem hash_eq (s : MachineState) {n:Nat} (layer index : Nat) (tree : Word) (ends : Fin n → Node129)
    (a : s.getReg .x10=BitVec.ofNat 64 src) (n : s.getReg .x11=384)
    (words : ∀ i : Fin 48, s.getMem (BitVec.ofNat 64 (src+8*i.val))=Frames.leafWords layer index tree ends i) :
    hashInput s=Frames.leafRequest layer index tree ends := by
  rw [hashInput_words s src 5 a n (by decide) (by decide)]
  unfold Frames.leafRequest packWords
  refine congrArg (fun sum => (⟨5,BitVec.ofNat 3072 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat*2^(64*i.val)) (words i)

theorem packet (s : MachineState) {n:Nat} (layer index : Nat) (addr:Word) (ends : Fin n → Node129)
    (pc : s.pc=0x22c8) (stack : s.getReg .x2=sp)
    (buf : s.getReg .x24=BitVec.ofNat 64 src) (tree : s.getReg .x19=addr)
    (len : s.getMem 0xff79c0=384#64)
    (first : (s.getMem 0xff79c8+s.getReg .x14)+s.getReg .x10 =
      Frames.header (Frames.base 0 1 layer index 0 0) (wotsTopMask ends))
    (payload : ∀ i : Fin 48, 2 ≤ i.val → s.getMem (BitVec.ofNat 64 (src+8*i.val))=Frames.leafWords layer index addr ends i) :
    let t:=call.res.toState s
    Steps Images.signImage s call.res.steps call.res.cycles t ∧
    fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=0 ∧
    hashArgumentsValid t=true ∧ hashInput t=Frames.leafRequest layer index addr ends ∧
    t.getReg .x12=BitVec.ofNat 64 dst := by
  intro t
  have run:=path_steps call (s:=s) trivial (entered s pc stack buf)
  have size : t.getReg .x11=384 := len
  have inbuf : t.getReg .x10=BitVec.ofNat 64 src := rfl
  have outbuf : t.getReg .x12=BitVec.ofNat 64 dst := rfl
  refine ⟨run,path_ecall call trivial rfl,rfl,?_,hash_eq t layer index addr ends inbuf size ?_,outbuf⟩
  · unfold hashArgumentsValid
    rw [size,inbuf,outbuf];decide
  · intro i
    by_cases h0 : i.val=0
    · have eq : i=0:=Fin.ext h0
      subst i;exact first
    by_cases h1 : i.val=1
    · have eq : i=1:=Fin.ext h1
      subst i;exact tree
    have two : 2 ≤ i.val:=by omega
    have small : src+8*i.val<2^64 := by have h:=i.isLt;unfold src;omega
    have above : 0xffdca8 ≤ (BitVec.ofNat 64 (src+8*i.val)).toNat := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];unfold src;omega
    exact (result_frame_const_above call.res s 0xffdca8 _ above (by decide +kernel)).trans (payload i two)

end ShrincsGolfCandidate.Sparse2928.SignHtLeaf
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeaf.packet
