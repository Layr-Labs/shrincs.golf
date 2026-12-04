import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardPair
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardHash
namespace ShrincsGolfCandidate.Sparse2928.SignGuardPairStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignGuardPair
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

shrincs_block loadResult := pathRun {} Images.signImage 0x1f04 5 0x1ef0 (pin SymState.init .x2 sp)
shrincs_block write := symRunAux {} (Images.signCode.drop 961) 0x1f04 7 SymState.init
def kept : Reg→Bool
  | .x6 | .x7 | .x10 | .x11 | .x12 | .x17 => false
  | _=> true
def next (n k : Nat) : Word := if n=k then 0x1f20 else 0x1e8c
private def addr (k : Word) : Addr := ⟨some (.reg .x6),k⟩
private theorem locations (i : Fin 8) (k : Fin 3) :
    target i.val+(BitVec.ofNat 64 (8*k.val)-16)=lane i.val k.val := by revert i k;decide +kernel
private theorem valid (i : Fin 8) :
    accessValid (target i.val+0) 8=true ∧ accessValid (target i.val+(-8)) 8=true ∧ accessValid (target i.val+(-16)) 8=true := by
  revert i;decide +kernel
private theorem adv_src (i : Fin 8) : source i.val+48=source (i.val+1) := by revert i;decide +kernel
private theorem adv_dst (i : Fin 8) : target i.val+24=target (i.val+1) := by revert i;decide +kernel
private theorem adv_tag (r i l : Nat) : VerifyForestPairs.raw 5 r i l+65536=VerifyForestPairs.raw 5 r (i+1) l := by
  unfold VerifyForestPairs.raw;change BitVec.ofNat 64 _+BitVec.ofNat 64 65536=_
  rw [←BitVec.ofNat_add];congr 1 <;> omega
private theorem go (i : Fin 8) (n : Fin 9) :
    (if !(target (i.val+1)==target n.val) then (0x1e8c:Word) else 0x1f20)=next (i.val+1) n.val := by
  unfold next;by_cases h:i.val+1=n.val
  · simp [h]
  · have ne : target (i.val+1)≠target n.val := by
      intro eq;have a:=congrArg BitVec.toNat eq;unfold target at a
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 0xffab28+24*(i.val+1)<2^64 by omega),Nat.mod_eq_of_lt (show 0xffab28+24*n.val<2^64 by omega)] at a;omega
    simp [h,ne]

def mask (row level : Nat) : Word := if row=0 ∧ level=0 then 0 else -1
def select (row level : Nat) (y : BitVec 256) : Node129 :=
  if row=0 ∧ level=0 then Frames.asWide (loNode y) else loNode129 y

structure Input (s : MachineState) (j n row l : Nat) (reply : BitVec 256) : Prop where
  pc : s.pc=0x1ef0
  stack : s.getReg .x2=sp
  src : s.getReg .x17=source j
  dst : s.getReg .x6=target j
  stop : s.getReg .x15=target n
  stride : s.getReg .x30=65536
  head : s.getReg .x7=VerifyForestPairs.raw 5 row j l
  mask : s.getReg .x16=SignGuardPairStore.mask row l
  data (k : Fin 3) : s.getMem (BitVec.ofNat 64 (SignGuardPair.dst+8*k.val))=reply.extractLsb' (64*k.val) 64
structure Output (s t : MachineState) (j n row l : Nat) (root : Node129) : Prop where
  pc : t.pc=next (j+1) n
  source : t.getReg .x17=SignGuardPair.source (j+1)
  target : t.getReg .x6=SignGuardPair.target (j+1)
  head : t.getReg .x7=VerifyForestPairs.raw 5 row (j+1) l
  words (k : Fin 3) : t.getMem (lane j k.val)=which root k
  regs (r) : kept r=true → t.getReg r=s.getReg r
  mem (a : Word) : (∀ k : Fin 3,a≠lane j k.val) → t.getMem a=s.getMem a

private theorem projected (row l : Nat) (y : BitVec 256) :
    ((y.extractLsb' 128 64 &&& mask row l) &&& 1)=topBit64 (select row l y).2.2 := by
  unfold mask select;split
  · change (y.extractLsb' 128 64 &&& 0#64 &&& 1) = 0#64
    rw [BitVec.and_zero,BitVec.zero_and]
  · rw [show (-1 : Word)=BitVec.allOnes 64 from rfl,BitVec.and_allOnes]
    exact SignGuardClimb.word_top y
private theorem copied (s : MachineState) (k : Fin 3) :
   (write.res.toState s).getMem ((addr (BitVec.ofNat 64 (8*k.val)-16)).eval s)=
    (if k.val=0 then s.getReg .x11 else if k.val=1 then s.getReg .x12 else s.getReg .x10) := by
  fin_cases k
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr (-16)) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr (-8)) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr 0) rfl trivial

theorem run (s : MachineState) (j : Fin 8) (n : Fin 9) (row : Fin 11) (l : Fin 4) (reply : BitVec 256)
    (h : Input s j.val n.val row.val l.val reply) : ∃ t,Steps Images.signImage s 12 12 t ∧ Output s t j.val n.val row.val l.val (select row.val l.val reply) := by
  let u:=loadResult.res.toState s
  have once:=path_steps loadResult (s:=s) trivial (pin_entry (init_entry s h.pc) h.stack)
  have dto : u.getReg .x6=target j.val:=h.dst
  have val : write.res.obligs u := by
    simp only [Result.obligs,write.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dto];exact valid j
  have path:=block_steps write (codeAt_drop Images.signImage 0x1f04 961 rfl (by decide)) val (init_entry u (by rfl))
  let t:=write.res.toState u
  have at' (k : Fin 3) : (addr (BitVec.ofNat 64 (8*k.val)-16)).eval u=lane j.val k.val :=
    (congrArg (fun x : Word=>x+(BitVec.ofNat 64 (8*k.val)-16)) dto).trans (locations j k)
  refine ⟨t,once.trans path,?_,?_,?_,?_,?_,?_,?_⟩
  · change (if !(s.getReg .x6+24==s.getReg .x15) then (0x1e8c:Word) else 0x1f20)=_
    rw [h.dst,adv_dst,h.stop];exact go j n
  · change s.getReg .x17+48=_;rw [h.src,adv_src]
  · change s.getReg .x6+24=_;rw [h.dst,adv_dst]
  · change s.getReg .x7+s.getReg .x30=_;rw [h.head,h.stride,adv_tag]
  · intro k
    have a:=copied u k
    apply (congrArg t.getMem (at' k).symm).trans (a.trans ?_)
    have lo : u.getReg .x11=reply.extractLsb' 0 64:=h.data 0
    have hi : u.getReg .x12=reply.extractLsb' 64 64:=h.data 1
    have top : u.getReg .x10=topBit64 (select row.val l.val reply).2.2 := by
      change ((s.getMem 0xffaaf8 &&& s.getReg .x16) &&& 1)=_
      rw [show s.getMem 0xffaaf8=reply.extractLsb' 128 64 from h.data 2,h.mask,projected]
    fin_cases k
    · change u.getReg .x11=(select row.val l.val reply).1
      unfold select;split <;> exact lo
    · change u.getReg .x12=(select row.val l.val reply).2.1
      unfold select;split <;> exact hi
    · exact top
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | rfl
  · intro a no
    apply Result.toState_getMem_frame
    intro z hz
    simp only [write.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (at' 2)▸no 2
    · exact (at' 1)▸no 1
    · exact (at' 0)▸no 0
end ShrincsGolfCandidate.Sparse2928.SignGuardPairStore
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardPairStore.run
