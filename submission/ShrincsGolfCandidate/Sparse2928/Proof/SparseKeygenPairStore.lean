import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenPairHash
namespace ShrincsGolfCandidate.Sparse2928.KeygenPairStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenPairHash
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

shrincs_block loadResult := pathRun {} Images.keygenImage 0x1658 2 0x1650 (pin SymState.init .x24 0xfffce8)
shrincs_block write := symRunAux {} (Images.keygenCode.drop 406) 0x1658 7 SymState.init
def kept : Reg→Bool
  | .x8 | .x9 | .x10 | .x11 | .x18 => false
  | _=> true
def next (n k : Nat) : Word := if n=k then 0x1674 else 0x15ec
private def addr (k : Word) : Addr := ⟨some (.reg .x9),k⟩
private theorem locations (i : Fin 128) (k : Fin 3) :
    target i.val+(BitVec.ofNat 64 (8*k.val)-16)=lane i.val k.val := by revert i k;decide +kernel
private theorem valid (i : Fin 128) :
    accessValid (target i.val+0) 8=true ∧ accessValid (target i.val+(-8)) 8=true ∧ accessValid (target i.val+(-16)) 8=true := by
  revert i;decide +kernel
private theorem adv_src (i : Fin 128) : source i.val+48=source (i.val+1) := by revert i;decide +kernel
private theorem adv_dst (i : Fin 128) : target i.val+24=target (i.val+1) := by revert i;decide +kernel
private theorem adv_tag (i : Fin 128) (l : Fin 8) : tag i.val l.val+65536=tag (i.val+1) l.val := by
  revert i l;decide +kernel
private theorem go (i : Fin 128) (n : Fin 129) :
    (if !(source (i.val+1)==source n.val) then (0x15ec:Word) else 0x1674)=next (i.val+1) n.val := by
  unfold next;by_cases h:i.val+1=n.val
  · simp [h]
  · have ne : source (i.val+1)≠source n.val := by
      intro eq;have a:=congrArg BitVec.toNat eq;unfold source at a
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 0xff9d00+48*(i.val+1)<2^64 by omega),Nat.mod_eq_of_lt (show 0xff9d00+48*n.val<2^64 by omega)] at a;omega
    simp [h,ne]

structure Input (s : MachineState) (i n l : Nat) (root : Node) : Prop where
  pc : s.pc=0x1650
  buf : s.getReg .x24=0xfffce8
  src : s.getReg .x8=source i
  dst : s.getReg .x9=target i
  stop : s.getReg .x31=source n
  stride : s.getReg .x7=65536
  head : s.getReg .x18=tag i l
  lo : s.getMem 0xfffce8=root.1
  hi : s.getMem 0xfffcf0=root.2
structure Output (s t : MachineState) (j n l : Nat) (root : Node) : Prop where
  pc : t.pc=next (j+1) n
  source : t.getReg .x8=KeygenPairHash.source (j+1)
  target : t.getReg .x9=KeygenPairHash.target (j+1)
  head : t.getReg .x18=tag (j+1) l
  words (k : Fin 3) : t.getMem (lane j k.val)=which root k
  regs (r) : kept r=true→t.getReg r=s.getReg r
  mem (a : Word) : (∀ k : Fin 3,a≠lane j k.val) → t.getMem a=s.getMem a

private theorem copied (s : MachineState) (k : Fin 3) :
   (write.res.toState s).getMem ((addr (BitVec.ofNat 64 (8*k.val)-16)).eval s)=
    (if k.val=0 then s.getReg .x10 else if k.val=1 then s.getReg .x11 else 0) := by
  fin_cases k
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr (-16)) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr (-8)) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=addr 0) rfl trivial

theorem run (s : MachineState) (j : Fin 128) (n : Fin 129) (l : Fin 8) (root : Node)
    (h : Input s j.val n.val l.val root) : ∃ t,Steps Images.keygenImage s 9 9 t ∧ Output s t j.val n.val l.val root := by
  let u:=loadResult.res.toState s
  have once:=path_steps loadResult (s:=s) trivial (pin_entry (init_entry s h.pc) h.buf)
  have dto : u.getReg .x9=target j.val:=h.dst
  have val : write.res.obligs u := by
    simp only [Result.obligs,write.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dto];exact valid j
  have path:=block_steps write (codeAt_drop Images.keygenImage 0x1658 406 rfl (by decide)) val (init_entry u (by rfl))
  let t:=write.res.toState u
  have at' (k : Fin 3) : (addr (BitVec.ofNat 64 (8*k.val)-16)).eval u=lane j.val k.val :=
    (congrArg (fun x : Word=>x+(BitVec.ofNat 64 (8*k.val)-16)) dto).trans (locations j k)
  refine ⟨t,once.trans path,?_,?_,?_,?_,?_,?_,?_⟩
  · change (if !(s.getReg .x8+48==s.getReg .x31) then (0x15ec:Word) else 0x1674)=_
    rw [h.src,adv_src,h.stop];exact go j n
  · change s.getReg .x8+48=_;rw [h.src,adv_src]
  · change s.getReg .x9+24=_;rw [h.dst,adv_dst]
  · change s.getReg .x18+s.getReg .x7=_;rw [h.head,h.stride,adv_tag]
  · intro k
    have a:=copied u k
    apply (congrArg t.getMem (at' k).symm).trans (a.trans ?_)
    unfold which;split <;> first | exact h.lo | (split <;> first | exact h.hi | rfl)
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.buf.symm | rfl
  · intro a no
    apply Result.toState_getMem_frame
    intro z hz
    simp only [write.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (at' 2)▸no 2
    · exact (at' 1)▸no 1
    · exact (at' 0)▸no 0
end ShrincsGolfCandidate.Sparse2928.KeygenPairStore
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenPairStore.run
