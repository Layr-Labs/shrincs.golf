import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownPair
namespace ShrincsGolfCandidate.Sparse2928.SignCrownStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignCrownPair
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
shrincs_block loadResult:=pathRun {} Images.signImage 0x2030 3 0x2024 (pin (pin SymState.init .x2 sp) .x14 0xffc4c0)
shrincs_block stores:=symRunAux {} (Images.signCode.drop 1036) 0x2030 7 SymState.init
def kept (r:Reg):Bool:=r∉[Reg.x8,.x9,.x10,.x11,.x12,.x31]
def next (j n:Nat):Word:=if j=n then 0x204c else 0x1fbc
def ptr (j:Nat):Word:=BitVec.ofNat 64 (0xffc4d0+24*j)
private def loc (k:Fin 3):Addr:=⟨some (.reg .x12),BitVec.ofNat 64 (8*k.val)-56⟩
private theorem locations (j:Fin 32) (k:Fin 3):ptr j.val+(BitVec.ofNat 64 (8*k.val)-56)=lane j.val k.val:=by revert j k;decide +kernel
private theorem addrs (j:Fin 32):accessValid (ptr j.val+(-40)) 8=true ∧ accessValid (ptr j.val+(-48)) 8=true ∧ accessValid (ptr j.val+(-56)) 8=true:=by revert j;decide +kernel
private theorem pval (j:Fin 32):(0xffc4c0:Word)+target j.val=ptr j.val:=by revert j;decide +kernel
private theorem inc (j:Fin 32):source j.val+48=source (j.val+1) ∧ target j.val+24=target (j.val+1):=by revert j;decide +kernel
private theorem advance (i l:Nat):VerifyForestPairs.raw 6 0 i l+65536=VerifyForestPairs.raw 6 0 (i+1) l:=by
  unfold VerifyForestPairs.raw;change BitVec.ofNat 64 _+BitVec.ofNat 64 65536=_
  rw [←BitVec.ofNat_add];congr 1 <;> omega
private theorem jump (j:Fin 32) (n:Fin 33):
    (if !(target (j.val+1)==target n.val) then (0x1fbc:Word) else 0x204c)=next (j.val+1) n.val:=by revert j n;decide +kernel
private theorem copied (s:MachineState) (k:Fin 3):
    (stores.res.toState s).getMem ((loc k).eval s)=(if k.val=0 then s.getReg .x10 else if k.val=1 then s.getReg .x11 else 0):=by
  fin_cases k
  · exact Result.toState_getMem_of_read stores.res s (cfg:={}) (k:=loc 0) rfl trivial
  · exact Result.toState_getMem_of_read stores.res s (cfg:={}) (k:=loc 1) rfl trivial
  · exact Result.toState_getMem_of_read stores.res s (cfg:={}) (k:=loc 2) rfl trivial

structure Input (s:MachineState) (j n l:Nat) (y:BitVec 256):Prop where
  pc:s.pc=0x2024
  stack:s.getReg .x2=sp
  base:s.getReg .x14=0xffc4c0
  stride:s.getReg .x7=65536
  index:s.getReg .x31=target j
  limit:s.getReg .x30=target n
  source:s.getReg .x8=SignCrownPair.source j
  tag:s.getReg .x9=VerifyForestPairs.raw 6 0 j l
  data(k:Fin 3):s.getMem (BitVec.ofNat 64 (dst+8*k.val))=y.extractLsb' (64*k.val) 64
structure Output (s t:MachineState) (j n l:Nat) (value:Node129):Prop where
  pc:t.pc=next (j+1) n
  source:t.getReg .x8=SignCrownPair.source (j+1)
  target:t.getReg .x31=SignCrownPair.target (j+1)
  tag:t.getReg .x9=VerifyForestPairs.raw 6 0 (j+1) l
  words(k:Fin 3):t.getMem (lane j k.val)=which value k
  regs(r):kept r=true→t.getReg r=s.getReg r
  mem(a:Word):(∀ k:Fin 3,a≠lane j k.val)→t.getMem a=s.getMem a

theorem run (s:MachineState) (j:Fin 32) (n:Fin 33) (l:Fin 6) (y:BitVec 256) (h:Input s j.val n.val l.val y):
    ∃ t,Steps Images.signImage s 10 10 t ∧ Output s t j.val n.val l.val (Frames.asWide (loNode y)):=by
  let u:=loadResult.res.toState s
  have pre:=path_steps loadResult (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.base)
  have pointer:u.getReg .x12=ptr j.val:=by
    have raw:u.getReg .x12=s.getReg .x31+0xffc4c0:=rfl
    rw [raw,h.index,BitVec.add_comm,pval]
  have ok:stores.res.obligs u:=by
    simp only [Result.obligs,stores.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,pointer];exact addrs j
  have action:=block_steps stores (codeAt_drop Images.signImage 0x2030 1036 rfl (by decide)) ok (init_entry u (by rfl))
  let t:=stores.res.toState u
  have at' (k:Fin 3):(loc k).eval u=lane j.val k.val:=(congrArg (fun x:Word=>x+(BitVec.ofNat 64 (8*k.val)-56)) pointer).trans (locations j k)
  refine ⟨t,pre.trans action,?_,?_,?_,?_,?_,?_,?_⟩
  · change (if !(s.getReg .x31+24==s.getReg .x30) then (0x1fbc:Word) else 0x204c)=_
    rw [h.index,(inc j).2,h.limit];exact jump j n
  · change s.getReg .x8+48=_;rw [h.source,(inc j).1]
  · change s.getReg .x31+24=_;rw [h.index,(inc j).2]
  · change s.getReg .x9+s.getReg .x7=_;rw [h.tag,h.stride,advance]
  · intro k;apply (congrArg t.getMem (at' k).symm).trans ((copied u k).trans ?_)
    fin_cases k
    · exact h.data 0
    · exact h.data 1
    · rfl
  · intro r ok;cases r <;> first | cases (show false=true from ok) | exact h.stack.symm | exact h.base.symm | rfl
  · intro a ne;apply Result.toState_getMem_frame;intro z hz
    simp only [stores.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (at' 2)▸ne 2
    · exact (at' 1)▸ne 1
    · exact (at' 0)▸ne 0
end ShrincsGolfCandidate.Sparse2928.SignCrownStore
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownStore.run
