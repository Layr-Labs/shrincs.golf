import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtAuthBounds
namespace ShrincsGolfCandidate.Sparse2928.SignHtAuth
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
private def sourcePtr (i lv:Word):Word:=
  let x:=(BinOp.eval (.w .sra) i lv ^^^ 1) <<< (32:Nat)
  ((x >>> (27:Nat))-(x >>> (29:Nat)))+0xff7c98
structure Input (s:MachineState) (l:Fin 4) (i:Fin 1024) (h:Fin 10) (v:Node):Prop where
  pc:s.pc=0x2634
  stack:s.getReg .x2=SignHtWalk.sp
  saved:s.getMem 0xff7a50=SignTreeEntry.savedSlots l
  leaf:s.getReg .x15=W i.val
  level:s.getReg .x13=W h.val
  proof:s.getReg .x14=outputBase l
  base:s.getReg .x29=0xff7c98
  low:s.getMem (src (sibling i h))=v.1
  high:s.getMem (src (sibling i h)+8)=v.2
  top:s.getMem (src (sibling i h)+16)=0

private def dest (k:Nat) : Addr:=⟨some (.reg .x12),W (8*k)⟩
def keep (r:Reg) := !([Reg.x5,.x10,.x11,.x12].contains r)

theorem run (s:MachineState) (l:Fin 4) (i:Fin 1024) (h:Fin 10) (v:Node) (q:Input s l i h v) (hh:h.val<htH l) :
    ∃ t,Steps Images.signImage s 19 19 t ∧ t.pc=0x2680 ∧
      (∀ r,keep r=true→t.getReg r=s.getReg r) ∧ Written s t (field l h) (Frames.asWide v) :=by
  let t:=lookup.res.toState s
  have a:=block_steps lookup (codeAt_drop Images.signImage 0x2634 1421 rfl (by decide)) trivial (pin_entry (init_entry s q.pc) q.stack)
  have tp:t.pc=0x263c:=by
    change (if s.getMem 0xff7a50==0 then (0x2680:Word) else 0x263c)=_
    rw [q.saved];fin_cases l <;> rfl
  let u:=indexer.res.toState t
  have b:=path_steps indexer (s:=t) trivial (pin_entry (init_entry t tp) q.base)
  have loc:u.getReg .x10=src (sibling i h):=by
    change sourcePtr (s.getReg .x15) (s.getReg .x13)=_
    rw [q.leaf,q.level];unfold sourcePtr;rw [BitVec.add_comm];exact idx_math i h
  have valid:read.res.obligs u:=by simp only [Result.obligs,read.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,loc];exact source_valid i h
  let w:=read.res.toState u
  have c:=path_steps read valid (init_entry u (by rfl))
  have dstWord:w.getReg .x12=lane (field l h) 0:=by
    change s.getReg .x14+((s.getReg .x13 <<< 5)-(s.getReg .x13 <<< 3))=_
    rw [q.proof,q.level,length_math,dest_math l h hh]
  have ok:save.res.obligs w:=by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dstWord]
    obtain ⟨v0,v1,v2⟩:=lane_safe (field l h);exact ⟨v2,v1,v0⟩
  let z:=save.res.toState w
  have d:=path_steps save ok (init_entry w (by rfl))
  have at' (j:Fin 3):(dest j.val).eval w=lane (field l h) j:=(congrArg (fun x:Word=>x+W (8*j.val)) dstWord).trans (lane_addr _ j)
  have lo:w.getReg .x10=v.1:=by change u.getMem (u.getReg .x10)=_;rw [loc];exact q.low
  have hi:w.getReg .x5=v.2:=by change u.getMem (u.getReg .x10+8)=_;rw [loc];exact q.high
  have top:w.getReg .x11=0:=by change u.getMem (u.getReg .x10+16)=_;rw [loc];exact q.top
  refine ⟨z,((a.trans b).trans c).trans d,rfl,?_,⟨?_,?_⟩⟩
  · intro r kr;cases r <;> first | rfl | exact q.stack.symm | exact q.base.symm | cases (show false=true from kr)
  · intro j;rw [←at'];fin_cases j
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 0) rfl trivial).trans lo
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 1) rfl trivial).trans hi
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 2) rfl trivial).trans top
  · intro x no;apply Result.toState_getMem_frame save.res w
    intro z hz;simp only [save.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (at' 0)▸no 0
    · exact (at' 1)▸no 1
    · exact (at' 2)▸no 2

end ShrincsGolfCandidate.Sparse2928.SignHtAuth
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtAuth.run
