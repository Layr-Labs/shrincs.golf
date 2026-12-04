import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownPair
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtAuthBounds
namespace ShrincsGolfCandidate.Sparse2928.SignCrownAuth
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
set_option maxHeartbeats 950000
set_option maxRecDepth 22000
abbrev W:=BitVec.ofNat 64
def src (i:Nat):Word:=SignCrownPair.lane i 0
def sibling (i:Fin 64) (l:Fin 6) := (i.val/2^l.val)^^^1
def field (l:Fin 6):Fin 180:=⟨54+l.val,by have:=l.isLt;omega⟩
def pointer (l:Fin 6):Word:=W (0xffe178+24*l.val)
def off (i:Fin 3):Word:=W (1296+8*i.val)
def dest (i:Fin 3):Addr:=⟨some (.reg .x12),off i⟩
def held (r:Reg):Bool:=r∉[Reg.x5,.x10,.x11,.x12]
shrincs_block lookup:=pathRun {} Images.signImage 0x1f64 1 0x1f60 (pin SymState.init .x23 0xffdf98)
shrincs_block indexer:=pathRun {} Images.signImage 0x1f8c 10 0x1f64 (pin SymState.init .x17 0xffc498)
shrincs_block reads:=pathRun {} Images.signImage 0x1f9c 4 0x1f8c SymState.init
shrincs_block save:=pathRun {} Images.signImage 0x1fa8 3 0x1f9c SymState.init

private def sourcePtr (i lv:Word):Word:=
  let x:=(BinOp.eval (.w .sra) i lv ^^^ 1) <<< (32:Nat)
  ((x >>> (27:Nat))-(x >>> (29:Nat)))+0xffc498
private theorem targetNat (i:Fin 64) (l:Fin 6):sourcePtr (W i.val) (W l.val)=src (sibling i l):=by revert i l;decide +kernel
private theorem inputValid (i:Fin 64) (l:Fin 6):let d:=src (sibling i l);accessValid (d+0) 8=true ∧ accessValid (d+8) 8=true ∧ accessValid (d+16) 8=true:=by revert i l;decide +kernel
private theorem destination (l:Fin 6):((W l.val <<< 5)-(W l.val <<< 3))+0xffe178=pointer l:=by revert l;decide +kernel
private theorem outValid (l:Fin 6):
    accessValid (pointer l+1296) 8=true ∧ accessValid (pointer l+1304) 8=true ∧ accessValid (pointer l+1312) 8=true:=by revert l;decide +kernel
private theorem addresses (l:Fin 6) (k:Fin 3):pointer l+off k=SignHtWalk.lane (field l) k:=by revert l k;decide +kernel
private theorem sourceWords (i:Fin 64) (l:Fin 6) (k:Fin 3):src (sibling i l)+W (8*k.val)=SignCrownPair.lane (sibling i l) k.val:=by revert i l k;decide +kernel

structure Input (s:MachineState) (i:Fin 64) (l:Fin 6) (v:Node129):Prop where
  pc:s.pc=0x1f60
  reader:s.getReg .x23=0xffdf98
  who:s.getWord32 0xffdfa0=BitVec.ofNat 32 i.val
  level:s.getReg .x13=W l.val
  base:s.getReg .x17=0xffc498
  sig:s.getReg .x26=0xffe178
  data(k:Fin 3):s.getMem (SignCrownPair.lane (sibling i l) k.val)=SignCrownPair.which v k

theorem run (s:MachineState) (i:Fin 64) (l:Fin 6) (v:Node129) (h:Input s i l v):
    ∃ z,Steps Images.signImage s 18 18 z ∧ z.pc=0x1fa8 ∧
      (∀ r,held r=true→z.getReg r=s.getReg r) ∧ Written s z (field l) v:=by
  let t:=lookup.res.toState s
  have a:=path_steps lookup (s:=s) trivial (pin_entry (init_entry s h.pc) h.reader)
  have who:t.getReg .x10=W i.val:=by
    change (s.getWord32 0xffdfa0).signExtend 64=_
    rw [h.who];clear * - i;revert i;decide +kernel
  let u:=indexer.res.toState t
  have b:=path_steps indexer (s:=t) trivial (pin_entry (init_entry t (by rfl)) h.base)
  have loc:u.getReg .x10=src (sibling i l):=by
    change sourcePtr (t.getReg .x10) (s.getReg .x13)=_
    rw [who,h.level,targetNat]
  have valid:reads.res.obligs u:=by simp only [Result.obligs,reads.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,loc];exact inputValid i l
  let w:=reads.res.toState u
  have c:=path_steps reads valid (init_entry u (by rfl))
  have out:w.getReg .x12=pointer l:=by
    change ((s.getReg .x13 <<< 5)-(s.getReg .x13 <<< 3))+s.getReg .x26=_
    rw [h.level,h.sig,destination]
  have ok:save.res.obligs w:=by simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,out];exact outValid l
  let z:=save.res.toState w
  have d:=path_steps save ok (init_entry w (by rfl))
  have addrs (j:Fin 3):(dest j).eval w=SignHtWalk.lane (field l) j:=(congrArg (fun x:Word=>x+off j) out).trans (addresses l j)
  have origin (k:Fin 3):u.getMem (src (sibling i l)+W (8*k.val))=SignCrownPair.which v k:=(congrArg s.getMem (sourceWords i l k)).trans (h.data k)
  have lo:w.getReg .x10=v.1:=by change u.getMem (u.getReg .x10)=_;rw [loc];exact (congrArg u.getMem (BitVec.add_zero _).symm).trans (origin 0)
  have hi:w.getReg .x5=v.2.1:=by change u.getMem (u.getReg .x10+8)=_;rw [loc];exact origin 1
  have top:w.getReg .x11=topBit64 v.2.2:=by change u.getMem (u.getReg .x10+16)=_;rw [loc];exact origin 2
  refine ⟨z,((a.trans b).trans c).trans d,rfl,?_,⟨?_,?_⟩⟩
  · intro r keep;cases r <;> first | rfl | exact h.reader.symm | exact h.base.symm | cases (show false=true from keep)
  · intro j;rw [←addrs];fin_cases j
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 0) rfl trivial).trans lo
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 1) rfl trivial).trans hi
    · exact (Result.toState_getMem_of_read save.res w (cfg:={}) (k:=dest 2) rfl trivial).trans top
  · intro x no;apply Result.toState_getMem_frame save.res w
    intro z hz;simp only [save.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (addrs 0)▸no 0
    · exact (addrs 1)▸no 1
    · exact (addrs 2)▸no 2
end ShrincsGolfCandidate.Sparse2928.SignCrownAuth
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownAuth.run
