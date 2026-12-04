import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardPair
namespace ShrincsGolfCandidate.Sparse2928.SignGuardStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open SignGuardClimb
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

shrincs_block locate := pathRun {} Images.signImage 0x1db4 4 0x1da4 (pin SymState.init .x25 0xffab18)
def layout := pin (pin SymState.init .x21 0xffdcd8) .x22 0xffdc98
shrincs_block setup := pathRun {} Images.signImage 0x1de0 11 0x1db4 layout
shrincs_block test := symRunAux {} (Images.signCode.drop 888) 0x1de0 1 SymState.init
def protectedMem (a:Word) := a.toNat<src ∨ src+64≤a.toNat
def kept (r:Reg):Bool:= !([Reg.x10,.x11,.x12,.x23,.x26,.x31].contains r)
private theorem materialize (q:Fin 16) :
    0xffab18+((W q.val <<< (5:Nat))-(W q.val <<< (3:Nat)))=SignGuardPair.lane q.val 0 :=by
  revert q;decide +kernel
private theorem valid (q:Fin 16) : accessValid (SignGuardPair.lane q.val 0+16) 8=true ∧
    accessValid (SignGuardPair.lane q.val 0+8) 8=true ∧ accessValid (SignGuardPair.lane q.val 0+0) 8=true :=by
  revert q;decide +kernel
theorem lane_add (q:Fin 16) (k:Fin 3) : SignGuardPair.lane q.val 0+W (8*k.val)=SignGuardPair.lane q.val k.val :=by
  revert q k;decide +kernel
theorem head (r:Nat) (q:Fin 16) (l:Nat) :
    VerifyForestChain.base r 0 l 0+(W q.val <<< (16:Nat))=VerifyForestChain.base r q.val l 0 :=by
  have off:(W q.val <<< (16:Nat))=W (65536*q.val):=by revert q;decide +kernel
  rw [off];unfold VerifyForestChain.base;rw [←BitVec.ofNat_add];congr 1 <;> omega

structure Input (s:MachineState) (slot:Fin 180) (row q level cap mark:Nat) (address:Word) (x:Node129):Prop where
  pc:s.pc=0x1da4
  stack:s.getReg .x2=sp
  buf:s.getReg .x22=0xffdc98
  pad:s.getReg .x21=0xffdcd8
  one:s.getReg .x24=0x200000000
  table:s.getReg .x25=0xffab18
  idx:s.getReg .x17=W q
  tag:s.getReg .x29=VerifyForestChain.base row 0 level 0
  owner:s.getReg .x9=address
  length:s.getReg .x15=W cap
  saved:s.getReg .x28=lane slot 0
  watch:s.getReg .x30=clock mark 0
  words (k:Fin 3):s.getMem (SignGuardPair.lane q k.val)=which x k

structure Output (s t:MachineState) (slot:Fin 180) (row q level cap mark:Nat) (address:Word) (x:Node129):Prop where
  pc:t.pc=0x1de4
  state:State t slot row q level 0 cap mark address x
  pointer:t.getReg .x31=SignGuardPair.lane q 0
  regs (r:Reg):kept r=true→t.getReg r=s.getReg r
  mem (a:Word):protectedMem a→t.getMem a=s.getMem a

theorem run (s:MachineState) (slot:Fin 180) (row:Fin 11) (q:Fin 16) (level:Fin 4) (cap mark:Nat)
    (address:Word) (x:Node129) (h:Input s slot row.val q.val level.val cap mark address x):
    ∃ t,Steps Images.signImage s 16 16 t ∧ Output s t slot row.val q.val level.val cap mark address x :=by
  let u:=locate.res.toState s
  have p:=path_steps locate (s:=s) trivial (pin_entry (init_entry s h.pc) h.table)
  have ptr:u.getReg .x31=SignGuardPair.lane q.val 0:=by
    change ((s.getReg .x17 <<< 5)-(s.getReg .x17 <<< 3))+(0xffab18:Word)=_
    rw [h.idx,BitVec.add_comm,materialize]
  have ok:setup.res.obligs u:=by
    simp only [Result.obligs,setup.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    exact valid q
  have b:=path_steps setup ok (pin_entry (pin_entry (init_entry u (by rfl)) h.pad) h.buf)
  let v:=setup.res.toState u
  have last:=block_steps test (codeAt_drop Images.signImage 0x1de0 888 rfl (by decide)) trivial (init_entry v (by rfl))
  let t:=test.res.toState v
  have whereAt:t.pc=0x1de4:=by
    change (if s.getReg .x28==0 then (0x1df4:Word) else 0x1de4)=_
    rw [h.saved,beq_eq_false_iff_ne.mpr (lane_nonzero slot)];rfl
  have word (k:Fin 3):u.getMem (u.getReg .x31+W (8*k.val))=which x k:=
    (congrArg u.getMem ((congrArg (fun a:Word=>a+W (8*k.val)) ptr).trans (lane_add q k))).trans (h.words k)
  have low:u.getMem (u.getReg .x31)=x.1:=(congrArg u.getMem (BitVec.add_zero _).symm).trans (word 0)
  refine ⟨t,(p.trans b).trans last,whereAt,⟨⟨h.stack,rfl,h.one,?_,low,word 1,word 2,h.owner,rfl,rfl,rfl,rfl⟩,h.saved,h.length,h.watch⟩,ptr,?_,?_⟩
  · change s.getReg .x29+(s.getReg .x17 <<< 16)=_
    rw [h.tag,h.idx,head]
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.buf.symm | exact h.pad.symm | exact h.table.symm | rfl
  · intro a ha;exact result_frame_outside_constants setup.res u src (src+64) a ha (by decide +kernel)

end ShrincsGolfCandidate.Sparse2928.SignGuardStart
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardStart.run
