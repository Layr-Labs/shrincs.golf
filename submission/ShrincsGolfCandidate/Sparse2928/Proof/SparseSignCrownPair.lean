import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPairs
import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
namespace ShrincsGolfCandidate.Sparse2928.SignCrownPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
abbrev sp : Word:=0xffa9c0
abbrev src : Nat:=0xffdcb8
abbrev dst : Nat:=0xffab18
def lane (j k : Nat) := BitVec.ofNat 64 (0xffc498+24*j+8*k)
def source (j : Nat) := BitVec.ofNat 64 (0xffc4b0+48*j)
def target (j : Nat) := BitVec.ofNat 64 (16+24*j)
def which (x : Node129) (k : Fin 3) : Word:=if k.val=0 then x.1 else if k.val=1 then x.2.1 else topBit64 x.2.2
def held (r : Reg) := r∉[Reg.x5,.x10,.x11,.x12,.x18,.x19,.x20]
def area (a : Word) := (a.toNat<src ∨ src+64≤a.toNat) ∧ (a.toNat<dst ∨ dst+32≤a.toNat)
shrincs_block reads := pathRun {} Images.signImage 0x1ff0 7 0x1fd4 (pin SymState.init .x23 0xffdf98)
def pinned := pin (pin SymState.init .x2 sp) .x22 0xffdc98
shrincs_block call := pathRun {} Images.signImage 0 19 0x1ff0 pinned

private def delta (right : Bool) (k : Fin 3) : Word := (if right then 0 else -24)+BitVec.ofNat 64 (8*k.val)
private theorem physical (j : Fin 32) (right : Bool) (k : Fin 3) :
    source j.val+delta right k=lane (2*j.val+(if right then 1 else 0)) k.val := by revert j right k;decide +kernel
private theorem valid (j : Fin 32) :
    accessValid (source j.val+16) 8=true ∧ accessValid (source j.val+8) 8=true ∧ accessValid (source j.val+0) 8=true ∧
    accessValid (source j.val+(-8)) 8=true ∧ accessValid (source j.val+(-16)) 8=true ∧ accessValid (source j.val+(-24)) 8=true := by revert j;decide +kernel

structure Input (s : MachineState) (j layer level : Nat) (address : Word) (a b : Node129) : Prop where
  pc : s.pc=0x1fd4
  stack : s.getReg .x2=sp
  args : s.getReg .x22=0xffdc98
  ptr : s.getReg .x8=source j
  head : s.getReg .x9=VerifyForestPairs.raw 6 layer j level
  reader : s.getReg .x23=0xffdf98
  tree : s.getMem 0xffdf98=address
  left (k : Fin 3) : s.getMem (lane (2*j) k.val)=which a k
  right (k : Fin 3) : s.getMem (lane (2*j+1) k.val)=which b k
structure Loaded (s u : MachineState) (addr:Word) (a b : Node129) : Prop where
  pc : u.pc=0x1ff0
  address : u.getReg .x10=addr
  a0 : u.getReg .x11=a.1
  a1 : u.getReg .x12=a.2.1
  a2 : u.getReg .x5=topBit64 a.2.2
  b0 : u.getReg .x18=b.1
  b1 : u.getReg .x19=b.2.1
  b2 : u.getReg .x20=topBit64 b.2.2
  regs (r) : held r → u.getReg r=s.getReg r
  mem (a : Word) : u.getMem a=s.getMem a

theorem load (s : MachineState) (j : Fin 32) (layer level : Nat) (addr : Word) (a b : Node129)
    (h : Input s j.val layer level addr a b) : ∃ u,Steps Images.signImage s 7 7 u ∧ Loaded s u addr a b := by
  have ok : reads.res.obligs s := by
    simp only [Result.obligs,reads.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.ptr];exact valid j
  have lo (k : Fin 3) : s.getMem (s.getReg .x8+delta false k)=which a k :=
    (congrArg s.getMem ((congrArg (fun x : Word=>x+delta false k) h.ptr).trans (physical j false k))).trans (h.left k)
  have hi (k : Fin 3) : s.getMem (s.getReg .x8+delta true k)=which b k :=
    (congrArg s.getMem ((congrArg (fun x : Word=>x+delta true k) h.ptr).trans (physical j true k))).trans (h.right k)
  have r0 : s.getMem (s.getReg .x8)=b.1 := (congrArg s.getMem (BitVec.add_zero _).symm).trans (hi 0)
  refine ⟨_,path_steps reads ok (pin_entry (init_entry s h.pc) h.reader),rfl,h.tree,lo 0,lo 1,lo 2,r0,hi 1,hi 2,?_,fun _=>rfl⟩
  intro r hr;cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact h.reader.symm | rfl

structure Issued (s t : MachineState) (q : Query) : Prop where
  pc : t.pc=0x2038
  ecall : fetch Images.signImage t=some (.base .ECALL)
  svc : t.getReg .x5=0
  valid : hashArgumentsValid t=true
  packet : hashInput t=q
  result : t.getReg .x12=BitVec.ofNat 64 dst
  regs (r) : held r → t.getReg r=s.getReg r
  mem (a : Word) : a.toNat<src ∨ src+64≤a.toNat → t.getMem a=s.getMem a

theorem issue (s u : MachineState) (j : Fin 32) (layer : Fin 1) (level : Fin 6) (addr : Word) (a b : Node129)
    (orig : Input s j.val layer.val level.val addr a b) (h : Loaded s u addr a b) :
    ∃ t,Steps Images.signImage u 18 18 t ∧ Issued s t (Frames.pairRequest 6 layer.val j.val level.val addr a b) := by
  have stack:=(h.regs .x2 (by unfold held;decide)).trans orig.stack
  have buf:=(h.regs .x22 (by unfold held;decide)).trans orig.args
  let t:=call.res.toState u
  have run:=path_steps call (s:=u) trivial (pin_entry (pin_entry (init_entry u h.pc) stack) buf)
  have sr : t.getReg .x10=BitVec.ofNat 64 src:=rfl
  have le : t.getReg .x11=64:=rfl
  have de : t.getReg .x12=BitVec.ofNat 64 dst:=rfl
  refine ⟨t,run,rfl,path_ecall call trivial rfl,rfl,?_,?_,de,?_,?_⟩
  · unfold hashArgumentsValid;rw [sr,le,de];decide
  · rw [hashInput_words t src 0 sr le (by decide) (by decide)]
    apply qBlock1_congr
    · change u.getReg .x9+((u.getReg .x20 <<< 41) ||| (u.getReg .x5 <<< 40))=_
      rw [(h.regs .x9 (by unfold held;decide)).trans orig.head,h.b2,h.a2]
      exact VerifyForestPairs.header_ok 6 layer.val j.val level.val (by decide) (by have:=layer.isLt;omega) (by omega) (by omega) a.2.2 b.2.2
    · exact h.address
    · exact h.a0
    · exact h.a1
    · exact h.b0
    · exact h.b1
    · rfl
    · rfl
  · intro r hr;apply Eq.trans _ (h.regs r hr);cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact stack.symm | exact buf.symm | rfl
  · intro addr ha;exact (result_frame_outside_constants call.res u src (src+64) addr ha (by decide +kernel)).trans (h.mem addr)

structure Output (s t : MachineState) (y : BitVec 256) : Prop where
  pc : t.pc=0x203c
  data (i : Fin 3) : t.getMem (BitVec.ofNat 64 (dst+8*i.val))=y.extractLsb' (64*i.val) 64
  regs (r) : held r → t.getReg r=s.getReg r
  mem (a : Word) : area a→t.getMem a=s.getMem a

theorem run (answer : Tape) (n : Nat) (s : MachineState) (j : Fin 32) (layer : Fin 1) (level : Fin 6)
    (addr : Word) (a b : Node129) (h : Input s j.val layer.val level.val addr a b) :
    ∃ t,Trace Images.signImage answer n s 26 155 1 1 t ∧ Output s t (answer n (Frames.pairRequest 6 layer.val j.val level.val addr a b)) := by
  obtain ⟨u,ld,loaded⟩:=load s j layer.val level.val addr a b h
  obtain ⟨v,build,out⟩:=issue s u j layer level addr a b h loaded
  let q:=Frames.pairRequest 6 layer.val j.val level.val addr a b
  let y:=answer n q
  have once : Trace Images.signImage answer n v 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 (writeHash v y) :=
    Trace.oneHash out.ecall out.svc out.valid out.packet (show 0<6 by decide)
  have bits:=writeHash_words v y (BitVec.ofNat 64 dst) out.result
  refine ⟨_,Trace.ordinary (ld.trans build) once,?_,?_,out.regs,?_⟩
  · change v.pc+4=_;rw [out.pc];rfl
  · intro i;fin_cases i <;> rw [bits] <;> rfl
  · intro a ha
    apply (writeHash_frame_outside v y a (BitVec.ofNat 64 dst) out.result (by decide) ?_).trans (out.mem a ha.1)
    change a.toNat<dst ∨ dst+24<a.toNat;have := ha.2;omega
end ShrincsGolfCandidate.Sparse2928.SignCrownPair
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownPair.run
