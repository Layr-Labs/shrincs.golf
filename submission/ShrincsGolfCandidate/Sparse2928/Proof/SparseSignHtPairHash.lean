import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtWalkHash
namespace ShrincsGolfCandidate.Sparse2928.SignHtPairHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtWalk
set_option maxHeartbeats 700000
set_option maxRecDepth 16500

def slot (n:Nat):Word:=BitVec.ofNat 64 (0xff7c98+24*n)
def lane (n k : Nat) : Word := slot n+BitVec.ofNat 64 (8*k)
def source (j : Nat) : Word := BitVec.ofNat 64 (0xff7cb0+48*j)
def target (j : Nat) : Word := BitVec.ofNat 64 (0xff7ca8+24*j)
def tag (layer j level : Nat) : Word := BitVec.ofNat 64 (512+4096*layer+65536*j+2^28*level)
def held (r : Reg) : Prop := r∉[Reg.x5,.x10,.x11,.x12,.x20,.x21]
def area (a : Word) := (a.toNat<0xff7a58 ∨ 0xff7a98≤a.toNat) ∧ (a.toNat<0xffdc98 ∨ 0xffdcb8≤a.toNat)
def which (a : Node) (k : Fin 3) : Word := if k.val=0 then a.1 else if k.val=1 then a.2 else 0

shrincs_block reads := pathRun {} Images.signImage 0x26c8 6 0x26b0 SymState.init
shrincs_block request := pathRun {} Images.signImage 0 19 0x26c8 (pin SymState.init .x2 sp)

structure Input (s : MachineState) (layer j level : Nat) (tree:Word) (left right : Node) : Prop where
  pc : s.pc=0x26b0
  stack : s.getReg .x2=sp
  cursor : s.getReg .x8=source j
  head : s.getReg .x18=tag layer j level
  address : s.getReg .x19=tree
  leftWords (k : Fin 3) : s.getMem (lane (2*j) k.val)=which left k
  rightWords (k : Fin 3) : s.getMem (lane (2*j+1) k.val)=which right k

structure Output (s t : MachineState) (node : Node) : Prop where
  pc : t.pc=0x2714
  lo : t.getMem 0xffdc98=node.1
  hi : t.getMem 0xffdca0=node.2
  regs (r) : held r→t.getReg r=s.getReg r
  mem (a) : area a→t.getMem a=s.getMem a

private def delta (side : Bool) (k : Fin 3) : Word := (if side then 0 else -24)+BitVec.ofNat 64 (8*k.val)
private theorem whereWord (j : Fin 512) (right : Bool) (k : Fin 3) :
    source j.val+delta right k=lane (2*j.val+(if right then 1 else 0)) k.val := by
  revert j right k;decide +kernel
private theorem allowed (j : Fin 512) :
    accessValid (source j.val+16) 8=true ∧ accessValid (source j.val+8) 8=true ∧
    accessValid (source j.val+0) 8=true ∧ accessValid (source j.val+(-8)) 8=true ∧
    accessValid (source j.val+(-16)) 8=true ∧ accessValid (source j.val+(-24)) 8=true := by
  revert j;decide +kernel
private theorem header (j : Fin 512) (l : Fin 10) (layer:Fin 4) :
    tag layer.val j.val l.val=Frames.header (Frames.base 0 2 layer.val j.val l.val 0) 0 := by
  apply BitVec.eq_of_toNat_eq
  have h:=layer.isLt;have a:=j.isLt;have b:=l.isLt
  unfold tag Frames.header Frames.base
  rw [BitVec.toNat_append]
  change (512+4096*layer.val+65536*j.val+2^28*l.val)%2^64 = 0 ||| ((0+256*2+4096*layer.val+65536*j.val+2^28*l.val+2^33*0)%2^40)
  rw [Nat.zero_or];omega

private theorem normalized (layer j l : Nat) (tree : Word) (a b : Node) :
    Frames.pairRequest 2 layer j l tree (Frames.asWide a) (Frames.asWide b)=
    qBlock1 (Frames.header (Frames.base 0 2 layer j l 0) 0) tree a.1 a.2 b.1 b.2 0 0 := by
  unfold Frames.pairRequest Frames.asWide
  have z : topBit64 (0#1) ||| (topBit64 (0#1) <<< 1)=0 := rfl
  exact congrArg (fun m : Word=>qBlock1 (Frames.header (Frames.base 0 2 layer j l 0) m) tree a.1 a.2 b.1 b.2 0 0) z


private theorem assemble (s : MachineState) (w0 w1 w2 w3 w4 w5 w6 w7 : Word)
    (src : s.getReg .x10=0xff7a58) (len : s.getReg .x11=64) (h0 : s.getMem 0xff7a58=w0)
    (h1 : s.getMem 0xff7a60=w1) (h2 : s.getMem 0xff7a68=w2) (h3 : s.getMem 0xff7a70=w3)
    (h4 : s.getMem 0xff7a78=w4) (h5 : s.getMem 0xff7a80=w5) (h6 : s.getMem 0xff7a88=w6) (h7 : s.getMem 0xff7a90=w7) :
    hashInput s=qBlock1 w0 w1 w2 w3 w4 w5 w6 w7 := by
  rw [hashInput_words s 0xff7a58 0 src len (by decide) (by decide)]
  unfold qBlock1 packWords
  apply congrArg (fun x=>(⟨0,BitVec.ofNat 512 x⟩:Query))
  apply Finset.sum_congr rfl
  intro k _;apply congrArg (fun w : Word=>w.toNat*2^(64*k.val))
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

structure Loaded (s u : MachineState) (layer j l : Nat) (tree:Word) (a b : Node) : Prop where
  pc : u.pc=0x26c8
  stack : u.getReg .x2=sp
  address : u.getReg .x19=tree
  head : u.getReg .x18=tag layer j l
  aLo : u.getReg .x10=a.1
  aHi : u.getReg .x11=a.2
  aTop : u.getReg .x12=0
  bLo : u.getReg .x5=b.1
  bHi : u.getReg .x20=b.2
  bTop : u.getReg .x21=0
  regs (r) : held r → u.getReg r=s.getReg r
  mem (a : Word) : u.getMem a=s.getMem a
theorem load (s : MachineState) (j : Fin 512) (l : Fin 10) (layer:Fin 4) (tree:Word) (a b : Node) (h : Input s layer.val j.val l.val tree a b) :
    ∃ u,Steps Images.signImage s 6 6 u ∧ Loaded s u layer.val j.val l.val tree a b := by
  have valid : reads.res.obligs s := by
    simp only [Result.obligs,reads.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.cursor]
    exact allowed j
  have left (k : Fin 3) : s.getMem (s.getReg .x8+delta false k)=which a k :=
    (congrArg s.getMem ((congrArg (fun x : Word=>x+delta false k) h.cursor).trans (whereWord j false k))).trans (h.leftWords k)
  have right (k : Fin 3) : s.getMem (s.getReg .x8+delta true k)=which b k :=
    (congrArg s.getMem ((congrArg (fun x : Word=>x+delta true k) h.cursor).trans (whereWord j true k))).trans (h.rightWords k)
  have zer : s.getMem (s.getReg .x8)=b.1 := (congrArg s.getMem (BitVec.add_zero _).symm).trans (right 0)
  refine ⟨_,path_steps reads valid (init_entry s h.pc),rfl,h.stack,h.address,h.head,left 0,left 1,left 2,zer,right 1,right 2,?_,fun _=>rfl⟩
  intro r hr;cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | rfl

structure Issued (s v : MachineState) (q : Query) : Prop where
  pc : v.pc=0x2710
  fetch : ShrincsGolf.Riscv.fetch Images.signImage v=some (.base .ECALL)
  svc : v.getReg .x5=0
  valid : hashArgumentsValid v=true
  packet : hashInput v=q
  dest : v.getReg .x12=0xffdc98
  regs (r) : held r → v.getReg r=s.getReg r
  mem (a : Word) : a.toNat<0xff7a58 ∨ 0xff7a98≤a.toNat → v.getMem a=s.getMem a

theorem issue (s u : MachineState) (j : Fin 512) (l : Fin 10) (layer:Fin 4) (tree:Word) (a b : Node) (h : Loaded s u layer.val j.val l.val tree a b) :
    ∃ v,Steps Images.signImage u 18 18 v ∧ Issued s v (Frames.pairRequest 2 layer.val j.val l.val tree (Frames.asWide a) (Frames.asWide b)) := by
  let v:=request.res.toState u
  have phys:=path_steps request (s:=u) trivial (pin_entry (init_entry u h.pc) h.stack)
  have pkt : hashInput v=Frames.pairRequest 2 layer.val j.val l.val tree (Frames.asWide a) (Frames.asWide b) := by
    rw [normalized]
    apply assemble v _ _ _ _ _ _ _ _ rfl rfl _ h.address h.aLo h.aHi h.bLo h.bHi rfl rfl
    change u.getReg .x18+((u.getReg .x21 <<< 41) ||| (u.getReg .x12 <<< 40))=_
    rw [h.aTop,h.bTop,h.head]
    exact (BitVec.add_zero _).trans (header j l layer)
  refine ⟨v,phys,rfl,path_ecall request trivial rfl,rfl,?_,pkt,rfl,?_,?_⟩
  · unfold hashArgumentsValid;rw [show v.getReg .x10=0xff7a58 from rfl,show v.getReg .x11=64 from rfl,show v.getReg .x12=0xffdc98 from rfl];decide +kernel
  · intro r hr;apply Eq.trans _ (h.regs r hr);cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact h.stack.symm | rfl
  · intro a ho;exact (result_frame_outside_constants request.res u 0xff7a58 0xff7a98 a ho (by decide +kernel)).trans (h.mem a)

theorem run (answer : Tape) (i : Nat) (s : MachineState) (j : Fin 512) (l : Fin 10) (layer:Fin 4) (tree:Word) (a b : Node)
    (h : Input s layer.val j.val l.val tree a b) :
    let q:=Frames.pairRequest 2 layer.val j.val l.val tree (Frames.asWide a) (Frames.asWide b)
    ∃ t,Trace Images.signImage answer i s 25 154 1 1 t ∧ Output s t (loNode (answer i q)) := by
  intro q
  obtain ⟨u,loads,hs⟩:=load s j l layer tree a b h
  obtain ⟨v,send,ready⟩:=issue s u j l layer tree a b hs
  have hash : Trace Images.signImage answer i v 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 (writeHash v (answer i q)) :=
    Trace.oneHash ready.fetch ready.svc ready.valid ready.packet (show 0<6 by decide)
  have bits:=writeHash_words v (answer i q) 0xffdc98 ready.dest
  refine ⟨_,Trace.ordinary (loads.trans send) hash,?_,by rw [bits];rfl,by rw [bits];rfl,ready.regs,?_⟩
  · change v.pc+4=_;rw [ready.pc];rfl
  · intro addr ha
    apply (writeHash_frame_outside v (answer i q) addr 0xffdc98 ready.dest (by decide) ?_).trans (ready.mem addr ha.1)
    change addr.toNat<0xffdc98 ∨ 0xffdc98+24<addr.toNat;have := ha.2;omega
end ShrincsGolfCandidate.Sparse2928.SignHtPairHash
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtPairHash.run
