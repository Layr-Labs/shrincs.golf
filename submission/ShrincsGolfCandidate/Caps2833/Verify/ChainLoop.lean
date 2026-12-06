import ShrincsGolfCandidate.Caps2833.Verify.Chain
import ShrincsGolfCandidate.Caps2833.Verify.BootStable
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Forest.Packing

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Frame (s : MachineState) (tree : Word) : Prop where
  stack : s.getReg .x2=sp
  divisor : s.getReg .x21=36079#64
  res : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  nocapture : s.getReg .x24=0#64
  treeAt : s.getMem (source+8)=tree
  zero4 : s.getMem (source+32)=0#64
  zero5 : s.getMem (source+40)=0#64
  zero7 : s.getMem (source+56)=0#64

structure Invariant (s : MachineState) (header tree : Word) (node : ChainModel.Node) (n : Nat) extends Frame s tree where
  pc : s.pc = if n=0 then 0x1b94#64 else 0x1c94#64
  count : s.getReg .x25=BitVec.ofNat 64 n
  headerAt : s.getMem source=header
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node

theorem advance_invariant (s : MachineState) (a : BitVec 256) {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d (n+1)) (hi : n+1<2^64) :
    Invariant (advance s a) (w+0x100000000#64) tree (Projection.triple 49 a) n := by
  have stable:=advance_registers s a
  have same (off : Nat) (ok : off=8 ∨ off=32 ∨ off=40 ∨ off=56) :
      (advance s a).getMem (source+BitVec.ofNat 64 off)=s.getMem (source+BitVec.ofNat 64 off) := by
    rcases ok with rfl|rfl|rfl|rfl <;> apply advance_untouched s a pr.stack <;> decide
  obtain ⟨decrement,branch⟩:=advance_count s a
  have e : s.getReg .x25-1=BitVec.ofNat 64 n := by
    rw [pr.count,show (1 : Word)=BitVec.ofNat 64 1 from rfl,bv_ofNat_sub (by omega) hi,Nat.add_sub_cancel]
  have z : BitVec.ofNat 64 n=0#64 ↔ n=0 := by
    constructor
    · intro h;have x:=congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)] at x;exact x
    · rintro rfl;rfl
  refine ⟨⟨(stable .x2 (by decide)).trans pr.stack,(stable .x21 (by decide)).trans pr.divisor,
    (stable .x7 (by decide)).trans pr.res,(stable .x22 (by decide)).trans pr.stride,
    (stable .x24 (by decide)).trans pr.nocapture,
    (same 8 (by decide)).trans pr.treeAt,(same 32 (by decide)).trans pr.zero4,
    (same 40 (by decide)).trans pr.zero5,(same 56 (by decide)).trans pr.zero7⟩,
    ?_,decrement.trans e,?_,advance_node _ _ pr.stack pr.divisor pr.res pr.nocapture⟩
  · simpa only [e,z] using branch
  · rw [advance_header _ _ pr.stack pr.stride,pr.headerAt]

theorem invariant_query {s : MachineState} {w tree : Word} {d : ChainModel.Node} {n : Nat}
    (pr : Invariant s w tree d n) : q s=ChainModel.query w tree d := by
  rw [← pr.nodeAt]
  unfold q ChainModel.query
  rw [pr.headerAt,pr.treeAt,pr.zero4,pr.zero5,pr.zero7]
  rfl

def Outside (a : Word) : Prop := a.toNat<destination.toNat ∨ source.toNat+64≤a.toNat

def Post (s t : MachineState) (tree : Word) (n : Nat) (ans : ChainModel.Node) (cost : ExecCost) := 
    t.pc=0x1b94#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=ans ∧
    Frame t tree ∧ RegsPreserved clobbered s t ∧ (∀ a,Outside a → t.getMem a=s.getMem a) ∧
    cost=⟨26*n,167*n,n,n⟩

theorem loop_run (n : Nat) (s : MachineState) (w tree : Word) (node : ChainModel.Node)
    (pr : Invariant s w tree node n) (hi : n<2^64) :
    SimRun verifyImage s (ChainModel.loop w tree node n) (26*n) (fun t ans c=>Post s t tree n ans c) := by
  induction n generalizing s w node with
  | zero =>
    rw [ChainModel.loop]
    apply (SimRun.of_steps_val node (Steps.refl (image:=verifyImage) s)).conseq (by decide)
    rintro t ans c ⟨rfl,rfl,rfl⟩ _
    exact ⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩
  | succ n ih =>
    have pc : s.pc=0x1c94#64:=by simpa using pr.pc
    have hash:=round_run s pc pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr] at hash
    rw [ChainModel.loop]
    have full:=hash.bind (m₂:=26*n)
      (ideal₂:=fun ans=>ChainModel.loop (w+0x100000000#64) tree (Projection.triple 49 ans) n)
      (P₂:=fun t _ _ u ans c=>Post t u tree n ans c) (fun t ans c h _=>by
      obtain ⟨rfl,rfl⟩:=h
      exact ih (advance s ans) (w+0x100000000#64) (Projection.triple 49 ans)
        (advance_invariant s ans pr hi) (by omega))
    apply full.conseq (by omega)
    rintro t ans c ⟨u,a,c1,c2,⟨rfl,rfl⟩,_,⟨pc',result,frame,regs,mem,rfl⟩,_,rfl⟩ _
    refine ⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms loop_run
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestMath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def head (l lf c : Nat) := 36+256*l+4096*lf+2^24*c

theorem frame (l lf tree c : Nat) (child : BitVec 256) :
    qBlock1 (.ofNat 64 (head l lf c)) (.ofNat 64 tree) (Projection.wordAt child 0)
      (Projection.wordAt child 1) (Projection.wordAt child 2) (Projection.wordAt child 3) 0 0
      =Logical.digestQuery l lf tree c child := by
  unfold qBlock1 Logical.digestQuery
  apply congrArg (fun x : BitVec 512=>(⟨0,x⟩ : Query))
  unfold packWords
  apply congrArg (BitVec.ofNat 512)
  have bound:=child.isLt
  simp [head,Fin.sum_univ_succ,BitVec.toNat_ofNat,Projection.wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

theorem header (l lf c : Nat) (lBound : l<4) (lfBound : lf<2^32) (cBound : c<2^32) :
    (((((BitVec.ofNat 64 lf <<< 32) >>> 20)+
       (((BitVec.ofNat 64 c <<< 32) >>> 8)+(BitVec.ofNat 64 l <<< 8)))+36#64))=BitVec.ofNat 64 (head l lf c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,head]
  norm_num;omega

#print axioms frame
#print axioms header
end ShrincsGolfCandidate.Caps2833.Verify.DigestMath
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffe70#64
abbrev src : Word := sp+232
abbrev dst : Word := sp+200
abbrev pre (s : MachineState) := b1630 (b1600 s)
def result (s : MachineState) (a : BitVec 256) := b1654 (writeHash (pre s) a)
def upper (raw : BitVec 256) : Word :=
  (Projection.residue (Projection.wordAt raw 2) (Projection.wordAt raw 3) <<< 48) |||
  (Projection.wordAt raw 1 &&& 0xffffffffffff#64)

structure Args (s : MachineState) (l lf tree counter : Nat) (child : BitVec 256) : Prop where
  stack : s.getReg .x2=sp
  layer : s.getReg .x30=.ofNat 64 l
  leaf : s.getReg .x27=.ofNat 64 lf
  treeAt : s.getReg .x18=.ofNat 64 tree
  ctr : s.getReg .x10=.ofNat 64 counter
  w0 : s.getReg .x11=Projection.wordAt child 0
  w1 : s.getReg .x12=Projection.wordAt child 1
  w2 : s.getReg .x13=Projection.wordAt child 2
  w3 : s.getReg .x14=Projection.wordAt child 3
  mask : s.getReg .x20=0xffffffffffff#64
  divisor : s.getReg .x26=36079#64
  factor : s.getReg .x21=22193#64

theorem form {s : MachineState} {l lf tree ctr : Nat} {child : BitVec 256}
    (a : Args s l lf tree ctr child) (hl:l<4) (hf:lf<2^32) (hc:ctr<2^32) :
    hashInput (pre s)=Logical.digestQuery l lf tree ctr child := by
  rw [←DigestMath.frame]
  apply hashInput_eq_qBlock1 (pre s) src
  · change s.getReg .x2+232#64=src;rw [a.stack];rfl
  · rfl
  · decide
  · decide
  all_goals simp [pre,b1600,b1630,b1600Sym.res,b1630Sym.res,Result.toState_getMem,
    Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,
    a.stack,a.layer,a.leaf,a.ctr,a.treeAt,a.w0,a.w1,a.w2,a.w3]
  all_goals first | exact DigestMath.header _ _ _ hl hf hc | rfl

theorem returned (s : MachineState) (ans : BitVec 256) {l lf tree ctr : Nat} {child : BitVec 256}
    (a : Args s l lf tree ctr child) :
    ((result s ans).getReg .x11,(result s ans).getReg .x12)=(Projection.wordAt ans 0,upper ans) := by
  let u:=writeHash (pre s) ans
  have us:u.getReg .x2=sp:=a.stack
  have mask:u.getReg .x20=0xffffffffffff#64:=a.mask
  have fac:u.getReg .x21=22193#64:=a.factor
  have div:u.getReg .x26=36079#64:=a.divisor
  have ret (u : MachineState) :
    ((b1654 u).getReg .x11,(b1654 u).getReg .x12) =
      (u.getMem (u.getReg .x2+200#64),
       ((rv64_remu (rv64_remu (u.getMem (u.getReg .x2+224#64)) (u.getReg .x26)*u.getReg .x21+
          rv64_remu (u.getMem (u.getReg .x2+216#64)) (u.getReg .x26)) (u.getReg .x26)) <<< 48) |||
          (u.getMem (u.getReg .x2+208#64) &&& u.getReg .x20)) := rfl
  change ((b1654 u).getReg .x11,(b1654 u).getReg .x12)=_
  rw [ret,us,mask,fac,div]
  obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words (pre s) ans
  have out:(pre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [a.stack];rfl
  rw [out] at v0 v1 v2 v3
  change (u.getMem dst,((rv64_remu (rv64_remu (u.getMem (dst+24)) 36079#64 * 22193#64+
    rv64_remu (u.getMem (dst+16)) 36079#64) 36079#64) <<< 48) ||| (u.getMem (dst+8) &&& 0xffffffffffff#64))=_
  rw [show u.getMem dst=_ from v0,show u.getMem (dst+8)=_ from v1,
      show u.getMem (dst+16)=_ from v2,show u.getMem (dst+24)=_ from v3,BitVec.add_comm]
  rfl

theorem run (s : MachineState) (l lf tree ctr : Nat) (child : BitVec 256) (a : Args s l lf tree ctr child)
    (pc : s.pc=0x1600#64) (hl:l<4) (hf:lf<2^32) (hc:ctr<2^32) :
    SimRun verifyImage s (qQuery (Logical.digestQuery l lf tree ctr child)) 33
      (fun t ans c=>t=result s ans ∧ t.pc=0x1684#64 ∧
        (t.getReg .x11,t.getReg .x12)=(Projection.wordAt ans 0,upper ans) ∧ c=⟨33,174,1,1⟩) := by
  have b:=b1600_steps s pc (by simp [Result.obligs,b1600Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,sp] <;> decide)
  have st:(b1600 s).getReg .x2=sp:=a.stack
  have d:=b1630_steps (b1600 s) rfl (by simp [Result.obligs,b1630Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;> decide)
  have ps:(pre s).getReg .x10=src:=by change s.getReg .x2+232#64=src;rw [a.stack];rfl
  have pd:(pre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [a.stack];rfl
  have hv:=hashArgumentsValid_of (pre s) src dst 1 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=SimRun.steps_then (b.trans d) (SimRun.of_hash (b1650_fetch (pre s) rfl) rfl hv (form a hl hf hc))
  apply h.then_steps_var (M:=12)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let u:=writeHash (pre s) ans
  have sus:u.getReg .x2=sp:=a.stack
  refine ⟨12,24,result s ans,by decide,?_,rfl,rfl,returned s ans a,rfl⟩
  apply b1654_steps u rfl
  simp [Result.obligs,b1654Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sus,sp] <;> decide

#print axioms form
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.DigestCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure DispatchArgs (s : MachineState) (w tree : Word) (node : ChainModel.Node) (d cap : Nat) extends Frame s tree where
  header : s.getMem source=w
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node
  digit : s.getReg .x5=BitVec.ofNat 64 d
  capAt : s.getReg .x25=BitVec.ofNat 64 cap

def enter (s : MachineState) := b1c74 (b1c70 s)

theorem dispatch (s : MachineState) (pc:s.pc=0x1c70#64) {w tree : Word} {node : ChainModel.Node} {d cap : Nat}
    (a : DispatchArgs s w tree node d cap) (range:d≤cap) (small:cap<2^64) :
    if cap=d then Steps verifyImage s 1 1 (b1c70 s) ∧ (b1c70 s).pc=0x1b94#64
    else Steps verifyImage s 6 9 (enter s) ∧ Invariant (enter s) w tree node (cap-d) := by
  have branch : (b1c70 s).pc=(if !(BitVec.ult (s.getReg .x5) (s.getReg .x25)) then 0x1b94#64 else 0x1c74#64):=rfl
  have tst : BitVec.ult (s.getReg .x5) (s.getReg .x25)=decide (d<cap):=by
    rw [a.digit,a.capAt]
    change decide ((_ : Word).toNat < (_ : Word).toNat)=_
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega : d<2^64)]
  rw [tst] at branch
  have first:=b1c70_steps s pc (by trivial)
  by_cases eq:cap=d
  · rw [if_pos eq];exact ⟨first,by simpa [eq] using branch⟩
  · have lt : d<cap:=by omega
    rw [if_neg eq]
    have whereAt:(b1c70 s).pc=0x1c74#64:=by simpa [lt] using branch
    have steps:=first.trans (b1c74_steps _ whereAt (by trivial))
    refine ⟨steps,⟨⟨a.stack,a.divisor,a.res,a.stride,a.nocapture,a.treeAt,a.zero4,a.zero5,a.zero7⟩,
      ?_,?_,a.header,a.nodeAt⟩⟩
    · rw [if_neg (by omega : ¬cap-d=0)];rfl
    · change s.getReg .x25-s.getReg .x5=_
      rw [a.capAt,a.digit,bv_ofNat_sub range small]

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigitRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def nodeAt (s : MachineState) := s.getReg .x17+s.getReg .x30*s.getReg .x20
def digitAt (s : MachineState) := s.getReg .x16+s.getReg .x30
def capAt (s : MachineState) := s.getReg .x13+(s.getReg .x30 <<< 2)
abbrev addr (s : MachineState) := b1be8 (b1be4 s)
abbrev digit (s : MachineState) := b1bec (addr s)
abbrev node (s : MachineState) := b1bf0 (digit s)
abbrev caps (s : MachineState) := b1c10 (node s)
abbrev finish (s : MachineState) := b1c24 (caps s)

structure Valid (s : MachineState) : Prop where
  opens : s.getReg .x17≠0#64
  byte : accessValid (digitAt s) 1=true
  node0 : accessValid (nodeAt s) 8=true
  node1 : accessValid (nodeAt s+8#64) 8=true
  node2 : accessValid (nodeAt s+16#64) 8=true
  cap : accessValid (capAt s) 4=true

theorem steps (s : MachineState) (p : s.pc=0x1be4#64) (v : Valid s) :
    Steps verifyImage s 12 15 (finish s) := by
  have whereAt:(b1be4 s).pc=0x1be8#64:=by
    change (if s.getReg .x17==0#64 then _ else _)=_
    simp [v.opens,E.eval]
  have stem:=(b1be4_steps s p (by trivial)).trans (b1be8_steps _ whereAt (by trivial))
  have da:(addr s).getReg .x10=digitAt s:=rfl
  have read:=b1bec_steps (addr s) rfl (by rw [da];simpa [signExtend12] using v.byte)
  have tail:=b1bf0_steps (digit s) rfl (by trivial)
  have na:(node s).getReg .x11=nodeAt s:=rfl
  have N:=b1c10_steps (node s) rfl (by
    simp [Result.obligs,b1c10Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,na,v.node0,v.node1,v.node2])
  have ca:(caps s).getReg .x24=capAt s:=rfl
  have C:=b1c24_steps (caps s) rfl (by rw [ca];simpa [signExtend12] using v.cap)
  exact ((((stem.trans read).trans tail).trans N).trans C)

private theorem addr_zero (a : Word) : a+signExtend12 0#12=a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt a.isLt]

theorem values (s : MachineState) :
    (finish s).pc=0x1c28#64 ∧ (finish s).getReg .x5=(s.getByte (digitAt s)).zeroExtend 64 ∧
    (finish s).getReg .x25=(s.getWord32 (capAt s)).zeroExtend 64 ∧
    ((finish s).getReg .x10,(finish s).getReg .x12,(finish s).getReg .x11)=
    (s.getMem (nodeAt s),s.getMem (nodeAt s+8#64),s.getMem (nodeAt s+16#64)) ∧
    (∀ a,(finish s).getMem a=s.getMem a) := by
  refine ⟨rfl,?_,?_,rfl,fun _=>rfl⟩
  · have da:(addr s).getReg .x10=digitAt s:=rfl
    change LoadKind.read (addr s) ((addr s).getReg .x10+signExtend12 0#12) .bu=_
    rw [da,addr_zero]
    rfl
  · have ca:(caps s).getReg .x24=capAt s:=rfl
    change LoadKind.read (caps s) ((caps s).getReg .x24+signExtend12 0#12) .wu=_
    rw [ca,addr_zero]
    rfl

#print axioms steps
#print axioms values
end ShrincsGolfCandidate.Caps2833.Verify.DigitRead
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev setup (s : MachineState) := b1c60 (b1c38 (b1c28 s))
def queryHeader (s : MachineState) := s.getReg .x8+(s.getReg .x30 <<< 24)+(s.getReg .x5 <<< 32)

theorem setup_exec (s : MachineState) (p:s.pc=0x1c28#64) (ss:s.getReg .x2=sp)
    (last:s.getReg .x31=sp+480#64) (noCapture:s.getReg .x19=0#64) :
    Steps verifyImage s 15 18 (setup s) ∧ (setup s).pc=0x1c70#64 := by
  let a:=b1c28 s
  let b:=b1c38 a
  have as':a.getReg .x2=sp:=ss
  have al:a.getReg .x31=sp+480#64:=last
  have first:=b1c28_steps s p (by trivial)
  have store:=b1c38_steps a rfl (by simp [Result.obligs,b1c38Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,as',al,sp] <;> decide)
  refine ⟨(first.trans store).trans (b1c60_steps b rfl (by trivial)),?_⟩
  have nc:(b1c28 s).getReg .x24=0#64:=by
    simp [b1c28,b1c28Sym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  change (if (b1c28 s).getReg .x24==0#64 then _ else _)=_
  rw [nc];rfl

theorem setup_mem (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64) :
   (setup s).getMem source=queryHeader s ∧ (setup s).getMem (source+8)=s.getReg .x14 ∧
   (setup s).getMem (source+32)=0#64 ∧ (setup s).getMem (source+40)=0#64 ∧
   (setup s).getMem (source+56)=0#64 := by
  simp [setup,b1c60,b1c38,b1c28,b1c60Sym.res,b1c38Sym.res,b1c28Sym.res,
    Result.toState_getMem,Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,
    RegFile.get,ss,last,source,sp,queryHeader] <;>rfl

theorem setup_args (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64)
    (noCapture:s.getReg .x19=0#64) (div:s.getReg .x21=36079#64) (res:s.getReg .x7=22193#64)
    (stride:s.getReg .x22=0x100000000#64) (d cap : Nat) (dig:s.getReg .x5=.ofNat 64 d)
    (limit:s.getReg .x25=.ofNat 64 cap) :
    DispatchArgs (setup s) (queryHeader s) (s.getReg .x14) (s.getReg .x10,s.getReg .x12,s.getReg .x11) d cap := by
  obtain ⟨header,tree,z4,z5,z7⟩:=setup_mem s ss last
  have nc:(b1c28 s).getReg .x24=0#64:=by
    simp [b1c28,b1c28Sym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  exact ⟨⟨ss,div,res,stride,nc,tree,z4,z5,z7⟩,header,rfl,dig,limit⟩

#print axioms setup_exec
#print axioms setup_args
end ShrincsGolfCandidate.Caps2833.Verify.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open Forest.Physical Forest.Physical.Outer Forest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

private theorem packMiddle (y q : Word) :
    (((y <<< 16) >>> 16) ||| ((q <<< 51) >>> 3)).toNat
      = y.toNat%2^48+(q.toNat%8192)*2^48 := by
  have low : ((y <<< 16) >>> 16).toNat=y.toNat%2^48 := bv_shl_shr_toNat y 16 (by decide)
  rw [BitVec.toNat_or,low,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have high : (q.toNat*2^51%2^64)/2^3=(q.toNat%8192) <<< 48 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [high,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]

theorem projected_merkle (raw : BitVec 256) :
    let a:=wordAt raw 0; let b:=wordAt raw 1
    let q:=residue (wordAt raw 2) (wordAt raw 3)
    a=nodeLo (project true raw) ∧
    (((b <<< 16) >>> 16) ||| ((q <<< 51) >>> 3))=mid (project true raw) true ∧
    q>>>13=hp (project true raw) true := by
  dsimp only
  have residueEq : (residue (wordAt raw 2) (wordAt raw 3)).toNat=raw.toNat/2^128%36079 := by
    rw [residue_value,high_halves]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo,project,if_true,BitVec.toNat_ofNat,wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [packMiddle,residueEq]
    simp only [mid,project,if_true,BitVec.toNat_ofNat,wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,residueEq,Nat.shiftRight_eq_div_pow,hp,project,if_true,BitVec.toNat_ofNat]
    let v := raw.toNat/2^128%36079
    let l := raw.toNat%2^112
    have vl : v<36079 := Nat.mod_lt _ (by decide)
    have ll : l<2^112 := Nat.mod_lt _ (by decide)
    change v/8192=(l+2^112*v)/2^125%2^64
    have part : (l+2^112*v)/2^112=v := by omega
    rw [show 2^125=2^112*8192 by decide,← Nat.div_div_eq_div_mul,part,Nat.mod_eq_of_lt (by omega)]
#print axioms projected_merkle
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end
