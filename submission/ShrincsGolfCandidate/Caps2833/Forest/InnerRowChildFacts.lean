import ShrincsGolfCandidate.Caps2833.Forest.PrefixSupport
import ShrincsGolfCandidate.Caps2833.Forest.GuardProject
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Body00
import ShrincsGolfCandidate.Caps2833.Forest.OnPathTailFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def reqChanges : List Reg := [.x5,.x7,.x10,.x11,.x12]
def projChanges : List Reg := [.x10,.x11,.x12,.x14,.x15,.x16,.x18,.x20,.x22,.x26,.x30]

theorem request_keep (s : MachineState) (x : BitVec 256) : RegsPreserved reqChanges s (writeHash (ChildRequest.ready s) x) := by
  intro r hr;rw [writeHash_getReg]
  exact SymState.regsPreserved (st:=ChildRequest.machine.res.st) (by decide) s _ r hr

theorem request_saved (s : MachineState) (x : BitVec 256) (sp : s.getReg .x2=forestSp) :
    MemEqOutside [(0xdffef8,0xdfff98)] s (writeHash (ChildRequest.ready s) x) := by
  have st : MemEqOutside [(0xdffef8,0xdfff98)] s (ChildRequest.ready s) := stack_frame s ChildRequest.machine.res.st _ _ sp _ _ (by decide +kernel)
  have out := (ChildRequest.regs s sp).2.2.2.2
  apply st.trans
  intro a ha
  have far:=ha (0xdffef8,0xdfff98) (by simp)
  apply writeHash_getMem_ne <;>rw [out] <;>intro e <;>rw [e] at far <;>norm_num at far

theorem request_seven (s : MachineState) (x : BitVec 256) :
    (writeHash (ChildRequest.ready s) x).getReg .x7=s.getReg .x1+0xfffffffffffffffb#64 := by
  rw [writeHash_getReg];rfl

theorem projection_keep (s : MachineState) : RegsPreserved projChanges s (ChildProject.after s) :=
  SymState.regsPreserved (by decide) s _

private theorem finite (r : Fin 12) :
    let depth:=word (rowDepth r)
    let guard:=BinOp.eval .or (BinOp.eval .sltu (word r.val+0xfffffffffffffffb#64) 1) (word (if r.val=11 then 1 else 0))
    let k:=depth+0xffffffffffffffff#64
    (k <<< 32) >>> 32=word (level r 0) ∧ (k <<< 32) >>> 12=word (level r 0*2^20) ∧
    BinOp.eval .mul guard 24=word (24*(guarded r).toNat) ∧ k=word (rowDepth r-1) := by
  fin_cases r <;> decide +kernel

theorem control (s : MachineState) (r : Fin 12) (own : Nat)
    (flag : s.getReg .x7=word r.val+0xfffffffffffffffb#64) (last : s.getReg .x31=word (if r.val=11 then 1 else 0))
    (depth : s.getReg .x30=word (rowDepth r)) (step : s.getReg .x21=24#64)
    (ptr : s.getReg .x18=openAddr (offset r)) (t : s.getReg .x20=word (256*r.val+4096*own))
    (pre : s.getReg .x28=word (12+256*r.val)) (owner : s.getReg .x26=word (4096*own)) :
    let a:=ChildProject.after s
    a.getReg .x18=openAddr (offset r+(guarded r).toNat) ∧ a.getReg .x20=word (16+(256*r.val+4096*own)) ∧
    a.getReg .x26=word (12+(256*r.val+4096*own)+level r 0*2^20) ∧
    a.getReg .x30=word (rowDepth r-1) ∧ a.getReg .x22=word (level r 0) := by
  obtain ⟨km,sh,g,k⟩:=finite r
  have prod : BinOp.eval .mul (BinOp.eval .or (BinOp.eval .sltu (s.getReg .x7) 1) (s.getReg .x31)) (s.getReg .x21)
    =word (24*(guarded r).toNat) := by rw [flag,last,step];exact g
  have add18 : s.getReg .x18+word (24*(guarded r).toNat)=openAddr (offset r+(guarded r).toNat) := by
    rw [ptr,←BitVec.ofNat_add];congr 1;omega
  have add20 : s.getReg .x20+16#64=word (16+(256*r.val+4096*own)) := by
    rw [t,←BitVec.ofNat_add];congr 1;omega
  have add26 : s.getReg .x28+word (level r 0*2^20)+s.getReg .x26=word (12+(256*r.val+4096*own)+level r 0*2^20) := by
    rw [pre,owner,←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · change s.getReg .x18+BinOp.eval .mul (BinOp.eval .or (BinOp.eval .sltu (s.getReg .x7) 1) (s.getReg .x31)) (s.getReg .x21)=_
    rw [prod,add18]
  · exact add20
  · change s.getReg .x28+(((s.getReg .x30+0xffffffffffffffff#64) <<< 32) >>> 12)+s.getReg .x26=_
    rw [depth,sh,add26]
  · change s.getReg .x30+0xffffffffffffffff#64=_;rw [depth,k]
  · change ((s.getReg .x30+0xffffffffffffffff#64) <<< 32) >>> 32=_;rw [depth,km]
#print axioms request_saved
#print axioms control
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Base (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  row : s.getReg .x1=word r.val
  capPtr : s.getReg .x8=capAddr d.route r
  digitPtr : s.getReg .x29=word (0x1b009c+5*r.val)
  leaf : s.getReg .x6=word (d.leaves r)
  openPtr : s.getReg .x18=openAddr (offset r)
  own : s.getReg .x26=word (4096*ownerAt d r)
  depth : s.getReg .x30=word (rowDepth r)
  last : s.getReg .x31=word (if r.val=11 then 1 else 0)
  seed : s.getReg .x22=word (4+256*r.val)
  prefixBase : s.getReg .x28=word (12+256*r.val)
  saved : s.getMem (forestSp+32)=word (4+256*r.val)
  node : NodeAt s cur

structure Input (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur g : Nat) (s : MachineState) : Prop extends Base d m r cur s where
  address : s.pc=0x2d04#64
  base : s.getReg .x20=word (tag d r)
  request : s.getReg .x5=word (8+tag d r+d.leaves r*2^20)
  guard : GuardLoop.represented s g

abbrev tempRegs : List Reg := [.x5,.x7,.x10,.x11,.x12,.x19,.x20]
abbrev littleFrame := MemEqOutside [(0xdffef8,0xdfff98)]
theorem larger {s t : MachineState} (mem : littleFrame s t) : workFrame s t := by
  intro q h;apply mem;intro rng hr;rcases List.mem_singleton.mp hr with rfl
  have far:=h (0xdffeb0,0xdfff98) (by simp);dsimp only at *;omega
theorem guard_little {s t : MachineState} (mem : GuardLoop.workFrame s t) : littleFrame s t := by
  intro q h;apply mem;intro rng hr;rcases List.mem_singleton.mp hr with rfl
  have far:=h (0xdffef8,0xdfff98) (by simp);dsimp only at *;omega
theorem row_limits (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (r : Fin 12) :
    d.leaves r<16 ∧ ownerAt d r<256 ∧ (guarded r=true → d.digits r (rowDepth r)≤cap d r (rowDepth r) ∧ cap d r (rowDepth r)≤16) := by
  have lim:=decoded_limits _ _ hit
  have l:=lim.2.1 r
  have o:=owner_path d lim.1 lim.2.1 r
  have shape : ∀u : Bool, ∀j : Fin 12, 2^(rowDepth j)≤16 ∧ Count.owners u j.val≤256 ∧
      (guarded j=true → rowDepth j<(rowCaps u j).length ∧ (rowCaps u j)[rowDepth j]?.getD 0≤16) := by decide +kernel
  obtain ⟨hl,ho,hg⟩:=shape d.route r
  rw [owner_count] at o
  exact ⟨l.trans_le hl,o.trans_le ho,fun g=>⟨(decoded_digits raw d hit r).1 _ (hg g).1,(hg g).2⟩⟩

#print axioms row_limits
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem child_run (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur g : Nat) (s : MachineState) (pr : Input d m r cur g s) :
    SimRun verifyImage s (qQuery (nodeQuery (Address.flat d.position) (8+tag d r+d.leaves r*2^20) g cur false)) 41
    (fun t ans fee=> LevelAt d m r 0 (project false ans) t ∧ littleFrame s t ∧ fee.cycles≤56+ORACLE_QUERY_RISCV_CYCLES ∧ fee.calls=1 ∧ fee.blocks=1) := by
  obtain ⟨lx,ly,lh⟩:=pr.guard
  obtain ⟨cx,cy,ch⟩:=pr.node
  have req:=ChildRequest.run s pr.address pr.fixed.stack pr.fixed.cursor _ _ _ _ pr.data.decoded.position pr.request lx ly lh cx cy ch
  apply req.then_steps_var (M:=26)
  rintro a ans fee ⟨rfl,rfl⟩ _
  let a:=writeHash (ChildRequest.ready s) ans
  let t:=ChildProject.after a
  have R:=request_keep s ans
  have F:=request_saved s ans pr.fixed.stack
  have z:=ChildRequest.regs s pr.fixed.stack
  have ap : a.pc=0x2d40#64:=by rw [show a.pc=(ChildRequest.ready s).pc+4#64 from writeHash_pc ..,z.1];rfl
  have asp := (R .x2 (by decide)).trans pr.fixed.stack
  have G:=writeHash_getMem_words (ChildRequest.ready s) ans
  rw [z.2.2.2.2] at G
  have node : NodeAt t (project false ans) := ChildProject.node a ans asp ((R _ (by decide)).trans pr.fixed.modulus)
    ((R _ (by decide)).trans pr.fixed.across) ((R _ (by decide)).trans pr.fixed.sliceMask) G.1 G.2.1 G.2.2.1 G.2.2.2
  obtain ⟨opening,pair,chain,depth,k⟩:=control a r (ownerAt d r) (by rw [request_seven,pr.row]) ((R _ (by decide)).trans pr.last)
    ((R _ (by decide)).trans pr.depth) ((R _ (by decide)).trans pr.fixed.stride) ((R _ (by decide)).trans pr.openPtr)
    ((R _ (by decide)).trans pr.base) ((R _ (by decide)).trans pr.prefixBase) ((R _ (by decide)).trans pr.own)
  have both : RegsPreserved [.x5,.x7,.x10,.x11,.x12,.x14,.x15,.x16,.x18,.x20,.x22,.x26,.x30] s t :=
    R.trans (projection_keep a) (by decide) (by decide)
  have frame : littleFrame s t:= fun q h=>(ChildProject.mem a q).trans (F q h)
  have keep : ∀j∈headerRegs,t.getReg j=s.getReg j := by
    intro j h;apply both;revert h;cases j <;>decide
  have saved : t.getMem (forestSp+32)=word (4+256*r.val):=(frame _ (by decide)).trans pr.saved
  exact ⟨26,_,t,le_rfl,ChildProject.steps a ap asp,⟨pr.fixed.keep keep (larger frame),pr.data.keep (larger frame),
    ChildProject.following _,(both _ (by decide)).trans pr.row,(both _ (by decide)).trans pr.capPtr,
    (both _ (by decide)).trans pr.digitPtr,(both _ (by decide)).trans pr.leaf,opening,pair,chain,depth,k,
    (both _ (by decide)).trans pr.prefixBase,saved,node⟩,frame,by have:=ChildProject.cost;change 14+130+ChildProject.machine.res.cycles≤56+130;omega,rfl,rfl⟩
#print axioms child_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem choose_guard (r : Fin 12) (s : MachineState) (p : s.pc=0x2c14#64) (sp : s.getReg .x2=forestSp)
    (test : s.getReg .x10=word r.val) (eleven : s.getReg .x11=11#64) (seed : s.getReg .x22=word (4+256*r.val)) :
    ∃t k,Steps verifyImage s k k t ∧ k≤4 ∧ t.pc=(if guarded r then 0x2c24#64 else 0x2ce4#64) ∧
       t.getMem (forestSp+32)=word (4+256*r.val) ∧ RegsPreserved [.x11] s t ∧ workFrame s t := by
  let a:=b2c14 s
  have A:=b2c14_steps s p (stackValid_sound s _ sp _ (by decide +kernel))
  have write : a.getMem (forestSp+32)=word (4+256*r.val) := by
    change memEval s b2c14Sym.res.st.mem (forestSp+32)=_
    exact (savedAt_sound s forestSp (forestSp+32) sp _ _ (by decide +kernel)).trans seed
  have frame : workFrame s a:=stack_frame s b2c14Sym.res.st _ _ sp _ _ (by decide +kernel)
  have cond : ∀j : Fin 12,(word j.val==11#64)=decide (j.val=11) ∧ (word j.val != 5#64)=decide (j.val≠5) := by decide +kernel
  have pcA : a.pc=(if r.val=11 then 0x2c24#64 else 0x2c1c#64) := by
    change (if (s.getReg .x10==s.getReg .x11) then 0x2c24#64 else 0x2c1c#64)=_
    rw [test,eleven,(cond r).1];simp
  by_cases z : r.val=11
  · exact ⟨a,2,A,by decide,by simpa [guarded,z] using pcA,write,SymState.regsPreserved (by decide) s _,frame⟩
  · let t:=b2c1c a
    have B:=b2c1c_steps a (by simpa [z] using pcA) (by trivial)
    refine ⟨t,4,A.trans B,by decide,?_,write,?_,frame⟩
    · change (if (s.getReg .x10 != 5#64) then 0x2ce4#64 else 0x2c24#64)=_
      rw [test,(cond r).2];by_cases h:r.val=5 <;>simp [guarded,z,h]
    · intro j h;cases j <;>first|exact False.elim (h (by decide))|rfl
#print axioms choose_guard
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem Base.keep {d : Decoded} {m : Wire.Material} {r : Fin 12} {cur : Nat} {s t : MachineState}
    (pr : Base d m r cur s) (reg : RegsPreserved tempRegs s t) (mem : littleFrame s t) : Base d m r cur t := by
  have preserve : ∀j∈headerRegs,t.getReg j=s.getReg j:=by intro j h;apply reg;revert h;cases j <;>decide
  exact ⟨pr.fixed.keep preserve (larger mem),pr.data.keep (larger mem),(reg _ (by decide)).trans pr.row,
    (reg _ (by decide)).trans pr.capPtr,(reg _ (by decide)).trans pr.digitPtr,(reg _ (by decide)).trans pr.leaf,
    (reg _ (by decide)).trans pr.openPtr,(reg _ (by decide)).trans pr.own,(reg _ (by decide)).trans pr.depth,
    (reg _ (by decide)).trans pr.last,(reg _ (by decide)).trans pr.seed,(reg _ (by decide)).trans pr.prefixBase,
    (mem _ (by decide)).trans pr.saved,(reg _ (by decide)).trans pr.node.1,(reg _ (by decide)).trans pr.node.2.1,
    (reg _ (by decide)).trans pr.node.2.2⟩

theorem plain (s : MachineState) (p : s.pc=0x2ce4#64) :
    ∃t,Steps verifyImage s 3 3 t ∧ t.pc=0x2cf0#64 ∧ GuardLoop.represented t 0 ∧ RegsPreserved tempRegs s t ∧ ∀q,t.getMem q=s.getMem q :=
  ⟨_,b2ce4_steps s p (by trivial),rfl,⟨rfl,rfl,rfl⟩,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

theorem continue_child (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur g : Nat) (s : MachineState)
    (p : s.pc=0x2cf0#64) (pr : Base d m r cur s) (guard : GuardLoop.represented s g) :
    ∃t,Steps verifyImage s 5 5 t ∧ Input d m r cur g t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2cf0 s
  have reg : RegsPreserved [.x5,.x20] s t:=SymState.regsPreserved (by decide) s _
  have mem : ∀q,t.getMem q=s.getMem q:=fun _=>rfl
  have limb (n shift : Nat) : word n <<< shift=word (n*2^shift) := by
    apply BitVec.eq_of_toNat_eq;simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]
  have v : t.getReg .x20=word (tag d r) := by
    change s.getReg .x26+(s.getReg .x1 <<< 8)=_
    rw [pr.own,pr.row,limb,←BitVec.ofNat_add];congr 1;unfold tag;omega
  have w : t.getReg .x5=word (8+tag d r+d.leaves r*2^20) := by
    change (t.getReg .x20+(s.getReg .x6 <<< 20))+8#64=_
    rw [v,pr.leaf,limb,←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega
  exact ⟨t,b2cf0_steps s p (by trivial),⟨pr.keep (reg.mono (by decide)) (fun q _=>mem q),rfl,v,w,
    (reg _ (by decide)).trans guard.1,(reg _ (by decide)).trans guard.2.1,(reg _ (by decide)).trans guard.2.2⟩,mem⟩
#print axioms continue_child
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem E8 (n : Nat) (small : n≤16) : (BitVec.ofNat 8 n).zeroExtend 64=word n := by
  apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,word];omega

theorem limits_read (d : Decoded) (m : Wire.Material) (r : Fin 12) (s : MachineState) (p : s.pc=0x2c24#64)
    (data : DataAt d m s) (caps : s.getReg .x8=capAddr d.route r) (dig : s.getReg .x29=word (0x1b009c+5*r.val))
    (depth : s.getReg .x30=word (rowDepth r)) (cl : cap d r (rowDepth r)≤16) (dl : d.digits r (rowDepth r)≤16) :
    ∃t,Steps verifyImage s 4 4 t ∧ t.pc=0x2c34#64 ∧ t.getReg .x7=word (cap d r (rowDepth r)) ∧
       t.getReg .x19=word (d.digits r (rowDepth r)) ∧ RegsPreserved [.x7,.x10,.x19] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2c24 s
  let b:=b2c28 a
  let c:=b2c2c b
  let t:=b2c30 c
  have as : a.getReg .x10=capAddr d.route r+word (rowDepth r):=by change s.getReg .x8+s.getReg .x30=_;rw [caps,depth]
  have cs : c.getReg .x10=0x1b009c#64+word (5*r.val+rowDepth r):=by
    change s.getReg .x29+s.getReg .x30=_;rw [dig,depth,←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega
  have locations : ∀u : Bool, ∀j : Fin 12, rowDepth j<5 ∧ accessValid (capAddr u j+word (rowDepth j)) 1=true ∧
       accessValid (0x1b009c#64+word (5*j.val+rowDepth j)) 1=true := by decide +kernel
  obtain ⟨kd,ac,ad⟩:=locations d.route r
  let k : Fin 5:=⟨rowDepth r,kd⟩
  have A:=b2c24_steps s p (by trivial)
  have B:=b2c28_steps a (by rfl) (by change accessValid (a.getReg .x10+0#64) 1=true;rw [BitVec.add_zero,as,ac])
  have C:=b2c2c_steps b (by rfl) (by trivial)
  have T:=b2c30_steps c (by rfl) (by change accessValid (c.getReg .x10+0#64) 1=true;rw [BitVec.add_zero,cs,ad])
  refine ⟨t,((A.trans B).trans C).trans T,rfl,?_,?_,?_,fun _=>rfl⟩
  · change (s.getByte (a.getReg .x10+0#64)).zeroExtend 64=_
    rw [BitVec.add_zero,as,data.caps r k];exact E8 _ cl
  · change (s.getByte (c.getReg .x10+0#64)).zeroExtend 64=_
    rw [BitVec.add_zero,cs,data.decoded.digits r k];exact E8 _ dl
  · intro j h;cases j <;>first|exact False.elim (h (by decide))|rfl

theorem acquire (a : Word) (node capN digit : Nat) (s : MachineState) (p : s.pc=0x2c34#64) (ptr : s.getReg .x18=a)
    (caps : s.getReg .x7=word capN) (value : s.getReg .x19=word digit) (cd : digit≤capN) (small : capN≤16)
    (data : NodeMem s a node) (safe : accessValid a 8=true ∧ accessValid (a+8) 8=true ∧ accessValid (a+16) 8=true) :
    ∃t,Steps verifyImage s 5 5 t ∧ t.pc=(if digit=0 then 0x2cf0#64 else 0x2c48#64) ∧ t.getReg .x5=word (capN-digit) ∧
       GuardLoop.represented t node ∧ RegsPreserved [.x5,.x10,.x11,.x12] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2c34 s
  have E:= b2c34_steps s p (by simp [Result.obligs,b2c34Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,safe];exact ⟨safe.2.2,safe.2.1⟩)
  have facts : ∀c d : Fin 17,d.val≤c.val →
      word c.val-word d.val=word (c.val-d.val) ∧
      (!BitVec.ult (word (c.val-d.val)) (word c.val))=decide (d.val=0) := by decide +kernel
  obtain ⟨sub,cmp⟩:=facts ⟨capN,by omega⟩ ⟨digit,by omega⟩ cd
  have start : t.getReg .x5=word (capN-digit):=by change s.getReg .x7-s.getReg .x19=_;rw [caps,value,sub]
  refine ⟨t,E,?_,start,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if !BitVec.ult (t.getReg .x5) (s.getReg .x7) then 0x2cf0#64 else 0x2c48#64)=_
    rw [start,caps,cmp];simp
  · obtain ⟨l,m,h⟩:=data;refine ⟨?_,?_,?_⟩
    · change s.getMem (s.getReg .x18)=_;rw [ptr];exact l
    · change s.getMem (s.getReg .x18+8#64)=_;rw [ptr];exact m
    · change s.getMem (s.getReg .x18+16#64)=_;rw [ptr];exact h
#print axioms acquire
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem tag_start (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur n : Nat) (nn : n≤16)
    (s : MachineState) (p : s.pc=0x2c48#64) (pr : Base d m r cur s) (first : s.getReg .x5=word n) :
    ∃t,Steps verifyImage s 7 7 t ∧ t.pc=0x2c64#64 ∧ GuardLoop.Fixed t (Address.flat d.position) ∧
       t.getReg .x20=word (4+tag d r+d.leaves r*2^20+n*2^24) ∧ RegsPreserved [.x5,.x7,.x20] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2c48 s
  have reg : RegsPreserved [.x5,.x7,.x20] s t:=SymState.regsPreserved (by decide) s _
  have small : ∀j : Fin 17,((word j.val <<< 32) >>> 8)=word (j.val*2^24) := by decide +kernel
  have ls : word (d.leaves r) <<< 20=word (d.leaves r*2^20) := by
    apply BitVec.eq_of_toNat_eq;simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]
  refine ⟨t,b2c48_steps s p (by trivial),rfl,⟨(reg _ (by decide)).trans pr.fixed.stack,
    (reg _ (by decide)).trans pr.fixed.cursor,pr.data.decoded.position,(reg _ (by decide)).trans pr.fixed.modulus,
    (reg _ (by decide)).trans pr.fixed.across,(reg _ (by decide)).trans pr.fixed.sliceMask,rfl⟩,?_,reg,fun _=>rfl⟩
  change (s.getReg .x22+(s.getReg .x6 <<< 20)+s.getReg .x26)+((s.getReg .x5 <<< 32) >>> 8)=_
  rw [pr.seed,pr.leaf,ls,pr.own,first,show (word n <<< 32) >>> 8=word (n*2^24) from small ⟨n,by omega⟩,
    ←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;unfold tag;omega

def G (d : Decoded) (r : Fin 12) := d.digits r (rowDepth r)
def C (d : Decoded) (r : Fin 12) := cap d r (rowDepth r)
abbrev opening (d : Decoded) (m : Wire.Material) (r : Fin 12) := openWord d m (offset r)

theorem guard_read (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat)
    (s : MachineState) (p : s.pc=0x2c24#64) (pr : Base d m r cur s) (bd : G d r≤C d r) (capN : C d r≤16) :
    ∃t,Steps verifyImage s 9 9 t ∧ t.pc=(if G d r=0 then 0x2cf0#64 else 0x2c48#64) ∧
       Base d m r cur t ∧ GuardLoop.represented t (opening d m r) ∧ t.getReg .x19=word (G d r) ∧
       t.getReg .x5=word (C d r-G d r) ∧ ∀q,t.getMem q=s.getMem q := by
  obtain ⟨a,A,pa,cap,dig,ra,ma⟩:=limits_read d m r s p pr.data pr.capPtr pr.digitPtr pr.depth capN (bd.trans capN)
  have room : ∀j : Fin 12,offset j<49 ∧ accessValid (openAddr (offset j)) 8=true ∧
      accessValid (openAddr (offset j)+8) 8=true ∧ accessValid (openAddr (offset j)+16) 8=true := by decide +kernel
  have fa:=pr.keep (ra.mono (by decide)) (fun q _=>ma q)
  have slot:=fa.data.openings ⟨offset r,(room r).1⟩
  obtain ⟨t,T,pt,start,g,rt,mt⟩:=acquire _ (opening d m r) (C d r) (G d r) a pa fa.openPtr cap dig bd capN slot (room r).2
  exact ⟨t,A.trans T,pt,fa.keep (rt.mono (by decide)) (fun q _=>mt q),g,(rt _ (by decide)).trans dig,start,fun q=>(mt q).trans (ma q)⟩
#print axioms guard_read
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev guardProgram (d : Decoded) (m : Wire.Material) (r : Fin 12) := chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
  (Address.flat d.position) (4+tag d r+d.leaves r*2^20) 24 (C d r-G d r) (opening d m r) (G d r)

def AtGuardEnd (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s t : MachineState) (x : Nat) : Prop :=
  Base d m r cur t ∧ t.pc=0x2cf0#64 ∧ GuardLoop.represented t x ∧ littleFrame s t

theorem guard_run (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat)
    (s : MachineState) (p : s.pc=0x2c24#64) (pr : Base d m r cur s) (bd : G d r≤C d r) (capN : C d r≤16) :
    SimRun verifyImage s (guardProgram d m r) (17+31*G d r) (fun t x c=>AtGuardEnd d m r cur s t x ∧
      c.cycles≤17+172*G d r ∧ c.calls=G d r ∧ c.blocks=G d r) := by
  obtain ⟨u,U,pu,bu,op,digit,first,mem⟩:=guard_read d m r cur s p pr bd capN
  by_cases z : G d r=0
  · rw [if_pos z] at pu
    unfold guardProgram;rw [z];change SimRun verifyImage s (pure (opening d m r)) _ _
    apply (SimRun.of_steps_val (opening d m r) U).conseq (by omega)
    rintro t x c ⟨rfl,rfl,rfl⟩ _;exact ⟨⟨bu,pu,op,fun q _=>mem q⟩,by simp [z],by simp [z],by simp [z]⟩
  · rw [if_neg z] at pu
    obtain ⟨a,A,pa,env,request,reg,ma⟩:=tag_start d m r cur (C d r-G d r) (by omega) u pu bu first
    have dA : a.getReg .x19=word (G d r):=(reg _ (by decide)).trans digit
    have gA : GuardLoop.represented a (opening d m r):=⟨(reg _ (by decide)).trans op.1,(reg _ (by decide)).trans op.2.1,(reg _ (by decide)).trans op.2.2⟩
    have bA:=bu.keep (reg.mono (by decide)) (fun q _=>ma q)
    have chain := GuardLoop.chain (Address.flat d.position) (4+tag d r+d.leaves r*2^20) (G d r) (C d r-G d r) (opening d m r) a
      (by omega) env (by simpa [GuardLoop.guardPC,z] using pa) dA request gA
    have endRun:=chain.then_steps_var (M:=1) (Q:=fun t x c => AtGuardEnd d m r cur a t x ∧
      c.cycles=172*G d r+1 ∧ c.calls=G d r ∧ c.blocks=G d r) (by
        rintro b x c ⟨pb,_,val,fb,rb,rfl⟩ _
        have bc:=bA.keep (rb.mono (by decide)) (guard_little fb)
        let t:=b2ce0 b
        have T:=b2ce0_steps b pb (by trivial)
        have rt : RegsPreserved [] b t:=SymState.regsPreserved (by decide) b _
        have mt : littleFrame b t:=fun _ _=>rfl
        exact ⟨1,1,t,le_rfl,T,⟨bc.keep (rt.mono (by decide)) mt,rfl,val,(guard_little fb).trans mt⟩,rfl,rfl,rfl⟩)
    apply (SimRun.steps_then (U.trans A) endRun).conseq (by omega)
    rintro t x fee ⟨c,⟨⟨bt,pt,vt,mt⟩,cost,calls,blocks⟩,_,rfl⟩ _
    exact ⟨⟨bt,pt,vt,fun q h=>(mt q h).trans ((ma q).trans (mem q))⟩,by change 16+c.cycles≤_;omega,by simpa only [ExecCost.add,Nat.zero_add] using calls,by simpa only [ExecCost.add,Nat.zero_add] using blocks⟩
#print axioms guard_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def lookupChanges : List Reg := [.x1,.x8,.x10,.x11,.x12,.x29]
theorem setup_shapes (d : Decoded) (r : Fin 12) (s : MachineState) (p : s.pc=0x2ba0#64)
    (sp : s.getReg .x2=forestSp) (row : s.getReg .x10=word r.val) (route : s.getReg .x11=word d.route.toNat)
    (shapes : s.getMem (forestSp+16#64)=0xffd726#64) :
    ∃t,Steps verifyImage s 6 9 t ∧ t.pc=0x2bb8#64 ∧ t.getReg .x1=word r.val ∧
       t.getReg .x10=word (0xffd726+12*d.route.toNat+r.val) ∧ RegsPreserved [.x1,.x10,.x11] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2ba0 s
  have E := b2ba0_steps s p (stackValid_sound s _ sp _ (by decide +kernel))
  have scal : ∀u : Bool, ∀j : Fin 12,(0xffd726#64+word j.val)+(word u.toNat*12#64)=word (0xffd726+12*u.toNat+j.val) := by decide +kernel
  refine ⟨t,E,rfl,row,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (s.getMem (s.getReg .x2+16#64)+s.getReg .x10)+(s.getReg .x11*12#64)=_
  rw [sp,shapes,row,route];exact scal d.route r

theorem setup_base (d : Decoded) (r : Fin 12) (s : MachineState) (p : s.pc=0x2bbc#64)
    (sp : s.getReg .x2=forestSp) (row : s.getReg .x1=word r.val) (shapeV : s.getReg .x10=word (shape d.route r))
    (caps : s.getMem (forestSp+8#64)=0xffd708#64) (digits : s.getMem (forestSp+24#64)=0x1b009c#64) :
    ∃t,Steps verifyImage s 8 8 t ∧ t.pc=0x2bdc#64 ∧ t.getReg .x11=word (4*r.val) ∧
      t.getReg .x8=capAddr d.route r ∧ t.getReg .x29=word (0x1b009c+5*r.val) ∧
      RegsPreserved [.x8,.x10,.x11,.x12,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2bbc s
  have E:= b2bbc_steps s p (stackValid_sound s _ sp _ (by decide +kernel))
  have ar : ∀u : Bool, ∀j : Fin 12,
      (word j.val <<< 2)=word (4*j.val) ∧ (0xffd708#64+word (shape u j))+(word (shape u j) <<< 2)=capAddr u j ∧
      (word j.val <<< 2)+word j.val+0x1b009c#64=word (0x1b009c+5*j.val) := by decide +kernel
  have tab:=ar d.route r
  refine ⟨t,E,rfl,?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change s.getReg .x1 <<< 2=_;rw [row,tab.1]
  · change (s.getMem (s.getReg .x2+8#64)+s.getReg .x10)+(s.getReg .x10 <<< 2)=_
    rw [sp,caps,shapeV,tab.2.1]
  · change (s.getReg .x1 <<< 2)+s.getReg .x1+s.getMem (s.getReg .x2+24#64)=_
    rw [sp,digits,row,tab.2.2]

theorem lookup (d : Decoded) (m : Wire.Material) (r : Fin 12) (s : MachineState)
    (p : s.pc=0x2b9c#64) (fixed : Header s) (data : DataAt d m s) (index : s.getReg .x10=word r.val) :
    ∃t,Steps verifyImage s 16 19 t ∧ t.pc=0x2bdc#64 ∧ t.getReg .x1=word r.val ∧ t.getReg .x11=word (4*r.val) ∧
      t.getReg .x8=capAddr d.route r ∧ t.getReg .x29=word (0x1b009c+5*r.val) ∧
      RegsPreserved lookupChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2b9c s
  have addr : s.getReg .x9+signExtend12 3888#12=0x1b0008#64:=by rw [fixed.cursor];rfl
  have A:=b2b9c_steps s p (by rw [addr];decide)
  have pA : a.pc=0x2ba0#64:=by change s.pc+4=_;rw [p];rfl
  have ra : RegsPreserved [.x11] s a:=by intro j h;cases j <;>first|exact False.elim (h (by decide))|rfl
  have av : a.getReg .x11=word d.route.toNat := by
    change (s.getWord32 (s.getReg .x9+signExtend12 3888#12)).zeroExtend 64=_
    rw [addr];have rr : s.getWord32 0x1b0008#64=.ofNat 32 d.route.toNat:=data.decoded.route
    rw [rr];cases d.route <;>rfl
  obtain ⟨b,B,pB,ir,ba,rb,mb⟩:=setup_shapes d r a pA fixed.stack index av fixed.shapes
  let c:=b2bb8 b
  have E : ∀u : Bool,∀j : Fin 12,accessValid (word (0xffd726+12*u.toNat+j.val)) 1=true ∧
    (BitVec.ofNat 8 (shape u j)).zeroExtend 64=word (shape u j) := by decide +kernel
  have baddr : b.getReg .x10+signExtend12 0#12=word (0xffd726+12*d.route.toNat+r.val):=by change b.getReg .x10+0#64=_;rw [BitVec.add_zero,ba]
  have C:=b2bb8_steps b pB (by rw [baddr];exact (E d.route r).1)
  have rc : RegsPreserved [.x10] b c:=by intro j h;cases j <;>first|exact False.elim (h (by decide))|rfl
  have cs : c.getReg .x10=word (shape d.route r) := by
    change (b.getByte (b.getReg .x10+signExtend12 0#12)).zeroExtend 64=_
    rw [baddr];unfold MachineState.getByte;rw [mb];change (s.getByte _).zeroExtend 64=_;rw [data.shapes];exact (E d.route r).2
  obtain ⟨t,T,pt,i11,i8,i29,rt,mt⟩:=setup_base d r c (by change b.pc+4=_;rw [pB];rfl) ((rc .x2 (by decide)).trans ((rb .x2 (by decide)).trans ((ra .x2 (by decide)).trans fixed.stack))) ir cs
    ((mb _).trans fixed.caps) ((mb _).trans fixed.digits)
  have ab : RegsPreserved lookupChanges s b:=ra.trans rb (by decide) (by decide)
  have abc : RegsPreserved lookupChanges s c:=ab.trans rc (by decide) (by decide)
  exact ⟨t,((A.trans B).trans C).trans T,pt,(rt _ (by decide)).trans ir,i11,i8,i29,
    abc.trans rt (by decide) (by decide),fun q=>(mt q).trans (mb q)⟩
#print axioms lookup
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem value (R : Result) (s : MachineState) (k : Reg) (nz : k≠.x0) :
    (R.toState s).getReg k = (R.st.regs.get k).eval s := by cases k <;> first | rfl | contradiction

private theorem index_flag (s : MachineState) : (b2bdc s).getReg .x31=BinOp.eval .sltu (s.getReg .x1+0xfffffffffffffff5#64) 1#64 := by
  have E : b2bdcSym.res.st.regs.get .x31=.bin .sltu (.bin .add (.reg .x1) (.c 0xfffffffffffffff5#64)) (.c 1#64):=rfl
  change (b2bdcSym.res.toState s).getReg .x31=_
  rw [value _ _ _ (by decide),E];rfl

theorem register_row (r : Fin 12) (s : MachineState) (p : s.pc=0x2bdc#64) (row : s.getReg .x1=word r.val)
    (idx : s.getReg .x11=word (4*r.val)) (fs : s.getReg .x18=0x1b0000#64) :
    ∃t,Steps verifyImage s 3 3 t ∧ t.pc=0x2be8#64 ∧ t.getReg .x31=word (if r.val=11 then 1 else 0) ∧
      t.getReg .x11=word (0x1b0000+4*r.val) ∧ RegsPreserved [.x10,.x11,.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2bdc s
  have E : ∀j : Fin 12,BinOp.eval .sltu (word j.val+0xfffffffffffffff5#64) 1#64=word (if j.val=11 then 1 else 0) ∧
      word (4*j.val)+0x1b0000#64=word (0x1b0000+4*j.val) := by decide +kernel
  exact ⟨t,b2bdc_steps s p (by trivial),rfl,by rw [index_flag,row,(E r).1],
    by change s.getReg .x11+s.getReg .x18=_;rw [idx,fs,(E r).2],SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

private theorem extend (n : Nat) (small : n<2^32) : (BitVec.ofNat 32 n).zeroExtend 64=word n := by
  apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,word];omega

def metaChanges : List Reg := [.x6,.x10,.x12,.x26,.x30]
theorem metadata (d : Decoded) (r : Fin 12) (s : MachineState) (p : s.pc=0x2be8#64)
    (addr : s.getReg .x11=word (0x1b0000+4*r.val)) (flag : s.getReg .x31=word (if r.val=11 then 1 else 0))
    (data : DecodedState s d) (own : ownerAt d r<256) (leaf : d.leaves r<16) :
    ∃t,Steps verifyImage s 5 5 t ∧ t.pc=0x2bfc#64 ∧ t.getReg .x26=word (ownerAt d r) ∧ t.getReg .x10=word (offset r) ∧
      t.getReg .x30=word (rowDepth r) ∧ t.getReg .x6=word (d.leaves r) ∧
      RegsPreserved metaChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  let a:=b2be8 s
  let b:=b2bec a
  let c:=b2bf0 b
  let t:=b2bf8 c
  have loc : ∀j : Fin 12,
      word (0x1b0000+4*j.val)+12#64=0x1b000c#64+word (4*j.val) ∧
      word (0x1b0000+4*j.val)+108#64=0x1b006c#64+word (4*j.val) ∧
      word (0x1b0000+4*j.val)+60#64=0x1b003c#64+word (4*j.val) ∧
      accessValid (0x1b000c#64+word (4*j.val)) 4=true ∧ accessValid (0x1b006c#64+word (4*j.val)) 4=true ∧
      accessValid (0x1b003c#64+word (4*j.val)) 4=true ∧ offset j<2^32 ∧
      4#64-word (if j.val=11 then 1 else 0)=word (rowDepth j) := by decide +kernel
  obtain ⟨l1,l2,l3,s1,s2,s3,off,dp⟩:=loc r
  have A:=b2be8_steps s p (by change accessValid (s.getReg .x11+12#64) 4=true;rw [addr,l1,s1])
  have B:=b2bec_steps a (by change s.pc+4=_;rw [p];rfl) (by change accessValid (s.getReg .x11+108#64) 4=true;rw [addr,l2,s2])
  have C:=b2bf0_steps b (by change s.pc+4+4=_;rw [p];rfl) (by trivial)
  have T:=b2bf8_steps c (by rfl) (by change accessValid (s.getReg .x11+60#64) 4=true;rw [addr,l3,s3])
  refine ⟨t,((A.trans B).trans C).trans T,by rfl,?_,?_,?_,?_,?_,fun _=>rfl⟩
  · change (s.getWord32 (s.getReg .x11+12#64)).zeroExtend 64=_
    rw [addr,l1,data.owners];exact extend _ (by omega)
  · change (s.getWord32 (s.getReg .x11+108#64)).zeroExtend 64=_
    rw [addr,l2,data.offsets];exact extend _ off
  · change 4#64-s.getReg .x31=_;rw [flag,dp]
  · change (s.getWord32 (s.getReg .x11+60#64)).zeroExtend 64=_
    rw [addr,l3,data.leaves];exact extend _ (by omega)
  · intro j h;cases j <;>first|exact False.elim (h (by decide))|rfl

theorem arrange (d : Decoded) (r : Fin 12) (s : MachineState) (p : s.pc=0x2bfc#64) (row : s.getReg .x1=word r.val)
    (own : s.getReg .x26=word (ownerAt d r)) (off : s.getReg .x10=word (offset r)) (step : s.getReg .x21=24#64) :
    ∃t,Steps verifyImage s 6 9 t ∧ t.pc=0x2c14#64 ∧ t.getReg .x10=word r.val ∧ t.getReg .x11=11#64 ∧
       t.getReg .x26=word (4096*ownerAt d r) ∧ t.getReg .x18=openAddr (offset r) ∧
       RegsPreserved [.x10,.x11,.x18,.x26] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2bfc s
  have tab : ∀j : Fin 12,BinOp.eval (.w .add) (word j.val) 0=word j.val ∧
    word (offset j)*24#64+0x190000#64=openAddr (offset j) := by decide +kernel
  refine ⟨t,b2bfc_steps s p (by trivial),rfl,?_,rfl,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change BinOp.eval (.w .add) (s.getReg .x1) 0=_;rw [row,(tab r).1]
  · change s.getReg .x26 <<< 12=_;rw [own];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,word,Nat.shiftLeft_eq,Nat.mod_mul_mod];rw [Nat.mul_comm]
  · change s.getReg .x10*s.getReg .x21+0x190000#64=_;rw [off,step,(tab r).2]
#print axioms metadata
#print axioms arrange
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def preRegs : List Reg := [.x1,.x6,.x8,.x10,.x11,.x12,.x18,.x26,.x29,.x30,.x31]
theorem prepare (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) (pr : RowAt d m r cur s)
    (leaf : d.leaves r<16) (own : ownerAt d r<256) :
    ∃t n c,Steps verifyImage s n c t ∧ n≤34 ∧ c≤40 ∧ t.pc=(if guarded r then 0x2c24#64 else 0x2ce4#64) ∧
       Base d m r cur t ∧ workFrame s t := by
  obtain ⟨a,A,pa,row,i4,cap,dig,ra,ma⟩:=lookup d m r s pr.pc pr.fixed pr.data pr.row
  obtain ⟨b,B,pb,flag,addr,rb,mb⟩:=register_row r a pa row i4 ((ra _ (by decide)).trans pr.fs)
  have rab : RegsPreserved preRegs s b:=ra.trans rb (by decide) (by decide)
  have mab : ∀q,b.getMem q=s.getMem q:=fun q=>(mb q).trans (ma q)
  have db:=pr.data.keep (fun q _=>mab q)
  obtain ⟨u,U,pu,ow,off,depth,lf,ru,mu⟩:=metadata d r b pb addr flag db.decoded own leaf
  have rabU : RegsPreserved preRegs s u:=rab.trans ru (by decide) (by decide)
  have rowU : u.getReg .x1=word r.val:=(ru _ (by decide)).trans ((rb _ (by decide)).trans row)
  obtain ⟨e,E,pe,rowTest,eleven,ownTag,openP,re,me⟩:=arrange d r u pu rowU ow off ((rabU _ (by decide)).trans pr.fixed.stride)
  have R : RegsPreserved preRegs s e:=rabU.trans re (by decide) (by decide)
  obtain ⟨t,k,T,bill,last,saved,rt,mt⟩:=choose_guard r e pe ((R _ (by decide)).trans pr.fixed.stack) rowTest eleven
    ((R _ (by decide)).trans pr.guardBase)
  have allR : RegsPreserved preRegs s t:=R.trans rt (by decide) (by decide)
  have frame : workFrame s t:=fun q h=>(mt q h).trans ((me q).trans ((mu q).trans (mab q)))
  have preserve : ∀j∈headerRegs,t.getReg j=s.getReg j:=by intro j h;apply allR;revert h;cases j <;>decide
  have mid (j : Reg) (h1 : j∉[.x11]) (h2 : j∉[.x10,.x11,.x18,.x26]) :
      t.getReg j=u.getReg j:=(rt j h1).trans (re j h2)
  have part (j : Reg) (h1 : j∉[.x11]) (h2 : j∉[.x10,.x11,.x18,.x26]) (h3 : j∉metaChanges) :
      t.getReg j=b.getReg j:=(mid j h1 h2).trans (ru j h3)
  refine ⟨t,_,_,((((A.trans B).trans U).trans E).trans T),by omega,by omega,last,?_,frame⟩
  exact ⟨pr.fixed.keep preserve frame,pr.data.keep frame,(mid _ (by decide) (by decide)).trans rowU,
    (part _ (by decide) (by decide) (by decide)).trans ((rb _ (by decide)).trans cap),
    (part _ (by decide) (by decide) (by decide)).trans ((rb _ (by decide)).trans dig),
    (mid _ (by decide) (by decide)).trans lf,(rt _ (by decide)).trans openP,(rt _ (by decide)).trans ownTag,
    (mid _ (by decide) (by decide)).trans depth,(part _ (by decide) (by decide) (by decide)).trans flag,
    (allR _ (by decide)).trans pr.guardBase,(allR _ (by decide)).trans pr.prefixBase,saved,
    (allR _ (by decide)).trans pr.node.1,(allR _ (by decide)).trans pr.node.2.1,(allR _ (by decide)).trans pr.node.2.2⟩
#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev guardChoice (d : Decoded) (m : Wire.Material) (r : Fin 12) : OracleComp HashSpec Nat :=
  if guarded r then guardProgram d m r else pure 0
theorem choice_run (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat)
    (s : MachineState) (p : s.pc=(if guarded r then 0x2c24#64 else 0x2ce4#64)) (pr : Base d m r cur s)
    (bd : guarded r=true → G d r≤C d r ∧ C d r≤16) :
    SimRun verifyImage s (guardChoice d m r) (17+31*guards d r) (fun t x c=>AtGuardEnd d m r cur s t x ∧
      c.cycles≤17+172*guards d r ∧ c.calls=guards d r ∧ c.blocks=guards d r) := by
  by_cases on : guarded r=true
  · have H:=guard_run d m r cur s (by simpa [on] using p) pr (bd on).1 (bd on).2
    simpa only [guardChoice,guards,on,if_true,G] using H
  · have off : guarded r=false:=Bool.eq_false_iff.mpr on
    obtain ⟨t,T,pt,g,rt,mt⟩:=plain s (by simpa [off] using p)
    simp only [guardChoice,guards,off,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero]
    apply (SimRun.of_steps_val 0 T).conseq (by decide)
    rintro u x c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.keep rt (fun q _=>mt q),pt,g,fun q _=>mt q⟩,by decide,rfl,rfl⟩

abbrev nextHash (d : Decoded) (r : Fin 12) (cur g : Nat) : OracleComp HashSpec Nat :=
  project false <$> qQuery (nodeQuery (Address.flat d.position) (8+tag d r+d.leaves r*2^20) g cur false)
theorem next_hash (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur g : Nat) (s : MachineState)
    (p : s.pc=0x2cf0#64) (pr : Base d m r cur s) (rep : GuardLoop.represented s g) :
    SimRun verifyImage s (nextHash d r cur g) 46 (fun t x c=>LevelAt d m r 0 x t ∧ littleFrame s t ∧
      c.cycles≤61+ORACLE_QUERY_RISCV_CYCLES ∧ c.calls=1 ∧ c.blocks=1) := by
  obtain ⟨a,A,input,ma⟩:=continue_child d m r cur g s p pr rep
  have H:=SimRun.map (project false) (child_run d m r cur g a input)
  apply (SimRun.steps_then A H).conseq (by decide)
  rintro t x fee ⟨c,⟨ans,⟨e,fr,cost,calls,blocks⟩,rfl⟩,_,rfl⟩ _
  exact ⟨e,fun q h=>(fr q h).trans (ma q),by change 5+c.cycles≤_;omega,
    by simpa only [ExecCost.add,Nat.zero_add] using calls,by simpa only [ExecCost.add,Nat.zero_add] using blocks⟩

theorem row_head : RowHead := by
  intro raw d hit m r cur s pr
  obtain ⟨leaf,own,digits⟩:=row_limits raw d hit r
  obtain ⟨a,k,c,A,time,cycles,pc,base,f⟩:=prepare d m r cur s pr leaf own
  have first:=choice_run d m r cur a pc base digits
  let next:=nextHash d r cur
  let post (u : MachineState) (g : Nat) (_ : ExecCost) (t : MachineState) (x : Nat) (c : ExecCost) :=
    LevelAt d m r 0 x t ∧ littleFrame u t ∧ c.cycles≤61+ORACLE_QUERY_RISCV_CYCLES ∧ c.calls=1 ∧ c.blocks=1
  have both:=first.bind (ideal₂:=next) (P₂:=post) (m₂:=46) (by
    rintro u g c ⟨⟨b,pp,rep,_⟩,_⟩ _
    exact next_hash d m r cur g u pp b rep)
  have ideal : headM (M:=OracleComp HashSpec) (fun q=>HashSpec.query q) d m r cur = (guardChoice d m r >>= next) := by
    unfold headM next nextHash guardChoice guardProgram
    cases g : guarded r <;>simp only [g,Bool.false_eq_true,if_false,if_true,pure_bind,map_eq_bind_pure_comp,Function.comp_def] <;>rfl
  rw [ideal]
  apply (SimRun.steps_then A both).conseq (by omega)
  rintro t x bill ⟨tail,⟨u,g,c1,c2,⟨⟨_,_,_,m1⟩,p1,q1,b1⟩,_,⟨done,m2,p2,q2,b2⟩,_,rfl⟩,_,rfl⟩ _
  exact ⟨done,f.trans (larger (m1.trans m2)),by change c+(c1.cycles+c2.cycles)≤_;omega,
    by change 0+(c1.calls+c2.calls)=_;omega,by change 0+(c1.blocks+c2.blocks)=_;omega⟩
#print axioms row_head
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.RowChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
private theorem layouts : ∀(r : Fin 12)(j : Fin 4), j.val<rowDepth r →
    let k:=level r j.val
    let a:=openAddr (siblingSlot r j.val)
    openAddr (offset r+(guarded r).toNat)+word k*24#64=a ∧
    word (0x1b009c+5*r.val)+word k=0x1b009c#64+word (5*r.val+k) ∧ accessValid a 8=true ∧
    accessValid (a+8) 8=true ∧ accessValid (a+16) 8=true := by decide +kernel

theorem side_load (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (m : Wire.Material) (r : Fin 12)
    (j : Nat) (room : j<rowDepth r) (s : MachineState) (env : Live d m r j s) (pc : s.pc=0x2ee8#64) :
    let k:=level r j
    let ob:=siblingSlot r j
    ∃ (t : MachineState), Steps verifyImage s 7 10 t ∧ t.pc=0x2f04#64 ∧ t.getReg .x24=word (d.digits r k) ∧
      OtherAt t (openWord d m ob) ∧ RegsPreserved [.x10,.x11,.x12,.x24] s t ∧ ∀q,t.getMem q=s.getMem q := by
  intro k ob
  let a:=b2ee8 s
  let b:=b2ef4 a
  obtain ⟨_,bound,digit,small,_,byteOK⟩:=fields hit r j room
  have ⟨jr,kr⟩:=level_range r j room
  have ⟨oa,da,ok0,ok8,ok16⟩:=layouts r ⟨j,jr⟩ room
  have A:=b2ee8_steps s pc (by trivial)
  have apr : a.getReg .x10=openAddr ob := by
    change s.getReg .x18+s.getReg .x22*s.getReg .x21=_
    rw [env.openings,env.depth,env.fixed.stride];exact oa
  have apd : a.getReg .x11=word (0x1b009c+5*r.val)+word k := by
    change s.getReg .x29+s.getReg .x22=_;rw [env.digitPtr,env.depth]
  have addr : a.getReg .x11+signExtend12 0#12=word (0x1b009c+5*r.val)+word k := by
    change a.getReg .x11+0#64=_;rw [BitVec.add_zero,apd]
  have B:=b2ef4_steps a rfl (by rw [addr];exact byteOK)
  have bv : b.getReg .x24=word (d.digits r k) := by
    change ((a.getByte (a.getReg .x11+signExtend12 0#12)).zeroExtend 64)=_
    rw [addr,da];change (s.getByte (0x1b009c#64+word (5*r.val+k))).zeroExtend 64=_
    rw [env.data.decoded.digits r ⟨k,by omega⟩]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,word]
    have lt : d.digits r k≤16 := digit.trans bound
    omega
  have br : b.getReg .x10=openAddr ob := apr
  have C:=b2ef8_steps b rfl (by
    simp only [Result.obligs,b2ef8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,br,BitVec.add_zero]
    exact ⟨ok16,ok8,ok0⟩)
  have om:=env.data.openings ⟨ob,small⟩
  refine ⟨_,(A.trans B).trans C,rfl,bv,?_,?_,fun _=>rfl⟩
  · change b.getMem (b.getReg .x10)=_ ∧ b.getMem (b.getReg .x10+8)=_ ∧ b.getMem (b.getReg .x10+16)=_
    rw [br];exact om
  · intro reg h;cases reg <;> first | exact (h (by decide)).elim | rfl
#print axioms side_load
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
private theorem diff_table : ∀(a b : Fin 17),b.val≤a.val →
    (word a.val-word b.val=word (a.val-b.val)) ∧
    ((!BitVec.ult (word a.val-word b.val) (word a.val))=decide (b.val=0)) := by decide +kernel

theorem side_test (s : MachineState) (c n : Nat) (room : n≤c) (bound : c≤16)
    (pc : s.pc=0x2f04#64) (regC : s.getReg .x7=word c) (regN : s.getReg .x24=word n) :
    let a:=b2f04 s
    Steps verifyImage s 2 2 a ∧ a.pc=(if n=0 then 0x2fa4#64 else 0x2f0c#64) ∧
      a.getReg .x5=word (c-n) ∧ RegsPreserved [.x5] s a ∧ ∀q,a.getMem q=s.getMem q := by
  intro a
  obtain ⟨value,branch⟩:=diff_table ⟨c,by omega⟩ ⟨n,by omega⟩ room
  refine ⟨b2f04_steps s pc (by trivial),?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · simp only [a,Result.toState_pc,b2f04Sym.res,E.eval,BinOp.eval,CmpOp.eval,regC,regN,branch,decide_eq_true_eq]
  · change s.getReg .x7-s.getReg .x24=_;rw [regC,regN];exact value

theorem side_tag (s : MachineState) (d : Decoded) (m : Wire.Material) (r : Fin 12) (j start : Nat)
    (live : Live d m r j s) (pc : s.pc=0x2f0c#64) (sp : s.getReg .x5=word start)
    (ix : s.getReg .x31=word (idx d r j)) (short : start≤16) (small : idx d r j<16) :
    let t:=b2f0c s
    Steps verifyImage s 7 7 t ∧ t.pc=0x2f28#64 ∧ t.getReg .x19=word (sideTag d r j+start*2^28) ∧
    RegsPreserved [.x5,.x7,.x19] s t ∧ ∀q,t.getMem q=s.getMem q := by
  intro t
  have one : ∀ n : Fin 16, (((word n.val ^^^ 1#64) <<< (32 : Nat)) >>> (9 : Nat))=word ((n.val ^^^ 1)*2^23) := by decide +kernel
  have two : ∀ n : Fin 17, ((word n.val <<< (32 : Nat)) >>> (4 : Nat))=word (n.val*2^28) := by decide +kernel
  refine ⟨b2f0c_steps s pc (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (s.getReg .x26 + (((s.getReg .x31 ^^^ 1#64) <<< (32 : Nat)) >>> (9 : Nat))) +
    ((s.getReg .x5 <<< (32 : Nat)) >>> (4 : Nat))=_
  rw [live.chainBase,sp,ix,show (((word (idx d r j) ^^^ 1#64) <<< (32 : Nat)) >>> (9 : Nat))=_ from one ⟨_,small⟩,
    show ((word start <<< (32 : Nat)) >>> (4 : Nat))=_ from two ⟨_,by omega⟩,←BitVec.ofNat_add,←BitVec.ofNat_add]
#print axioms side_tag
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end
