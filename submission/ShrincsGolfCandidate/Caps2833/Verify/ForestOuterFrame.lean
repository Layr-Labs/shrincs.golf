import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.DigitStable
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.Geometry
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Loaded
import ShrincsGolfCandidate.Caps2833.Verify.Initial
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LoadAccess

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem slot_low (r:Bool) (i:Fin 172):0x11000≤Wire.RV.slot r i.val:=by
  unfold Wire.RV.slot
  split
  · omega
  · split
    · omega
    · split <;>omega

theorem Returned.material {s t:MachineState} {ans:BitVec 256} (post:Returned s t ans)
    (r:Bool) (m:Wire.Material) (mat:Wire.RV.outputAt s r m):Wire.RV.outputAt t r m:=by
  have keep (n v:Nat) (lo:0x11000≤n) (hi:n<2^21) (old:Wire.RV.atWord s n v):Wire.RV.atWord t n v:=by
    change t.getMem (.ofNat 64 n)=_
    rw [post.memory]
    · exact old
    · have h:(BitVec.ofNat 64 n).toNat=n:=by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp [lastRanges,h] <;>omega
  constructor
  · intro i
    obtain ⟨a,b,c⟩:=mat.1 i
    have low:=slot_low r i
    exact ⟨keep _ _ low (by simpa only [Nat.add_zero] using MaterialFrame.within r i 0 (by decide)) a,
      keep _ _ (by omega) (MaterialFrame.within r i 8 (by decide)) b,
      keep _ _ (by omega) (MaterialFrame.within r i 16 (by decide)) c⟩
  · intro i
    obtain ⟨q0,q1,ctr⟩:=mat.2 i
    have := i.isLt
    exact ⟨keep _ _ (by omega) (by omega) q0,keep _ _ (by omega) (by omega) q1,
      keep _ _ (by omega) (by omega) ctr⟩

theorem Returned.rom {s t:MachineState} {ans:BitVec 256} (post:Returned s t ans)
    (rom:Wire.RV.constantsAt verifyImage s):Wire.RV.constantsAt verifyImage t:=by
  apply ForestStart.read_only
  have before:Initial.ReadOnly s:=by
    intro i hi
    have h:=rom i (by change i<verifyData.length;rw [verifyData_length];exact hi)
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0 at h
    rwa [verify_dataBase] at h
  apply before.preserve
  intro a hi
  apply post.memory
  simp [lastRanges] <;>omega

theorem Returned.forest_post {entry s t:MachineState} {ans:BitVec 256} (post:Returned s t ans)
    (d:Forest.Decoded) (m:Wire.Material) (cost:ExecCost) (limit:Nat)
    (rom:Wire.RV.constantsAt verifyImage s) (mat:Wire.RV.outputAt s d.route m)
    (pk0:s.getMem 0x20=entry.getMem 0x20) (pk1:s.getMem 0x28=entry.getMem 0x28)
    (position:s.getMem 0x1100=.ofNat 64 (Address.flat d.position))
    (fuel:cost.steps≤cost.cycles) (cap:cost.cycles≤limit) (counts:cost.calls=cost.blocks)
    (blocks:cost.blocks=(if d.route then 526 else 524)):
    Forest.verifyForestPost entry limit t (some ⟨d,m,ans⟩) cost:=by
  exact ⟨post.pc,post.link,post.stack,(post.memory _ (by simp [lastRanges] <;>decide)).trans pk0,
    (post.memory _ (by simp [lastRanges] <;>decide)).trans pk1,post.rom rom,fuel,cap,counts,
    post.ok,(post.memory _ (by simp [lastRanges] <;>decide)).trans position,post.raw,post.material _ _ mat,blocks⟩

#print axioms Returned.forest_post
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerShape
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev nword (n:Nat):Word:=BitVec.ofNat 64 n
abbrev minus:Word:=0xffffffffffffffff#64
def remain (r:Bool) (l:Fin 4):Nat:=(if r then 37 else 38)-Geometry.consumed l
def height (r:Bool) (l:Fin 4):Nat:=(params r l.val).height
private theorem small (r:Bool) (l:Fin 4) :
    height r l<16 ∧ remain r l-height r l<40 ∧
    ((~~~((BinOp.w .sll).eval minus (nword (height r l)))):Word)=nword (2^(height r l)-1) ∧
    (BinOp.w .sub).eval (nword (remain r l)) (nword (height r l))=nword (remain r l-height r l) ∧
    ((nword (remain r l-height r l)==0#64)=decide (remain r l-height r l=0)) :=by
  cases r <;>fin_cases l <;>decide +kernel

theorem mask (w n:Nat) (fit:w<2^64) (hn:n<64) :
    nword (2^n-1) &&& nword w=nword (w%2^n) :=by
  rw [BitVec.and_comm]
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat _ n hn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) fit)]

theorem shift (w n:Nat) (fit:w<2^64) (hn:n<64) :
    nword w >>> ((nword n).toNat%64)=nword (w/2^n) :=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (by omega:n<2^64),Nat.mod_eq_of_lt hn,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) fit)]

theorem parent_value (w rem:Nat) (fit:w<2^39) (sr:rem<40) :
    ((if nword rem==0#64 then 1#64 else 0#64)+minus) &&&
        ((1#64 <<< ((nword rem).toNat%64))+nword w)=nword (if rem=0 then 0 else 2^rem+w) :=by
  have sm:rem<2^64:=by omega
  by_cases e:rem=0
  · subst rem;change (0#64 &&& _)=0#64;exact BitVec.zero_and
  · have nz:nword rem≠0#64:=by
      intro eq
      have q:=congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm] at q
      exact e q
    have tst:(nword rem==0#64)=false:=Bool.eq_false_iff.mpr (fun x=>nz (eq_of_beq x))
    rw [tst,if_neg (by decide: ¬false=true),if_neg e]
    change BitVec.allOnes 64 &&& _=_
    rw [BitVec.allOnes_and]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,
      Nat.mod_eq_of_lt (by omega:rem<64),Nat.shiftLeft_eq]
    change (((1*2^rem)%2^64+w%2^64)%2^64)=(2^rem+w)%2^64
    simp only [Nat.one_mul,Nat.add_mod_mod,Nat.mod_add_mod]

structure Input (s:MachineState) (p:Position) (l:Fin 4) : Prop where
 loc:s.getReg .x23=nword (Geometry.word p l)
 left:s.getReg .x1=nword (Geometry.rest p l)
 tower:s.getReg .x24=nword (height (route p) l)
 neg:s.getReg .x22=minus
 one:s.getReg .x8=1#64
 row:s.getReg .x30=nword l.val

theorem stage (s:MachineState) (pc:s.pc=0x15a0#64) (p:Position) (l:Fin 4) (env:Input s p l) :
    let t:=b15a0 s
    let h:=height (route p) l
    Steps verifyImage s 12 12 t ∧ t.pc=0x15d0#64 ∧
    t.getReg .x25=nword (pathIndex p l) ∧ t.getReg .x18=nword (treeId p l) ∧
    t.getReg .x23=nword (Geometry.word p l / 2^h) ∧ t.getReg .x1=nword (Geometry.rest p l-h) :=by
  let r:=route p;let w:=Geometry.word p l;let h:=height r l;let rem:=Geometry.rest p l-h
  have bound:w<2^39:=by
    have a:Address.loc p<2^39:=by
      by_cases z:Address.deep p
      · exact lt_trans (Address.local_deep p z).2 (by decide)
      · exact lt_trans (Address.local_short p z).2.2 (by decide)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) a
  obtain ⟨hb,rbound,low,sub,_⟩:=small r l
  have h64:h<64:=by change height r l<64;omega
  have subrem:(BinOp.w .sub).eval (s.getReg .x1) (s.getReg .x24)=nword rem:=by
    rw [env.left,env.tower];exact sub
  have regI:(b15a0 s).getReg .x25=nword (w%2^h):=by
    have expr:(b15a0 s).getReg .x25=(((BinOp.w .sll).eval (s.getReg .x22) (s.getReg .x24)) ^^^ minus) &&& s.getReg .x23:=rfl
    rw [expr,show minus=BitVec.allOnes 64 from rfl,BitVec.xor_allOnes]
    rw [env.neg,env.tower,low,env.loc];exact mask w h (by omega) h64
  have hi:(b15a0 s).getReg .x23=nword (w/2^h):=by
    change s.getReg .x23 >>> ((s.getReg .x24).toNat%64)=_
    rw [env.loc,env.tower];exact shift w h (by omega) h64
  have parent:(b15a0 s).getReg .x18=nword (if rem=0 then 0 else 2^rem+w/2^h):=by
    change ((if BitVec.ult ((BinOp.w .sub).eval (s.getReg .x1) (s.getReg .x24)) 1#64 then 1#64 else 0#64)+minus) &&&
      (((s.getReg .x8) <<< (((BinOp.w .sub).eval (s.getReg .x1) (s.getReg .x24)).toNat%64))+(b15a0 s).getReg .x23)=_
    rw [subrem,hi,env.one]
    have zero:(BitVec.ult (nword rem) 1#64)=((nword rem)==0#64):=by
      by_cases e:rem=0
      · rw [e];rfl
      · have fe:rem<2^64:=by change remain r l-height r l<2^64;omega
        have nz:nword rem≠0#64:=by intro ee;have q:=congrArg BitVec.toNat ee;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fe] at q;exact e q
        rw [show (nword rem==0#64)=false from Bool.eq_false_iff.mpr (fun q=>nz (eq_of_beq q))]
        change decide ((nword rem).toNat<1)=false
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fe];exact decide_eq_false (by omega)
    rw [zero];exact parent_value _ rem (lt_of_le_of_lt (Nat.div_le_self _ _) bound) rbound
  have g:=Geometry.at_layer p l
  exact ⟨b15a0_steps s pc (by trivial),rfl,regI.trans (congrArg nword g.2.2.1),
    parent.trans (congrArg nword g.1),hi,subrem⟩
#print axioms stage
end ShrincsGolfCandidate.Caps2833.Verify.LayerShape
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LayerShape
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev sp:Word:=MergeCall.sp

private theorem cells (l:Fin 4):
  let k:=reverseFour l
  let address:= (nword l.val<<<3)+0x12000#64+0xfffffffffffffbe0#64
  address=nword (0x11000+3040+8*(3-k.val)) ∧ accessValid address 8=true :=by
  fin_cases l <;>decide +kernel

structure Inputs (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (child:Dig) : Prop where
 stack:s.getReg .x2=sp
 row:s.getReg .x30=nword l.val
 ptr:s.getReg .x31=0x12000#64
 off:s.getReg .x25=nword (pathIndex p l)
 flag:s.getReg .x10=(if l.val=3 then 1#64 else 0#64)
 route:s.getMem (sp+48#64)=(if route p then 0xffffffffffffffff#64 else 0xfffffffffffffffe#64)
 tree:s.getReg .x18=nword (treeId p l)
 factor:s.getReg .x21=22193#64
 divisor:s.getReg .x26=36079#64
 mask:s.getReg .x20=0xffffffffffff#64
 node:MergeCall.rawAt s child
 material:Wire.RV.outputAt s (Logical.route p) m

private theorem path_small (p:Position) (l:Fin 4):pathIndex p l<1024:=by
  obtain ⟨_,_,id,_⟩:=Geometry.at_layer p l
  rw [←id]
  have sm:(2^(params (route p) l.val).height)≤1024:=by
    cases (route p) <;>fin_cases l <;>decide +kernel
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) sm

private theorem flip (r:Bool) (l:Fin 4) :
    ((BinOp.w .sub).eval 0#64 (((if r then 0xffffffffffffffff#64 else 0xfffffffffffffffe#64):Word) &&&
        ((if l.val=3 then 1#64 else 0#64):Word)) &&& 62#64)=
      nword (if l.val=3 ∧ r then 62 else 0):=by cases r <;>fin_cases l <;>rfl

theorem run (s:MachineState) (pc:s.pc=0x15d0#64) (p:Position) (l:Fin 4)
    (m:Wire.Material) (child:Dig) (env:Inputs s p l m child):
    let y:=b15d0 s
    Steps verifyImage s 12 12 y ∧ y.pc=0x1600#64 ∧
    DigestCall.Args y l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child :=by
  let r:=route p;let j:=pathIndex p l;let add:Nat:=if l.val=3 ∧ r then 62 else 0
  obtain ⟨address,ok⟩:=cells l
  have B:((s.getReg .x30<<<3)+s.getReg .x31+0xfffffffffffffbe0#64)=
      nword (0x11000+3040+8*(3-(reverseFour l).val)):=by rw [env.row,env.ptr,address]
  have step:=b15d0_steps s pc (by simp only [Result.obligs,b15d0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,env.stack,env.row,env.ptr];fin_cases l <;>decide +kernel)
  have size:=path_small p l
  obtain ⟨_,ix,path,_⟩:=Geometry.at_layer p l
  have leaf:j+add=leafId p l:=by dsimp only [j,add,r];rwa [←path]
  have ext:(BinOp.w .add).eval (nword j) (nword add)=nword (j+add):=by
    have a:j<1024:=size
    have b:add≤62:=by unfold add;split <;>omega
    have value:((nword j).truncate 32+(nword add).truncate 32)=BitVec.ofNat 32 (j+add):=by
      apply BitVec.eq_of_toNat_eq
      simp only [nword,BitVec.toNat_add,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
    change ((nword j).truncate 32+(nword add).truncate 32).signExtend 64=_
    rw [value]
    have ms:(BitVec.ofNat 32 (j+add)).msb=false:=by
      rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [nword,BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  have actual:(b15d0 s).getReg .x27=nword (leafId p l):=by
    change (BinOp.w .add).eval (s.getReg .x25) ((BinOp.eval (.w .sub) 0#64 (s.getMem (s.getReg .x2+48#64) &&& s.getReg .x10)) &&& 62#64)=_
    rw [env.off,env.stack,env.route,env.flag,flip,ext,leaf]
  obtain ⟨_,_,ctr⟩:=env.material.2 (reverseFour l)
  have counter:(b15d0 s).getReg .x10=nword ((layerNodes r m l).counter):=by
    change s.getMem ((s.getReg .x30<<<3)+s.getReg .x31+0xfffffffffffffbe0#64)=_
    rw [B];exact ctr
  obtain ⟨w0,w1,w2,w3⟩:=env.node
  exact ⟨step,rfl,env.stack,env.row,actual,env.tree,counter,
    by change s.getMem (s.getReg .x2+192#64)=_;rw [env.stack,w0],
    by change s.getMem (s.getReg .x2+184#64)=_;rw [env.stack,w1],
    by change s.getMem (s.getReg .x2+176#64)=_;rw [env.stack,w2],
    by change s.getMem (s.getReg .x2+168#64)=_;rw [env.stack,w3],env.mask,env.divisor,env.factor⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.DigestEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Parameters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def layer (r : Bool) (l : Fin 4) := (if r then 4 else 0)+l.val
def rom (off bits : Nat) := readSmall verifyChunk off bits
theorem loaded {s : MachineState} (h : Initial.ReadOnly s) : Loaded false s := h
abbrev LL_offset : Nat := 424884
abbrev HH_offset : Nat := 424948
abbrev DD_offset : Nat := 424980
abbrev LLBASE_offset : Nat := 424788
abbrev HHBASE_offset : Nat := 424852
abbrev layerCount_offset : Nat := 425016
abbrev layerLimit_offset : Nat := 425144
abbrev CAP_offset : Nat := 428648

theorem layout (r : Bool) (l : Fin 4) : let z:=params r l.val;let id:=layer r l
    rom (LL_offset+4*id) 32=z.len ∧ rom (HH_offset+4*id) 32=z.height ∧
    rom (DD_offset+4*id) 32=z.divisor ∧
    rom (layerCount_offset+16*id) 64+2^64*rom (layerCount_offset+16*id+8) 64=z.words ∧
    rom (layerLimit_offset+16*id) 64+2^64*rom (layerLimit_offset+16*id+8) 64=z.words*z.divisor ∧
    rom (LLBASE_offset+4*id) 32=((List.range l.val).map fun i=>(params r i).len).sum ∧
    rom (HHBASE_offset+4*id) 32=((List.range l.val).map fun i=>(params r i).height).sum := by
  cases r <;> fin_cases l <;> decide +kernel

theorem cap (r : Bool) (l : Fin 4) (j : Fin 23) (inside : j.val<(params r l.val).len) :
    rom (CAP_offset+4*(23*(layer r l)+j.val)) 32=(params r l.val).cap j.val := by
  have check (r : Bool) (l : Fin 4) : ∀ i : Fin 23, i.val<(params r l.val).len →
      rom (CAP_offset+4*(23*(layer r l)+i.val)) 32=(params r l.val).cap i.val := by
    cases r <;> fin_cases l <;> decide +kernel
  exact check r l j inside

#print axioms layout
#print axioms cap
end ShrincsGolfCandidate.Caps2833.Verify.Parameters
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Parameters
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev address (off : Nat) := baseFor false + BitVec.ofNat 64 off

theorem get32 {s : MachineState} (ro : Initial.ReadOnly s) (off : Nat) (multiple : off%4=0)
    (endAt : off+4≤440000) : (s.getWord32 (address off)).toNat=rom off 32 := by
  rw [(loaded ro).word32 off multiple endAt,packed_toNat];rfl

theorem get64 {s : MachineState} (ro : Initial.ReadOnly s) (off : Nat) (multiple : off%8=0)
    (endAt : off+8≤440000) : (s.getMem (address off)).toNat=rom off 64 := by
  rw [(loaded ro).word off multiple endAt,packed_toNat];rfl

theorem cap_loaded {s : MachineState} (ro : Initial.ReadOnly s) (r : Bool) (l : Fin 4)
    (j : Fin 23) (inside : j.val<(params r l.val).len) :
    (s.getWord32 (address (CAP_offset+4*(23*(layer r l)+j.val)))).toNat=(params r l.val).cap j.val := by
  have lay : layer r l<8:=by cases r <;> simp [layer] <;> omega
  rw [get32 ro _ (by unfold CAP_offset;omega) (by unfold CAP_offset;omega),cap r l j inside]

theorem layout_loaded {s : MachineState} (ro : Initial.ReadOnly s) (r : Bool) (l : Fin 4) :
    let id:=layer r l
    let read4 := fun off=>(s.getWord32 (address (off+4*id))).toNat
    let read16 := fun off=>(s.getMem (address (off+16*id))).toNat+
      2^64*(s.getMem (address (off+16*id+8))).toNat
    let z:=params r l.val
    read4 LL_offset=z.len ∧ read4 HH_offset=z.height ∧ read4 DD_offset=z.divisor ∧
    read16 layerCount_offset=z.words ∧ read16 layerLimit_offset=z.words*z.divisor ∧
    read4 LLBASE_offset=((List.range l.val).map fun i=>(params r i).len).sum ∧
    read4 HHBASE_offset=((List.range l.val).map fun i=>(params r i).height).sum := by
  have lay : layer r l<8:=by cases r <;> simp [layer] <;> omega
  dsimp only
  rw [get32 ro (LL_offset+4*layer r l) (by unfold LL_offset;omega) (by unfold LL_offset;omega)]
  rw [get32 ro (HH_offset+4*layer r l) (by unfold HH_offset;omega) (by unfold HH_offset;omega)]
  rw [get32 ro (DD_offset+4*layer r l) (by unfold DD_offset;omega) (by unfold DD_offset;omega)]
  rw [get32 ro (LLBASE_offset+4*layer r l) (by unfold LLBASE_offset;omega) (by unfold LLBASE_offset;omega)]
  rw [get32 ro (HHBASE_offset+4*layer r l) (by unfold HHBASE_offset;omega) (by unfold HHBASE_offset;omega)]
  rw [get64 ro (layerCount_offset+16*layer r l) (by unfold layerCount_offset;omega) (by unfold layerCount_offset;omega)]
  rw [get64 ro (layerCount_offset+16*layer r l+8) (by unfold layerCount_offset;omega) (by unfold layerCount_offset;omega)]
  rw [get64 ro (layerLimit_offset+16*layer r l) (by unfold layerLimit_offset;omega) (by unfold layerLimit_offset;omega)]
  rw [get64 ro (layerLimit_offset+16*layer r l+8) (by unfold layerLimit_offset;omega) (by unfold layerLimit_offset;omega)]
  exact layout r l

#print axioms cap_loaded
#print axioms layout_loaded
end ShrincsGolfCandidate.Caps2833.Verify.Parameters
end
