import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Verify.Initial
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Body00
import ShrincsGolfCandidate.Caps2833.Forest.OnPathTailFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

theorem ro_iff (s : MachineState) : Wire.RV.constantsAt verifyImage s ↔ Verify.Initial.ReadOnly s := by
  constructor
  · intro ro i h
    have q:=ro i (show i<verifyData.length by simpa only [verifyData_length] using h)
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0 at q
    rw [verify_dataBase] at q; exact q
  · intro ro i h
    change i<verifyData.length at h
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0
    rw [verify_dataBase]; exact ro i (by rwa [verifyData_length] at h)

def prefixRanges : List (Nat×Nat) := [(0xdffe40,0xe00000),(0x10a0,0x10b8)]

theorem wire_preserved {s t : MachineState} {raw : Wire.Raw} (frame : MemEqOutside prefixRanges s t)
    (wire : Wire.RV.wireAt s raw) : Wire.RV.wireAt t raw := by
  change readBuffer t 80 2833=raw
  rw [←wire]
  unfold readBuffer
  apply congrArg (BitVec.ofNat _)
  apply Finset.sum_congr rfl
  intro i hi
  have bound:=Finset.mem_range.mp hi
  have hb:=frame.getByte (by decide) (BitVec.ofNat 64 (80+i))
    (by simp [prefixRanges,BitVec.toNat_ofNat];omega)
  rw [hb]

theorem msg_preserved {s t : MachineState} {msg : Message} (frame : MemEqOutside prefixRanges s t)
    (m : MsgAt s msg) : MsgAt t msg := by
  intro i
  exact (frame _ (by have bound:=i.isLt;simp [prefixRanges,BitVec.toNat_ofNat];omega)).trans (m i)

theorem ro_preserved {s t : MachineState} (frame : MemEqOutside prefixRanges s t) (ro : Verify.Initial.ReadOnly s) :
    Verify.Initial.ReadOnly t := ro.preserve (fun a bound=>frame a (by simp [prefixRanges];omega))

theorem salt_words_of {s : MachineState} {salt : Nat} (a : Wire.RV.saltAt s salt) : SaltAt s salt := by
  refine ⟨?_,?_,?_⟩
  · simpa [Wire.RV.atWord] using a 0
  · exact a 1
  · exact a 2
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem forest_prefix (saltCall : Wire.RV.ReadSaltSpec) (s : MachineState) (raw : Wire.Raw) (msg : Message)
    (pc : s.pc=0x29f0#64) (ra : s.getReg .x1=0x100c#64) (sp : s.getReg .x2=0xe00000#64)
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) (msgIn : MsgAt s msg) :
    ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤1049 ∧
    t.pc=0x2a3c#64 ∧ t.getReg .x2=forestSp ∧ t.getMem 0xdffff8#64=0x100c#64 ∧
    SaltAt t (Wire.readSalt (Wire.readPlane raw)) ∧ MsgAt t msg ∧ Wire.RV.wireAt t raw ∧
    Verify.Initial.ReadOnly t ∧ MemEqOutside prefixRanges s t := by
  let u:=saltStartState s
  obtain ⟨first,rpc,link,stack,save,frame⟩:=salt_start s pc sp
  have frame₁ : MemEqOutside prefixRanges s u := frame.mono (by intro a out;simp [prefixRanges] at out ⊢;omega)
  have st : Wire.RV.stackOK u := by unfold Wire.RV.stackOK;rw [stack,link];decide
  have ri:=(ro_iff s).mp ro
  obtain ⟨v,k,c,work,kc,limit,⟨ret,regs⟩,ok,salt,kept⟩:=saltCall u raw rpc st
    ((ro_iff u).mpr (ro_preserved frame₁ ri)) (wire_preserved frame₁ wire)
  rw [stack] at kept
  have frame₂ : MemEqOutside prefixRanges u v := kept.mono (by intro a out;simp [prefixRanges,forestSp] at out ⊢;omega)
  have ra' : v.getMem 0xdffff8#64=0x100c#64 := (kept _ (by decide)).trans ((save 0).trans ra)
  have ep:=salt_return v (ret.trans link) ok
  let t:=saltReturnState v
  obtain ⟨last,vpc,mem,regs'⟩:=ep
  have frame₃ : MemEqOutside prefixRanges v t := fun a _=>mem a
  have all := (frame₁.trans frame₂).trans frame₃
  have done : Steps verifyImage s (16+k+3) (16+c+3) t := (first.trans work).trans last
  have res := salt_words_of salt
  refine ⟨t,_,_,done,by omega,by omega,vpc,(regs' .x2 (by decide)).trans ((regs .x2 (by decide)).trans stack),
    (mem _).trans ra',?_,msg_preserved all msgIn,wire_preserved all wire,ro_preserved all ri,all⟩
  exact ⟨(mem _).trans res.1,(mem _).trans res.2.1,(mem _).trans res.2.2⟩
#print axioms forest_prefix
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def loadWords : List (BitVec 32) := [0xf304a503#32,0xfffff097#32,0x428080e7#32]
theorem loadCode : CodeAt verifyImage 0x2b04#64 loadWords := Verify.Code.codeAt 1729 loadWords (by decide) (by decide +kernel)
shrincs_block loadSym := symRun {} loadWords 0x2b04#64 4
abbrev loaded (s : MachineState) := loadSym.res.toState s

def branchWords : List (BitVec 32) := [0x00050593#32,0x00100513#32,0x64059063#32]
theorem branchCode : CodeAt verifyImage 0x2b10#64 branchWords := Verify.Code.codeAt 1732 branchWords (by decide) (by decide +kernel)
shrincs_block branchSym := symRun {} branchWords 0x2b10#64 4
abbrev branched (s : MachineState) := branchSym.res.toState s

theorem call (s : MachineState) (pc : s.pc=0x2b04#64) (ptr : s.getReg .x9=0x1b00d8#64)
    (r : Bool) (route : (s.getWord32 0x1b0008#64).signExtend 64=BitVec.ofNat 64 (Wire.RV.routeN r)) :
    let t:=loaded s
    Steps verifyImage s 3 3 t ∧ t.pc=0x1f30#64 ∧ t.getReg .x1=0x2b10#64 ∧
    t.getReg .x10=.ofNat 64 (Wire.RV.routeN r) ∧ RegsPreserved [.x1,.x10] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨?_,rfl,rfl,?_,SymState.regsPreserved (st:=loadSym.res.st) (by decide) s _,fun _=>rfl⟩
  · apply symRun_sound loadSym loadCode s pc
    simp [Result.obligs,loadSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr] <;> decide
  · simpa [loaded,Result.toState,SymState.toState_getReg,loadSym.res,RegFile.get,E.eval,BinOp.eval,
      UnOp.eval,LoadKind.fromWord,Addr.eval,ptr,MachineState.getWord32,
      show alignToDword 0x1b0008#64=0x1b0008#64 by decide,show byteOffset 0x1b0008#64=0 by decide] using route

theorem branch (s : MachineState) (pc : s.pc=0x2b10#64) :
    let t:=branched s
    Steps verifyImage s 3 3 t ∧ t.pc=(if s.getReg .x10=0#64 then 0x2b1c#64 else 0x3158#64) ∧
    t.getReg .x10=1#64 ∧ RegsPreserved [.x10,.x11] s t ∧ ∀a,t.getMem a=s.getMem a := by
  refine ⟨symRun_sound branchSym branchCode s pc (by trivial),?_,rfl,
    SymState.regsPreserved (st:=branchSym.res.st) (by decide) s _,fun _=>rfl⟩
  by_cases z : s.getReg .x10=0#64 <;> simp [branched,Result.toState_pc,branchSym.res,E.eval,CmpOp.eval,z]

def writes : List (Nat×Nat) := [(0xdffd90,0xdffe90),(0x1c0000,0x1c0000+4248),(0x190000,0x190000+53*24),(0x11000,0x11000+3888)]

theorem parse (port : Wire.RV.DecodeSpec) (s : MachineState) (raw : Wire.Raw) (r : Bool)
    (pc : s.pc=0x2b04#64) (ptr : s.getReg .x9=0x1b00d8#64) (sp : s.getReg .x2=forestSp)
    (ra : s.getMem 0xdffff8#64=0x100c#64)
    (route : (s.getWord32 0x1b0008#64).signExtend 64=BitVec.ofNat 64 (Wire.RV.routeN r))
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) :
    ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤38782 ∧ MemEqOutside writes s t ∧
      (match Wire.decode r raw with
       | none=> t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64
       | some m=> t.pc=0x2b1c#64 ∧ t.getReg .x2=forestSp ∧ t.getMem 0xdffff8#64=0x100c#64 ∧ Wire.RV.outputAt t r m) := by
  obtain ⟨start,entry,back,mode,regs,ram⟩:=call s pc ptr r route
  let u:=loaded s
  have usp : u.getReg .x2=forestSp := (regs _ (by decide)).trans sp
  have stk : Wire.RV.stackOK u := by unfold Wire.RV.stackOK;rw [usp,back];decide
  have memory : MemEqOutside prefixRanges s u := fun a _=>ram a
  obtain ⟨v,k,c,work,cheap,cBound,ret,fr,result⟩:=port u r raw entry stk
    ((ro_iff u).mpr (ro_preserved memory ((ro_iff s).mp ro))) (wire_preserved memory wire) mode
  have vsp : v.getReg .x2=forestSp := (ret.2 _ (by decide)).trans usp
  obtain ⟨go,where',one,live,after⟩:=branch v (ret.1.trans back)
  have frame : MemEqOutside writes s (branched v) := by
    intro a out
    refine (after a).trans ((fr a ?_).trans (ram a))
    rw [usp]; exact out
  have link := (frame _ (by decide)).trans ra
  have stack := (live .x2 (by decide)).trans vsp
  cases decoded : Wire.decode r raw with
  | none=>
    rw [decoded] at result
    have epc : (branched v).pc=0x3158#64 := by rw [where',result];decide
    obtain ⟨leave,done,lr,ss,flag,mem⟩:=forest_return_steps (branched v) epc stack link
    exact ⟨_,_,_,((start.trans work).trans go).trans leave,by omega,by omega,
      fun a outside=>(mem a).trans (frame a outside),done,lr,ss,flag.trans one⟩
  | some m=>
    rw [decoded] at result
    have epc : (branched v).pc=0x2b1c#64 := by rw [where',result.1];decide
    exact ⟨_,_,_,(start.trans work).trans go,by omega,by omega,frame,epc,stack,link,result.2⟩
#print axioms parse
end ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def bootWords : List (BitVec 32) := [0x00813023#32, 0x00000813#32, 0x00000713#32, 0x00000793#32, 0xfff00513#32, 0x00f55893#32, 0x00001537#32, 0xb0450b1b#32, 0xb0c50e1b#32, 0x00005537#32, 0x6b15069b#32, 0x09c9051b#32, 0x00a13c23#32, 0x00ffb517#32, 0xbd650513#32, 0x00a13823#32, 0x00ffb517#32, 0xbac50513#32, 0x00a13423#32, 0x01800a93#32, 0x00009537#32, 0xcef50b9b#32, 0x10000cb7#32, 0xfff00db7#32, 0x00b00513#32, 0x01c0006f#32]
theorem bootCode : CodeAt verifyImage 0x2b1c#64 bootWords :=
  Verify.Code.codeAt 1735 bootWords (by decide) (by decide +kernel)
shrincs_block bootSym := symRun {noAlias:=true} bootWords 0x2b1c#64 27
abbrev bootState (s:MachineState) := bootSym.res.toState s

structure Header (s:MachineState) : Prop where
  cursor : s.getReg .x9=0x1b00d8#64
  stack : s.getReg .x2=forestSp
  across : s.getReg .x13=22193#64
  sliceMask : s.getReg .x17=0x1ffffffffffff#64
  stride : s.getReg .x21=24#64
  modulus : s.getReg .x23=36079#64
  step : s.getReg .x25=0x10000000#64
  level : s.getReg .x27=0xfffffffffff00000#64
  claim : s.getMem forestSp=0x1080#64
  caps : s.getMem (forestSp+8#64)=0xffd708#64
  shapes : s.getMem (forestSp+16#64)=0xffd726#64
  digits : s.getMem (forestSp+24#64)=0x1b009c#64

theorem init_rows (s:MachineState) (pc:s.pc=0x2b1c#64) (sp:s.getReg .x2=forestSp) (pos:s.getReg .x9=0x1b00d8#64)
    (cl:s.getReg .x8=0x1080#64) (fs:s.getReg .x18=0x1b0000#64) :
    let t:=bootState s
    Steps verifyImage s 26 26 t ∧ t.pc=0x2b9c#64 ∧ Header t ∧ t.getReg .x10=11#64 ∧
      t.getReg .x22=0xb04#64 ∧ t.getReg .x28=0xb0c#64 ∧ t.getReg .x16=0#64 ∧ t.getReg .x14=0#64 ∧
      t.getReg .x15=0#64 ∧ MemEqOutside [(0xdffe90,0xdffeb0)] s t :=by
  refine ⟨?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · apply symRun_sound bootSym bootCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · refine ⟨pos,sp,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;>
      simp [bootState,Result.toState,SymState.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,
        BinOp.eval,sp,cl,fs,forestSp] <;> decide +kernel
  · exact stack_frame s bootSym.res.st _ _ sp _ _ (by decide +kernel)
#print axioms init_rows
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false

abbrev word (n : Nat) : Word := .ofNat 64 n
abbrev openWord (d : Decoded) (m : Wire.Material) := openAt (forestNodes d.route m)
abbrev shape (route : Bool) (r : Fin 12) : Nat :=
  if r.val=0 then 0 else if r.val=5 then (if route then 5 else 2) else if r.val=9 then 3 else if r.val=11 then 4 else 1
abbrev capAddr (route : Bool) (r : Fin 12) : Word := word (0xffd708+5*shape route r)
abbrev cap (d : Decoded) (r : Fin 12) (k : Nat) := (rowCaps d.route r)[k]?.getD 0
abbrev tag (d : Decoded) (r : Fin 12) := 256*r.val+4096*ownerAt d r
abbrev level (r : Fin 12) (j : Nat) := rowDepth r - 1 - j
abbrev openAddr (j : Nat) := word (0x190000+24*j)
abbrev workRanges : List (Nat×Nat) := [(0xdffeb0,0xdfff98)]
abbrev workFrame := MemEqOutside workRanges
def NodeAt (s : MachineState) (x : Nat) := s.getReg .x16=nodeLo x ∧ s.getReg .x14=nodeMiddle x false ∧ s.getReg .x15=nodeHigh x false
def NodeMem (s : MachineState) (a : Word) (x : Nat) := s.getMem a=nodeLo x ∧ s.getMem (a+8)=nodeMiddle x false ∧ s.getMem (a+16)=nodeHigh x false
structure DataAt (d : Decoded) (m : Wire.Material) (s : MachineState) : Prop where
  decoded : DecodedState s d
  shapes : ∀r : Fin 12,s.getByte (word (0xffd726+12*d.route.toNat+r.val))=.ofNat 8 (shape d.route r)
  caps : ∀(r : Fin 12)(k : Fin 5),s.getByte (capAddr d.route r+word k.val)=.ofNat 8 (cap d r k.val)
  openings : ∀ j : Fin 49,NodeMem s (openAddr j.val) (openWord d m j.val)

structure RowAt (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  pc : s.pc=0x2b9c#64
  row : s.getReg .x10=word r.val
  fs : s.getReg .x18=0x1b0000#64
  guardBase : s.getReg .x22=word (4+256*r.val)
  prefixBase : s.getReg .x28=word (12+256*r.val)
  node : NodeAt s cur

structure LevelAt (d : Decoded) (m : Wire.Material) (r : Fin 12) (j cur : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  pc : s.pc=0x2e48#64
  row : s.getReg .x1=word r.val
  capPtr : s.getReg .x8=capAddr d.route r
  digitPtr : s.getReg .x29=word (0x1b009c+5*r.val)
  leaf : s.getReg .x6=word (d.leaves r)
  openings : s.getReg .x18=openAddr (offset r+(guarded r).toNat)
  pairBase : s.getReg .x20=word (16+tag d r)
  chainBase : s.getReg .x26=word (12+tag d r+level r j*2^20)
  top : s.getReg .x30=word (rowDepth r-1)
  depth : s.getReg .x22=word (level r j)
  prefixBase : s.getReg .x28=word (12+256*r.val)
  saved : s.getMem (forestSp+32)=word (4+256*r.val)
  node : NodeAt s cur

def headM {M : Type → Type} [Monad M] (ask : Query → M (BitVec 256)) (d : Decoded) (m : Wire.Material)
    (r : Fin 12) (cur : Nat) : M Nat := do
  let depth:=rowDepth r
  let g ← if guarded r then
    chainM ask (Address.flat d.position) (4+tag d r+d.leaves r*2^20) 24
      (cap d r depth-d.digits r depth) (openWord d m (offset r)) (d.digits r depth)
  else pure 0
  let x ← ask (nodeQuery (Address.flat d.position) (8+tag d r+d.leaves r*2^20) g cur false)
  pure (project false x)

abbrev guards (d : Decoded) (r : Fin 12) := if guarded r then d.digits r (rowDepth r) else 0
def RowHead : Prop := ∀(raw : BitVec 256)(d : Decoded),decode raw=some d → ∀ (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState),
  RowAt d m r cur s → SimRun verifyImage s (headM (fun q=>HashSpec.query q) d m r cur) (160+31*guards d r)
    (fun t x c=>LevelAt d m r 0 x t ∧ workFrame s t ∧ c.cycles≤160+ORACLE_QUERY_RISCV_CYCLES+172*guards d r ∧
        c.calls=1+guards d r ∧ c.blocks=1+guards d r)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev idx (d : Decoded) (r : Fin 12) (j : Nat) := d.leaves r >>> j
abbrev baseTag (d : Decoded) (r : Fin 12) (j : Nat) := 12+tag d r+level r j*2^20
abbrev onTag (d : Decoded) (r : Fin 12) (j : Nat) := baseTag d r j+idx d r j*2^23
abbrev sideTag (d : Decoded) (r : Fin 12) (j : Nat) := baseTag d r j+(idx d r j ^^^ 1)*2^23
abbrev pairTag (d : Decoded) (r : Fin 12) (j : Nat) := 16+tag d r+level r j*2^20+(idx d r j/2)*2^23
abbrev siblingSlot (r : Fin 12) (j : Nat) := offset r+(guarded r).toNat+level r j

theorem depth_max (r : Fin 12) : 0<rowDepth r ∧ rowDepth r≤4 := by unfold rowDepth;split <;> decide
theorem level_range (r : Fin 12) (j : Nat) (room : j<rowDepth r) : j<4 ∧ level r j<4 :=
  ⟨room.trans_le (depth_max r).2,by unfold level;have H:=depth_max r;omega⟩
private theorem prices : ∀ (rt : Bool)(r : Fin 12)(j : Fin 4), j.val<rowDepth r →
    let k:=level r j.val
    let val:=(rowCaps rt r)[k]?.getD 0
    k<(rowCaps rt r).length ∧ 0<val ∧ val≤16 ∧ siblingSlot r j.val<49 ∧
    accessValid (capAddr rt r+word k) 1=true ∧ accessValid (word (0x1b009c+5*r.val)+word k) 1=true := by decide +kernel
theorem fields {x : BitVec 256} {d : Decoded} (hit : decode x=some d) (r : Fin 12) (j : Nat) (room : j<rowDepth r) :
    let k:=level r j
    0<cap d r k ∧ cap d r k≤16 ∧ d.digits r k≤cap d r k ∧ siblingSlot r j<49 ∧
      accessValid (capAddr d.route r+word k) 1=true ∧ accessValid (word (0x1b009c+5*r.val)+word k) 1=true := by
  intro k
  obtain ⟨len,a,b,c,e,f⟩:=prices d.route r ⟨j,(level_range r j room).1⟩ room
  exact ⟨a,b,(decoded_digits x d hit r).1 k len,c,e,f⟩
theorem leaf_range {x : BitVec 256} {d : Decoded} (hit : decode x=some d) (r : Fin 12) : d.leaves r<16 :=
  ((decoded_limits x d hit).2.1 r).trans_le (Nat.pow_le_pow_right (by decide) (depth_max r).2)
theorem slice_shift (r : Fin 12) (j : Fin 4) (leaf : Fin 16) (room : j.val<rowDepth r) :
    BinOp.eval (.w .srl) (word leaf.val) (BinOp.eval (.w .sub) (word (rowDepth r-1)) (word (level r j.val)))=word (leaf.val >>> j.val) := by
  have H : ∀(r : Fin 12)(j : Fin 4)(lf : Fin 16),j.val<rowDepth r →
       BinOp.eval (.w .srl) (word lf.val) (BinOp.eval (.w .sub) (word (rowDepth r-1)) (word (level r j.val)))=word (lf.val >>> j.val) := by decide +kernel
  exact H r j leaf room
theorem shift23 (n : Fin 16) : (word n.val <<< (32 : Nat)) >>> (9 : Nat)=word (n.val*2^23) := by fin_cases n <;> decide
#print axioms fields
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
abbrev headerRegs : List Reg := [.x9,.x2,.x13,.x17,.x21,.x23,.x25,.x27]
abbrev Outside (a : Word) : Prop := a.toNat<0xdffeb0 ∨ 0xdfff98≤a.toNat
theorem framed {s t : MachineState} (mem : workFrame s t) (a : Word) (range : Outside a) : t.getMem a=s.getMem a :=
  mem a (fun z hz=>by rcases List.mem_singleton.mp hz with rfl;exact range)

theorem Header.keep {s t : MachineState} (env : Header s)
    (regs : ∀j∈headerRegs,t.getReg j=s.getReg j) (mem : workFrame s t) : Header t :=
  ⟨(regs _ (by decide)).trans env.cursor,(regs _ (by decide)).trans env.stack,
    (regs _ (by decide)).trans env.across,(regs _ (by decide)).trans env.sliceMask,
    (regs _ (by decide)).trans env.stride,(regs _ (by decide)).trans env.modulus,
    (regs _ (by decide)).trans env.step,(regs _ (by decide)).trans env.level,
    (framed mem _ (by decide)).trans env.claim,(framed mem _ (by decide)).trans env.caps,
    (framed mem _ (by decide)).trans env.shapes,(framed mem _ (by decide)).trans env.digits⟩

private theorem fixed32 {s t : MachineState} (mem : workFrame s t) (a : Word) (h : Outside (alignToDword a)) :
    t.getWord32 a=s.getWord32 a := by unfold MachineState.getWord32;rw [framed mem _ h]
private theorem fixed8 {s t : MachineState} (mem : workFrame s t) (a : Word) (h : Outside (alignToDword a)) :
    t.getByte a=s.getByte a := by unfold MachineState.getByte;rw [framed mem _ h]
private theorem row32 (a : Nat) (lo : a≤0x1b009c) (j : Fin 12) : Outside (alignToDword (word a+word (4*j.val))) := by
  left;rw [show word a+word (4*j.val)=word (a+4*j.val) from (BitVec.ofNat_add ..).symm,
    alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have H:=j.isLt;omega)]
  have H:=j.isLt;omega
private theorem dByte (j : Fin 12) (k : Fin 5) : Outside (alignToDword (0x1b009c#64+word (5*j.val+k.val))) := by
  have H:=j.isLt;have G:=k.isLt
  left;rw [show 0x1b009c#64+word (5*j.val+k.val)=word (0x1b009c+(5*j.val+k.val)) from (BitVec.ofNat_add ..).symm,
    alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
private theorem tables_safe : ∀(r : Bool)(j : Fin 12)(k : Fin 5),
    Outside (alignToDword (word (0xffd726+12*r.toNat+j.val))) ∧ Outside (alignToDword (capAddr r j+word k.val)) := by
  decide +kernel
private theorem open_safe : ∀ j : Fin 49,Outside (openAddr j.val) ∧ Outside (openAddr j.val+8) ∧ Outside (openAddr j.val+16) := by
  decide +kernel

theorem DataAt.keep {d : Decoded} {m : Wire.Material} {s t : MachineState} (data : DataAt d m s) (mem : workFrame s t) :
    DataAt d m t := by
  let e:=data.decoded
  refine ⟨⟨(fixed32 mem _ (by decide)).trans e.height,(fixed32 mem _ (by decide)).trans e.owner,
    (fixed32 mem _ (by decide)).trans e.route,?_,?_,?_,?_,(framed mem _ (by decide)).trans e.position⟩,
    fun j=>(fixed8 mem _ (tables_safe d.route j 0).1).trans (data.shapes j),
    fun j k=>(fixed8 mem _ (tables_safe d.route j k).2).trans (data.caps j k),?_⟩
  · intro j;exact (fixed32 mem _ (row32 0x1b000c (by decide) j)).trans (e.owners j)
  · intro j;exact (fixed32 mem _ (row32 0x1b003c (by decide) j)).trans (e.leaves j)
  · intro j;exact (fixed32 mem _ (row32 0x1b006c (by decide) j)).trans (e.offsets j)
  · intro j k;exact (fixed8 mem _ (dByte j k)).trans (e.digits j k)
  · intro j
    have H:=open_safe j;have O:=data.openings j
    exact ⟨(framed mem _ H.1).trans O.1,(framed mem _ H.2.1).trans O.2.1,(framed mem _ H.2.2).trans O.2.2⟩
#print axioms DataAt.keep
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev onChanges : List Reg := [.x7,.x10,.x19,.x24,.x31]

private theorem cap_load (s : MachineState) (d : Decoded) (m : Wire.Material) (r : Fin 12) (k : Fin 5)
    (pc : s.pc=0x2e48#64) (ptr : s.getReg .x8=capAddr d.route r) (lvl : s.getReg .x22=word k.val)
    (data : DataAt d m s) (valid : accessValid (capAddr d.route r+word k.val) 1=true) (bound : cap d r k.val≤16) :
    let a:=b2e4c (b2e48 s)
    Steps verifyImage s 2 2 a ∧ a.pc=0x2e50#64 ∧ a.getReg .x7=word (cap d r k.val) ∧
       RegsPreserved [.x7,.x10] s a ∧ ∀q,a.getMem q=s.getMem q := by
  intro a
  let b:=b2e48 s
  have A:=b2e48_steps s pc (by trivial)
  have addr : b.getReg .x10+signExtend12 0#12=capAddr d.route r+word k.val := by
    change (s.getReg .x8+s.getReg .x22)+0#64=_;rw [ptr,lvl,BitVec.add_zero]
  have B:=b2e4c_steps b rfl (by rw [addr];exact valid)
  refine ⟨A.trans B,rfl,?_,?_,fun _=>rfl⟩
  · change ((b.getByte (b.getReg .x10+signExtend12 0#12)).zeroExtend 64)=_
    rw [addr];change (s.getByte (capAddr d.route r+word k.val)).zeroExtend 64=_
    rw [data.caps];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  · intro j h;cases j <;> first | exact (h (by decide)).elim | rfl

theorem on_entry (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (m : Wire.Material) (r : Fin 12)
    (j cur : Nat) (room : j<rowDepth r) (s : MachineState) (env : LevelAt d m r j cur s) :
    let k:=level r j
    ∃ (t : MachineState),Steps verifyImage s 9 9 t ∧ t.pc=0x2e6c#64 ∧ t.getReg .x7=word (cap d r k) ∧
      t.getReg .x19=word (cap d r k) ∧ t.getReg .x24=word (onTag d r j) ∧ t.getReg .x31=word (idx d r j) ∧
      RegsPreserved onChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  intro k
  obtain ⟨pos,lim,_,_,valid,_⟩:=fields hit r j room
  have ⟨jr,kr⟩:=level_range r j room
  let a:=b2e4c (b2e48 s)
  let b:=b2e50 a
  obtain ⟨A,ap,ac,ra,ma⟩:=cap_load s d m r ⟨k,by omega⟩ env.pc env.capPtr env.depth env.data valid lim
  have B:=b2e50_steps a ap (by trivial)
  change 0<cap d r k at pos
  change cap d r k≤16 at lim
  have nz : a.getReg .x7≠0#64 := by
    rw [ac];intro e
    have :=congrArg BitVec.toNat e
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : cap d r k<2^64)] at this
    change cap d r k=0 at this;omega
  have bp : b.pc=0x2e5c#64 := by simp [b,Result.toState_pc,b2e50Sym.res,E.eval,CmpOp.eval,nz]
  have si : b.getReg .x31=word (idx d r j) := by
    change BinOp.eval (.w .srl) (a.getReg .x6) (BinOp.eval (.w .sub) (a.getReg .x30) (a.getReg .x22))=_
    rw [ra _ (by decide),ra _ (by decide),ra _ (by decide),env.leaf,env.top,env.depth]
    exact slice_shift r ⟨j,jr⟩ ⟨d.leaves r,leaf_range hit r⟩ room
  have D:=b2e5c_steps b bp (by trivial)
  have one : idx d r j<16 := (Nat.shiftRight_le _ _).trans_lt (leaf_range hit r)
  refine ⟨_,(A.trans B).trans D,rfl,ac,ac,?_,si,?_,fun _=>rfl⟩
  · change b.getReg .x26 + ((b.getReg .x31 <<< (32 : Nat)) >>> (9 : Nat))=_
    have orig : b.getReg .x26=s.getReg .x26 := rfl
    rw [orig,env.chainBase,si,show (word (idx d r j) <<< (32 : Nat)) >>> (9 : Nat)=word (idx d r j*2^23) from shift23 ⟨_,one⟩]
    exact (BitVec.ofNat_add ..).symm
  · intro reg h;cases reg <;> first | exact (h (by decide)).elim | rfl
#print axioms on_entry
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev levelRanges : List (Nat×Nat) := [(0xdffed8,0xdfff98)]
abbrev levelFrame := MemEqOutside levelRanges
abbrev liveRegs : List Reg := headerRegs++[.x1,.x8,.x29,.x6,.x18,.x20,.x26,.x30,.x22,.x28]
theorem promote_frame {s t : MachineState} (mem : levelFrame s t) : workFrame s t := by
  intro a ha;apply mem a;intro z hz
  rcases List.mem_singleton.mp hz with rfl
  have H:=ha (0xdffeb0,0xdfff98) (by simp);rcases H with h|h
  · left;exact h.trans (by decide)
  · exact Or.inr h
theorem chain_frame {s t : MachineState} (mem : MemEqOutside [(0xdfff38,0xdfff98)] s t) : levelFrame s t := by
  intro a ha;apply mem a;intro z hz
  rcases List.mem_singleton.mp hz with rfl
  have H:=ha (0xdffed8,0xdfff98) (by simp);rcases H with h|h
  · left;exact h.trans (by decide)
  · exact Or.inr h
structure Live (d : Decoded) (m : Wire.Material) (r : Fin 12) (j : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  row : s.getReg .x1=word r.val
  capPtr : s.getReg .x8=capAddr d.route r
  digitPtr : s.getReg .x29=word (0x1b009c+5*r.val)
  leaf : s.getReg .x6=word (d.leaves r)
  openings : s.getReg .x18=openAddr (offset r+(guarded r).toNat)
  pairBase : s.getReg .x20=word (16+tag d r)
  chainBase : s.getReg .x26=word (baseTag d r j)
  top : s.getReg .x30=word (rowDepth r-1)
  depth : s.getReg .x22=word (level r j)
  prefixBase : s.getReg .x28=word (12+256*r.val)
  saved : s.getMem (forestSp+32)=word (4+256*r.val)
theorem LevelAt.live {s d m r j cur} (env : LevelAt d m r j cur s) : Live d m r j s :=
  ⟨env.fixed,env.data,env.row,env.capPtr,env.digitPtr,env.leaf,env.openings,env.pairBase,env.chainBase,
     env.top,env.depth,env.prefixBase,env.saved⟩
theorem Live.keep {s t d m r j} (env : Live d m r j s) (regs : ∀z∈liveRegs,t.getReg z=s.getReg z)
    (mem : levelFrame s t) : Live d m r j t := by
  have fm:=promote_frame mem
  exact ⟨env.fixed.keep (fun z hz=>regs z (List.mem_append_left _ hz)) fm,env.data.keep fm,
    (regs _ (by decide)).trans env.row,(regs _ (by decide)).trans env.capPtr,(regs _ (by decide)).trans env.digitPtr,
    (regs _ (by decide)).trans env.leaf,(regs _ (by decide)).trans env.openings,(regs _ (by decide)).trans env.pairBase,
    (regs _ (by decide)).trans env.chainBase,(regs _ (by decide)).trans env.top,(regs _ (by decide)).trans env.depth,
    (regs _ (by decide)).trans env.prefixBase,(mem _ (by decide)).trans env.saved⟩
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev onM (d : Decoded) (r : Fin 12) (j cur : Nat) :=
  chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) (Address.flat d.position) (onTag d r j) 28 0 cur (cap d r (level r j))
theorem on_chain (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (m : Wire.Material) (r : Fin 12)
    (j cur : Nat) (room : j<rowDepth r) (s : MachineState) (env : LevelAt d m r j cur s) :
    let n:=cap d r (level r j)
    SimRun verifyImage s (onM d r j cur) (9+31*n) (fun t x c=> Live d m r j t ∧ t.pc=0x2ee8#64 ∧ NodeAt t x ∧
      t.getReg .x31=word (idx d r j) ∧ t.getReg .x7=word n ∧ levelFrame s t ∧ c.cycles=9+172*n ∧ c.calls=n ∧ c.blocks=n) := by
  intro n
  obtain ⟨a,A,ap,ac,an,atg,ai,ra,ma⟩:=on_entry raw d hit m r j cur room s env
  obtain ⟨pos,lim,_,_,_,_⟩:=fields hit r j room
  have P : OnPathLoop.Fixed a (Address.flat d.position) := ⟨(ra _ (by decide)).trans env.fixed.stack,
    (ra _ (by decide)).trans env.fixed.cursor,(ma _).trans env.data.decoded.position,(ra _ (by decide)).trans env.fixed.modulus,
    (ra _ (by decide)).trans env.fixed.across,(ra _ (by decide)).trans env.fixed.sliceMask,(ra _ (by decide)).trans env.fixed.step⟩
  have N : OnPathLoop.represented a cur := ⟨(ra _ (by decide)).trans env.node.1,(ra _ (by decide)).trans env.node.2.1,(ra _ (by decide)).trans env.node.2.2⟩
  have ch:=OnPathLoop.chain (Address.flat d.position) (onTag d r j) n 0 cur a lim P
    (by rw [OnPathLoop.guardPC,if_neg (Nat.ne_of_gt pos)];exact ap) an (by simpa using atg) N
  refine (SimRun.steps_then A ch).conseq (Nat.le_refl _) ?_
  rintro t x c ⟨fee,⟨tp,_,node,fr,rt,rfl⟩,_,rfl⟩ _
  have fm : levelFrame s t := fun z hz=>(chain_frame fr z hz).trans (ma z)
  have keep : ∀z∈liveRegs,t.getReg z=s.getReg z := by
    intro z hz
    exact (rt z (by cases z <;> first | decide | exact ((by decide : ¬ _) hz).elim)).trans
      (ra z (by cases z <;> first | decide | exact ((by decide : ¬ _) hz).elim))
  exact ⟨env.live.keep keep fm,tp,node,(rt _ (by decide)).trans ai,(rt _ (by decide)).trans ac,fm,rfl,by simp [ExecCost.add,OnPathLoop.guardFee],by simp [ExecCost.add,OnPathLoop.guardFee]⟩
#print axioms on_chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
structure RowExit (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  pc : s.pc=0x2b84#64
  row : s.getReg .x1=word r.val
  saved : s.getMem (forestSp+32)=word (4+256*r.val)
  prefixBase : s.getReg .x28=word (12+256*r.val)
  node : NodeAt s cur
def NextAt (d : Decoded) (m : Wire.Material) (r : Fin 12) (j cur : Nat) (s : MachineState) :=
  if j+1=rowDepth r then RowExit d m r cur s else LevelAt d m r (j+1) cur s
def pairM (d : Decoded) (r : Fin 12) (j a b : Nat) : OracleComp HashSpec Nat := do
  let pair:=if idx d r j%2=0 then (a,b) else (b,a)
  let x ← HashSpec.query (nodeQuery (Address.flat d.position) (pairTag d r j) pair.1 pair.2 false)
  pure (project false x)
abbrev OtherAt (s : MachineState) (x : Nat) := s.getReg .x11=nodeLo x ∧ s.getReg .x12=nodeMiddle x false ∧ s.getReg .x10=nodeHigh x false
def PairTail : Prop := ∀ (raw : BitVec 256)(d : Decoded),decode raw=some d → ∀ (m : Wire.Material) (r : Fin 12) (j a b : Nat),
  j<rowDepth r → ∀ s : MachineState, Live d m r j s → s.pc=0x2fa4#64 → s.getReg .x31=word (idx d r j) →
  NodeAt s a → OtherAt s b → SimRun verifyImage s (pairM d r j a b) 90 (fun t x c=>
    NextAt d m r j x t ∧ levelFrame s t ∧ c.cycles≤100+ORACLE_QUERY_RISCV_CYCLES ∧ c.calls=1 ∧ c.blocks=1)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def reqChanges : List Reg := [.x5,.x10,.x11,.x12,.x14]
def projChanges : List Reg := [.x10,.x11,.x12,.x14,.x15,.x16,.x22,.x26]

theorem request_keep (s : MachineState) (x : BitVec 256) : RegsPreserved reqChanges s (writeHash (PairRequest.ready s) x) := by
  intro r hr;rw [writeHash_getReg]
  exact SymState.regsPreserved (st:=PairRequest.machine.res.st) (by decide) s _ r hr

theorem request_frame (s : MachineState) (x : BitVec 256) (sp : s.getReg .x2=forestSp) :
    levelFrame s (writeHash (PairRequest.ready s) x) := by
  have st : levelFrame s (PairRequest.ready s) := stack_frame s PairRequest.machine.res.st _ _ sp _ _ (by decide +kernel)
  have out := (PairRequest.regs s sp).2.2.2.2
  apply st.trans;intro a ha
  have far:=ha (0xdffed8,0xdfff98) (by simp)
  apply writeHash_getMem_ne <;>rw [out] <;>intro e <;>rw [e] at far <;>norm_num at far

theorem next_level (d : Decoded) (m : Wire.Material) (r : Fin 12) (j : Nat) (room : j<rowDepth r)
    (x : Nat) (s : MachineState) (env : Live d m r j s) (node : NodeAt (PairProject.after s) x) :
    NextAt d m r j x (PairProject.after s) := by
  let t:=PairProject.after s
  have reg : RegsPreserved projChanges s t:=SymState.regsPreserved (by decide) s _
  have mem : ∀q,t.getMem q=s.getMem q:=fun _=>rfl
  have klt:= (level_range r j room).2
  have p := PairProject.following s ⟨level r j,klt⟩ env.depth
  have head : Header t :=
    env.fixed.keep (by intro a h;apply reg;revert h;cases a <;>decide) (fun q _=>mem q)
  have data := env.data.keep (fun q _=>mem q)
  have row := (reg .x1 (by decide)).trans env.row
  have saved := (mem (forestSp+32)).trans env.saved
  have pre := (reg .x28 (by decide)).trans env.prefixBase
  by_cases last : j+1=rowDepth r
  · have zero : level r j=0:=by unfold level;omega
    unfold NextAt;rw [if_pos last];exact ⟨head,data,by simpa [zero] using p,row,saved,pre,node⟩
  · have step : level r j=level r (j+1)+1:=by unfold level;omega
    have kn : level r j≠0:=by omega
    have delta : word (level r j)+0xffffffffffffffff#64=word (level r (j+1)) := by
      rw [step];unfold word;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
    have eq : baseTag d r j=baseTag d r (j+1)+1048576 := by unfold baseTag;rw [step];omega
    have dt : word (baseTag d r j)+0xfffffffffff00000#64=word (baseTag d r (j+1)) := by
      rw [eq];unfold word;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
    unfold NextAt;rw [if_neg last]
    refine ⟨head,data,by simpa [kn] using p,row,(reg _ (by decide)).trans env.capPtr,
      (reg _ (by decide)).trans env.digitPtr,(reg _ (by decide)).trans env.leaf,(reg _ (by decide)).trans env.openings,
      (reg _ (by decide)).trans env.pairBase,?_,(reg _ (by decide)).trans env.top,?_,pre,saved,node⟩
    · change s.getReg .x26+s.getReg .x27=_;rw [env.chainBase,env.fixed.level,dt]
    · change s.getReg .x22+0xffffffffffffffff#64=_;rw [env.depth,delta]
#print axioms request_frame
#print axioms next_level
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev pair (i a b : Nat) := if i%2=0 then (a,b) else (b,a)
abbrev LeftAt (s : MachineState) (x : Nat) := s.getReg .x5=nodeLo x ∧ s.getReg .x19=nodeMiddle x false ∧ s.getReg .x7=nodeHigh x false
def selectRegs : List Reg := [.x5,.x7,.x10,.x11,.x12,.x19]
theorem reorder (i a b : Nat) (bound : i<16) (s : MachineState) (p : s.pc=0x2fa4#64) (v : s.getReg .x31=word i)
    (l : NodeAt s a) (r : OtherAt s b) :
    ∃t k,Steps verifyImage s k k t ∧ k≤9 ∧ t.pc=0x2db4#64 ∧ LeftAt t (pair i a b).1 ∧ OtherAt t (pair i a b).2 ∧
       RegsPreserved selectRegs s t ∧ ∀q,t.getMem q=s.getMem q := by
  let u:=b2fa4 s
  have U:=b2fa4_steps s p (by trivial)
  have succ : ∀j : Fin 16,((word j.val &&& 1#64)==0#64)=decide (j.val%2=0) := by decide +kernel
  have next : u.pc=(if i%2=0 then 0x2da8#64 else 0x2fac#64):=by
    change (if ((s.getReg .x31 &&& 1#64)==0#64) then 0x2da8#64 else 0x2fac#64)=_
    rw [v,show ((word i &&& 1#64)==0#64)=decide (i%2=0) from succ ⟨i,bound⟩];simp
  have ru : RegsPreserved [.x5] s u:=SymState.regsPreserved (by decide) s _
  by_cases even : i%2=0
  · let t:=b2da8 u
    have T:=b2da8_steps u (by simpa [even] using next) (by trivial)
    have rt : RegsPreserved [.x5,.x19,.x7] u t:=SymState.regsPreserved (by decide) u _
    simp only [pair,if_pos even]
    exact ⟨t,5,U.trans T,by decide,rfl,⟨l.1,l.2.1,l.2.2⟩,r,ru.trans rt (by decide) (by decide),fun _=>rfl⟩
  · let t:=b2fac u
    have T:=b2fac_steps u (by simpa [even] using next) (by trivial)
    have rt : RegsPreserved selectRegs u t:=SymState.regsPreserved (by decide) u _
    simp only [pair,if_neg even]
    exact ⟨t,9,U.trans T,by decide,rfl,⟨r.1,r.2.1,r.2.2⟩,⟨l.1,l.2.1,l.2.2⟩,ru.trans rt (by decide) (by decide),fun _=>rfl⟩

theorem make_tag (d : Decoded) (r : Fin 12) (j : Nat) (h : idx d r j<16) (s : MachineState)
    (p : s.pc=0x2db4#64) (base : s.getReg .x20=word (16+tag d r)) (k : s.getReg .x22=word (level r j))
    (index : s.getReg .x31=word (idx d r j)) :
    ∃t,Steps verifyImage s 5 5 t ∧ t.pc=0x2dc8#64 ∧ t.getReg .x14=word (pairTag d r j) ∧
       RegsPreserved [.x14,.x15] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2db4 s
  have half : ∀n : Fin 16,(BinOp.eval (.w .srl) (word n.val) 1#64) <<< 23=word ((n.val/2)*2^23) := by decide +kernel
  have sh : word (level r j) <<< 20=word (level r j*2^20) := by
    apply BitVec.eq_of_toNat_eq;simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]
  refine ⟨t,b2db4_steps s p (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change s.getReg .x20+(s.getReg .x22 <<< 20)+((BinOp.eval (.w .srl) (s.getReg .x31) 1#64) <<< 23)=_
  rw [base,k,index,sh,show (BinOp.eval (.w .srl) (word (idx d r j)) 1#64) <<< 23=word ((idx d r j/2)*2^23) from half ⟨_,h⟩,
    ←BitVec.ofNat_add,←BitVec.ofNat_add]
#print axioms reorder
#print axioms make_tag
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem hash_and_advance (d : Decoded) (m : Wire.Material) (r : Fin 12) (j a b : Nat) (room : j<rowDepth r)
    (s : MachineState) (p : s.pc=0x2dc8#64) (env : Live d m r j s) (tagged : s.getReg .x14=word (pairTag d r j))
    (l : LeftAt s a) (rr : OtherAt s b) :
    SimRun verifyImage s (qQuery (nodeQuery (Address.flat d.position) (pairTag d r j) a b false)) 32
    (fun t ans fee=> NextAt d m r j (project false ans) t ∧ levelFrame s t ∧ fee.cycles≤47+ORACLE_QUERY_RISCV_CYCLES ∧ fee.calls=1 ∧ fee.blocks=1) := by
  have req:=PairRequest.run s p env.fixed.stack env.fixed.cursor _ _ _ _ env.data.decoded.position tagged l.1 l.2.1 l.2.2 rr.1 rr.2.1 rr.2.2
  apply req.then_steps_var (M:=18)
  rintro h ans fee ⟨rfl,rfl⟩ _
  let h:=writeHash (PairRequest.ready s) ans
  let t:=PairProject.after h
  have R:=request_keep s ans
  have F:=request_frame s ans env.fixed.stack
  have live:=env.keep (by intro a ha;apply R;revert ha;cases a <;>decide) F
  have z:=PairRequest.regs s env.fixed.stack
  have hp : h.pc=0x2e00#64:=by rw [show h.pc=(PairRequest.ready s).pc+4#64 from writeHash_pc ..,z.1];rfl
  have G:=writeHash_getMem_words (PairRequest.ready s) ans
  rw [z.2.2.2.2] at G
  have node : NodeAt t (project false ans):=PairProject.node h ans live.fixed.stack live.fixed.modulus live.fixed.across live.fixed.sliceMask G.1 G.2.1 G.2.2.1 G.2.2.2
  exact ⟨18,_,t,le_rfl,PairProject.steps h hp live.fixed.stack,next_level d m r j room _ h live node,
    fun q f=>(PairProject.mem h q).trans (F q f),by have:=PairProject.cost;change 13+130+PairProject.machine.res.cycles≤47+130;omega,rfl,rfl⟩

theorem pair_tail : PairTail := by
  intro raw d hit m r j a b room s live pc index l rr
  have leaf:=(decoded_limits raw d hit).2.1 r
  have h : idx d r j<16:=by
    unfold idx;rw [Nat.shiftRight_eq_div_pow]
    have :=Nat.div_le_self (d.leaves r) (2^j)
    unfold rowDepth at leaf;split at leaf <;>omega
  obtain ⟨u,n,U,cost,pu,x,y,ru,mu⟩:=reorder (idx d r j) a b h s pc index l rr
  have liveU:=live.keep (by intro a ha;apply ru;revert ha;cases a <;>decide) (fun q _=>mu q)
  obtain ⟨v,V,pv,tagged,rv,mv⟩:=make_tag d r j h u pu liveU.pairBase liveU.depth ((ru _ (by decide)).trans index)
  have liveV:=liveU.keep (by intro a ha;apply rv;revert ha;cases a <;>decide) (fun q _=>mv q)
  have xx : LeftAt v (pair (idx d r j) a b).1:=⟨(rv _ (by decide)).trans x.1,(rv _ (by decide)).trans x.2.1,(rv _ (by decide)).trans x.2.2⟩
  have yy : OtherAt v (pair (idx d r j) a b).2:=⟨(rv _ (by decide)).trans y.1,(rv _ (by decide)).trans y.2.1,(rv _ (by decide)).trans y.2.2⟩
  have H:=SimRun.map (project false) (hash_and_advance d m r j _ _ room v pv liveV tagged xx yy)
  have E : pairM d r j a b=project false <$> qQuery (nodeQuery (Address.flat d.position) (pairTag d r j) (pair (idx d r j) a b).1 (pair (idx d r j) a b).2 false) := by
    unfold pairM pair;rw [map_eq_bind_pure_comp];rfl
  rw [E]
  apply (SimRun.steps_then (U.trans V) H).conseq (by omega)
  rintro t x fee ⟨paid,⟨ans,⟨done,mem,price,calls,blocks⟩,rfl⟩,_,rfl⟩ _
  exact ⟨done,fun q h=>(mem q h).trans ((mv q).trans (mu q)),by change n+5+paid.cycles≤_;omega,
    by simpa only [ExecCost.add,Nat.zero_add] using calls,by simpa only [ExecCost.add,Nat.zero_add] using blocks⟩
#print axioms pair_tail
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner.PairTailProof
end
