import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.GrindIngress
import ShrincsGolfCandidate.Caps2833.Signer.SignParamMemory
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.Signer.CopyRegisters

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
abbrev sp:Word:=0xdffe70#64
abbrev word (n : Nat) : Word:=.ofNat 64 n
abbrev slot (n : Nat) : Word:=sp+word n
abbrev routeWord (p : Logical.Position) : Word := if route p then 1#64 else 0#64
abbrev mask (p : Logical.Position) : Word := if route p then 0xffffffffffffffff#64 else 0xfffffffffffffffe#64
abbrev hhBase (r : Bool) : Word := if r then 0xffc5a4#64 else 0xffc594#64
abbrev before (p : Logical.Position) (k : Fin 4) := (if route p then 37 else 38)-HtRoute.consumed k
abbrev loc (p : Logical.Position) (k : Fin 4) := Address.loc p/Address.stride k
abbrev height (p : Logical.Position) (k : Fin 4) := (params (route p) k.val).height
abbrev touched : List Reg := [.x1,.x9,.x10,.x11,.x12,.x13,.x14,.x16,.x18,.x21]
def frame (s t : MachineState) := ∀a:Word,a∉[slot 96,slot 104,slot 112,slot 120,slot 128] → t.getMem a=s.getMem a
structure Input (s : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4) : Prop where
  pc : s.pc=0x1a58#64
  stack : s.getReg .x2=sp
  layer : s.getReg .x20=word k.val
  coord : s.getReg .x13=word (loc p k)
  bits : s.getReg .x16=word (before p k)
  hh : s.getMem (slot 64)=hhBase (route p)
  maskAt : s.getMem (slot 72)=mask p
  routeAt : s.getMem (slot 80)=routeWord p
  secret : readBuffer s 0 32=sk
  rom : rodata s
structure Output (s t : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4) : Prop where
  args : Stage.Input t sk p k
  link : t.getReg .x1=0x1ae4#64
  regs : RegsPreserved touched s t
  mem : frame s t
  heightAt : t.getMem (slot 112)=word (height p k)
  parentAt : t.getMem (slot 96)=word (HtRoute.parent p k)
  remainAt : t.getMem (slot 104)=word (HtRoute.remaining p k)
  saved18 : t.getMem (slot 120)=s.getReg .x18
  saved15 : t.getMem (slot 128)=s.getReg .x15
  tree : t.getReg .x9=word (treeId p k)
  leaf : t.getReg .x18=word (leafId p k)
  tableOffset : t.getReg .x21=word (4*k.val)
def Run := ∀ (s : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4), Input s sk p k →
  ∃ t,Steps signImage s 35 35 t ∧ Output s t sk p k
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
def tailWords : List (BitVec 32) := [0xfff00513#32,0xb5153b#32,0xfff54513#32,0xd57533#32,0xb6d6b3#32,0x6b13823#32,0x40b8083b#32,0x183593#32,0x7013423#32,0x100613#32,0x1061633#32,0x6d13023#32,0xd60633#32,0xfff58593#32,0xc5f4b3#32,0xffda0593#32,0x15b593#32,0x4813603#32,0xb675b3#32,0x40b005bb#32,0x3e5f593#32,0xb5093b#32,0xa061b#32,0x8810513#32,0x5013583#32,0x48693#32,0x90713#32,0xfffff097#32,0x6b8080e7#32]
theorem actual : CodeAt signImage 0x1a70#64 tailWords := Code.codeAt 668 _ (by decide) (by decide +kernel)
shrincs_block tailSym := symRun {noAlias:=true} tailWords 0x1a70#64 29
abbrev tail (s : MachineState) := tailSym.res.toState s
theorem tail_run (s : MachineState) (p : s.pc=0x1a70#64) (ss : s.getReg .x2=sp) :
    Steps signImage s 29 29 (tail s) := by
  apply symRun_sound tailSym actual s p
  simp only [Result.obligs,tailSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide
theorem tail_clean (s : MachineState) : RegsPreserved touched s (tail s) :=
  SymState.regsPreserved (by decide) s _
theorem tail_frame (s : MachineState) (ss : s.getReg .x2=sp) (x : Word)
    (hx : x∉[slot 96,slot 104,slot 112]) : (tail s).getMem x=s.getMem x := by
  change memEval s tailSym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  simp only [tailSym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> (intro eq;apply hx;subst x;simp [Addr.eval,E.eval,BinOp.eval,ss,slot,sp,word])
#print axioms tail_run
#print axioms tail_frame
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
structure Tables (s : MachineState) (p : Logical.Position) : Prop where
  savedMask : s.getMem (slot 88)=0xffffffff#64
  baseHeight : s.getMem (slot 56)=LimbDivision.rowBase HHBASE_offset (route p)
  baseDivisor : s.getMem (slot 48)=LimbDivision.rowBase DD_offset (route p)
  packedDest : s.getReg .x8=0x11810#64
  stride : s.getReg .x26=24#64
  highBase : s.getMem (slot 40)=0x11ba0#64
  boundsBase : s.getMem (slot 32)=LimbDivision.rowBase BOUND_offset (route p)
  countBase : s.getMem (slot 16)=address layerCount_offset
  row : s.getMem (slot 24)=word (4*(route p).toNat)
  routeOffset : s.getMem (slot 0)=word (16*(route p).toNat)
  bin : s.getReg .x22=0x12000#64
  rbase : s.getReg .x24=36079#64
  rsecond : s.getReg .x25=22193#64
structure Output (s t : MachineState) (sk : SecretKey) (f : Forest.Signed) : Prop where
  input : Caller.Input t sk f.decode.position 0
  tables : Tables t f.decode.position
  returnSlot : t.getMem HtEntry.savedRA=s.getReg .x1
  claims : ∀j:Fin 4,t.getMem (HtEntry.claimOffset j)=word (f.claim.toNat/2^(64*j.val))
  savedFrame : ∀a:Word,HtEntry.outside a → t.getMem a=s.getMem a
  secretFrame : Frame s t
  forest : ForestMaterial t f
  x15 : t.getReg .x15=0#64
  x18 : t.getReg .x18=36#64
  x19 : t.getReg .x19=0#64
def Run := ∀(s : MachineState) (sk : SecretKey) (f : Forest.Signed),s.pc=0x18d4#64 → s.getReg .x2=0xe00000#64 →
    readBuffer s 0 32=sk → rodata s → ForestMaterial s f → ∃t,Steps signImage s 77 77 t ∧ Output s t sk f
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
def ws : List (BitVec 32) := [0x1e69693#32,0xd67633#32,0xc506b3#32,0x271513#32,0xa13c23#32,0x2400913#32,0xfff5c513#32,0x4a13423#32,0x4e13823#32,0x471713#32,0xffb517#32,0xc0850513#32,0xe50533#32,0x4a13023#32,0xffb517#32,0xb7850513#32,0xe50533#32,0x2a13c23#32,0x1800d13#32,0x12b37#32,0x810b041b#32,0xffb517#32,0xbfc50513#32,0xe50533#32,0x2a13823#32,0xba0b051b#32,0x2a13423#32,0xffb517#32,0xc0850513#32,0xa13823#32,0xffb517#32,0xb9850513#32,0xe13023#32,0xe50533#32,0x2a13023#32,0x9537#32,0xcef50c1b#32,0x5537#32,0x6b150c9b#32,0x5d13c23#32,0x540006f#32]
theorem actual : CodeAt signImage 0x1964#64 ws := Code.codeAt 601 _ (by decide) (by decide +kernel)
shrincs_block bootSym := symRun {noAlias:=true} ws 0x1964#64 41
abbrev boot (s : MachineState) := bootSym.res.toState s
theorem steps (s : MachineState) (pc : s.pc=0x1964#64) (ss : s.getReg .x2=sp) :
    Steps signImage s 41 41 (boot s) := by
  apply symRun_sound bootSym actual s pc
  simp only [Result.obligs,bootSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide
theorem frame (s : MachineState) (ss : s.getReg .x2=sp) (a : Word) (free : a.toNat<sp.toNat ∨ (sp+96#64).toNat≤a.toNat) :
    (boot s).getMem a=s.getMem a := by
  change memEval s bootSym.res.st.mem a=_
  apply memEval_eq_of_ne;intro e he eq
  subst a
  simp only [bootSym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Addr.eval,E.eval,BinOp.eval,ss] at free
  all_goals exact (by decide : ¬_) free
#print axioms frame
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
theorem generic_frame {s t : MachineState} (mem : ∀ a : Word,HtEntry.outside a → t.getMem a=s.getMem a) : Frame s t := by
  intro a ha;apply mem a
  change a.toNat<14679664 ∨ 14680064≤a.toNat
  rw [sign_dataBase] at ha;omega
theorem forest_frame {s t : MachineState} (f : Forest.Signed) (m : ForestMaterial s f)
    (mem : ∀ a : Word,HtEntry.outside a → t.getMem a=s.getMem a) : ForestMaterial t f := by
  have K (a : Nat) (v : Nat) (small : a<0x200000) (before : wordAt s a v) : wordAt t a v := by
    apply (mem _ ?_).trans before;left
    change (BitVec.ofNat 64 a).toNat<14679664;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  refine ⟨K _ _ (by decide) m.position,fun i=>K _ _ (by have I:=i.isLt;omega) (m.claim i),
    fun i=>K _ _ (by have I:=i.isLt;omega) (m.salt i),?_⟩
  intro i
  have R : f.decode.route.toNat≤1 := by cases f.decode.route <;> decide
  have I := i.isLt
  have h:=m.opened i
  exact ⟨K _ _ (by omega) h.1,K _ _ (by omega) h.2.1,K _ _ (by omega) h.2.2⟩
#print axioms forest_frame
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
structure Setup (s : MachineState) (p : Logical.Position) : Prop where
  stack : s.getReg .x2=sp
  marker : s.getReg .x11=HtRoute.marker p
  route : s.getReg .x14=routeWord p
  mask32 : s.getReg .x29=0xffffffff#64
theorem savedMask (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 88)=0xffffffff#64 := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem baseHeight (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 56)=LimbDivision.rowBase HHBASE_offset (route p) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem baseDivisor (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 48)=LimbDivision.rowBase DD_offset (route p) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem highBase (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 40)=0x11ba0#64 := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem boundsBase (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 32)=LimbDivision.rowBase BOUND_offset (route p) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem countBase (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 16)=address layerCount_offset := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem row (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 24)=word (4*(route p).toNat) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem routeOffset (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 0)=word (16*(route p).toNat) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem heightBase (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 64)=hhBase (route p) := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem biasMask (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 72)=mask p := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem routeBit (s : MachineState) (p : Logical.Position) (h : Setup s p) :
    (boot s).getMem (slot 80)=routeWord p := by
  simp [boot,Result.toState_getMem,bootSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.route,h.marker,h.mask32]
  <;> cases rt:route p <;> (first | (simp [routeWord,HtRoute.marker,hhBase,mask,rt] <;> rfl) | rfl)
theorem tables (s : MachineState) (p : Logical.Position) (h : Setup s p) : Tables (boot s) p :=
  ⟨savedMask s p h,baseHeight s p h,baseDivisor s p h,rfl,rfl,highBase s p h,boundsBase s p h,countBase s p h,
   row s p h,routeOffset s p h,rfl,rfl,rfl⟩
#print axioms tables
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

theorem run : Run := by
  intro s sk f pc oldSP secret rom forest
  let p:=f.decode.position
  let a:=b18d4 s
  let b:=b1904 a
  let u:=b1934 b
  let t:=boot u
  obtain ⟨sa,ap,as_,link,af⟩:=HtEntry.enter s pc oldSP
  obtain ⟨ab,bp,bbase,claims,bf,blink⟩:=HtEntry.load_claim a ap as_
  have memB (x : Word) (free : HtEntry.outside x) : b.getMem x=s.getMem x := (bf x free).trans (af x free)
  have fpos : b.getMem 0x1100#64=word (Address.flat p) := (memB _ (by left;decide)).trans forest.position
  obtain ⟨bu,up,flat,marker,bit,nbits,z15,z19,z20,uf⟩:=HtRoute.dispatch b bp p bbase fpos
  have us : u.getReg .x2=sp := as_
  have ⟨um12,um13,um29⟩:=HtBoot.additional b p marker
  have su : Setup u p := ⟨us,marker,bit,um29⟩
  have ut:=steps u up us
  have lastFrame (x : Word) (free : HtEntry.outside x) : t.getMem x=s.getMem x := by
    exact (frame u us x (by change x.toNat<14679664 ∨ 14679760≤x.toNat;change x.toNat<14679664 ∨ 14680064≤x.toNat at free;omega)).trans
      ((uf x).trans (memB x free))
  have raw:=generic_frame lastFrame
  have here : t.getReg .x13=word (loc p 0) := by
    change (b1964 u).getReg .x13=word (Address.loc p/1)
    rw [Nat.div_one];exact HtBoot.normalized_at u p flat um12 um13
  have bitRem : t.getReg .x16=word (before p 0) := by
    change u.getReg .x16=word (before p 0)
    rw [nbits];unfold before;cases rt:route p <;>rfl
  have entered : Caller.Input t sk p 0 :=
    ⟨rfl,us,z20,here,bitRem,heightBase u p su,biasMask u p su,routeBit u p su,
      (frame_sk s t raw).trans secret,frame_rodata s t rom raw⟩
  have ra : t.getMem HtEntry.savedRA=s.getReg .x1 :=
    (frame u us _ (by right;decide)).trans ((uf _).trans (blink.trans link))
  have claim (j : Fin 4) : t.getMem (HtEntry.claimOffset j)=word (f.claim.toNat/2^(64*j.val)) := by
    have mem:=frame u us (HtEntry.claimOffset j) (by right;fin_cases j <;> decide)
    have oldInput:=af (HtEntry.inputClaim j) (by left;fin_cases j <;> decide)
    exact mem.trans ((uf _).trans ((claims j).trans (oldInput.trans (forest.claim j))))
  exact ⟨t,((sa.trans ab).trans bu).trans ut,⟨entered,tables u p su,ra,claim,lastFrame,raw,forest_frame f forest lastFrame,z15,rfl,z19⟩⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Boot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def remWord (l h : Word):Word:=(wordResult .sub (l.truncate 32) (h.truncate 32)).signExtend 64
def lowMask (h : Word):Word:=(wordResult .sll (0xffffffff#32) (h.truncate 32)).signExtend 64 ^^^ 0xffffffffffffffff#64
def bias (m l : Word):Word:=(wordResult .sub 0 ((m &&& (if (l+0xfffffffffffffffd#64).ult 1#64 then 1#64 else 0#64)).truncate 32)).signExtend 64 &&& 62#64
def wrap (j val : Word):Word:=((if j.ult 1#64 then 1#64 else 0#64)+0xffffffffffffffff#64) &&& ((1#64 <<< (j.toNat%64))+val)

theorem localSmall (p : Logical.Position) (k : Fin 4) : loc p k<2^64 := by
  apply (Nat.div_le_self _ _).trans_lt
  by_cases z:Address.deep p
  · exact (Address.local_deep p z).2.trans (by decide)
  · exact (Address.local_short p z).2.2.trans (by decide)

theorem small_params (p : Logical.Position) (k : Fin 4) : HtRoute.radix p k≤1024 ∧ height p k<64 := by
  cases rt:route p <;>fin_cases k <;>simp [HtRoute.radix,height,rt,params]
theorem rem_math (p : Logical.Position) (k : Fin 4) :
    remWord (word (before p k)) (word (height p k))=word (HtRoute.remaining p k) := by
  unfold before height HtRoute.remaining
  cases rt:route p <;> fin_cases k <;>rfl
theorem mask_math (p : Logical.Position) (k : Fin 4) :
    lowMask (word (height p k))=word (HtRoute.radix p k-1) := by
  unfold height HtRoute.radix;cases rt:route p <;>fin_cases k <;>rfl
theorem bias_math (p : Logical.Position) (k : Fin 4) :
    bias (mask p) (word k.val)=word (if k.val=3 ∧ route p=true then 62 else 0) := by
  unfold mask;cases rt:route p <;>fin_cases k <;>rfl

theorem parent_math (p : Logical.Position) (k : Fin 4) :
    word (loc p k) >>> ((word (height p k)).toNat%64)=word (HtRoute.parent p k) := by
  have sm:=localSmall p k;have k64:height p k<64 :=(small_params p k).2
  have H : HtRoute.parent p k<2^64 :=(Nat.div_le_self (loc p k) _).trans_lt sm
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,
    Nat.mod_eq_of_lt (by omega : height p k<2^64),Nat.mod_eq_of_lt k64,Nat.mod_eq_of_lt H,Nat.shiftRight_eq_div_pow]
  rfl
theorem index_math (p : Logical.Position) (k : Fin 4) :
    lowMask (word (height p k)) &&& word (loc p k)=word (HtRoute.index p k) := by
  have sm:=localSmall p k
  have lim:HtRoute.radix p k≤1024:=(small_params p k).1
  have H : HtRoute.index p k<2^64 :=(Nat.mod_le (loc p k) _).trans_lt sm
  rw [mask_math];apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (by omega : HtRoute.radix p k-1<2^64),Nat.mod_eq_of_lt H]
  unfold HtRoute.radix HtRoute.index
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod];rfl

theorem tagged (p : Logical.Position) (k : Fin 4) :
    wrap (word (HtRoute.remaining p k)) (word (HtRoute.parent p k))=word (treeId p k) := by
  rw [show treeId p k=(if HtRoute.remaining p k=0 then 0 else 2^(HtRoute.remaining p k)+HtRoute.parent p k) from (HtRoute.tree_number p k).symm]
  generalize HtRoute.parent p k=y
  have H : HtRoute.remaining p k=28 ∨ HtRoute.remaining p k=27 ∨ HtRoute.remaining p k=18 ∨ HtRoute.remaining p k=17 ∨
      HtRoute.remaining p k=9 ∨ HtRoute.remaining p k=8 ∨ HtRoute.remaining p k=0 := by
    unfold HtRoute.remaining;cases rt:route p <;>fin_cases k <;>decide
  rcases H with h|h|h|h|h|h|h <;> rw [h]
  all_goals first
    | (rw [if_pos (by decide : (0:Nat)=0)];change (0#64 &&& _)=0#64;simp)
    | (rw [if_neg (by decide)];unfold word;rw [BitVec.ofNat_add];change (BitVec.allOnes 64 &&& _)=_;rw [BitVec.allOnes_and];rfl)
private theorem small_add (a b:Nat) (hn:a+b<2^31):
    (((BitVec.ofNat 64 a).truncate 32+(BitVec.ofNat 64 b).truncate 32).signExtend 64)=BitVec.ofNat 64 (a+b):=by
  let v:BitVec 32:=(BitVec.ofNat 64 a).truncate 32+(BitVec.ofNat 64 b).truncate 32
  have num:v.toNat=a+b:=by
    simp only [v,BitVec.truncate,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  have ms:v.msb=false:=by rw [BitVec.msb_eq_decide,num];exact decide_eq_false (by omega)
  change v.signExtend 64=_
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]
theorem leaf_math (p : Logical.Position) (k : Fin 4) :
    (wordResult .add ((word (HtRoute.index p k)).truncate 32) ((bias (mask p) (word k.val)).truncate 32)).signExtend 64=word (leafId p k) := by
  rw [bias_math]
  have N : HtRoute.index p k < HtRoute.radix p k:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have lim:HtRoute.radix p k≤1024:=(small_params p k).1
  have sm : HtRoute.index p k+(if k.val=3 ∧ route p=true then 62 else 0)<2^31 := by split <;>omega
  exact (small_add _ _ sm).trans (congrArg word (HtRoute.leaf_number p k))
#print axioms index_math
#print axioms tagged
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
abbrev header (s : MachineState) := b1a6c (b1a58 s)
abbrev addr (r : Bool) (k : Fin 4) := Parameters.address (Parameters.HH_offset+4*Parameters.layer r k)
theorem haddr {s : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} (h : Input s sk p k) :
    (b1a58 s).getReg .x10=addr (route p) k ∧ (b1a58 s).getReg .x21=word (4*k.val) := by
  have H : s.getMem (s.getReg .x2+64#64)=hhBase (route p) := by rw [h.stack];exact h.hh
  constructor
  · simp only [b1a58,Result.toState_getReg,b1a58Sym.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,h.layer,H]
    cases rt:route p <;>fin_cases k <;>rfl
  · change s.getReg .x20 <<< 2=_
    rw [h.layer];fin_cases k <;>rfl

theorem prefix_frame {s : MachineState} (ss : s.getReg .x2=sp) (x : Word) (hx : x∉[slot 120, slot 128]) :
    (header s).getMem x=s.getMem x := by
  change memEval s b1a58Sym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  simp only [b1a58Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> (intro eq;apply hx;subst x;simp [Addr.eval,E.eval,BinOp.eval,ss,slot,sp,word])

theorem prefix_save (s : MachineState) (ss : s.getReg .x2=sp) :
    (header s).getMem (slot 120)=s.getReg .x18 ∧ (header s).getMem (slot 128)=s.getReg .x15 := by
  change (b1a58 s).getMem (slot 120)=_ ∧ (b1a58 s).getMem (slot 128)=_
  simp [b1a58,Result.toState_getMem,b1a58Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,ss,sp,slot,word]

theorem header_run {s : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} (h : Input s sk p k) :
    Steps signImage s 6 6 (header s) ∧ (header s).pc=0x1a70#64 ∧
       (header s).getReg .x11=word (height p k) ∧ (header s).getReg .x21=word (4*k.val) ∧
       RegsPreserved [.x10,.x11,.x21] s (header s) := by
  let a:=b1a58 s
  have A:=b1a58_steps s h.pc (by simp only [Result.obligs,b1a58Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.stack];decide)
  obtain ⟨ad,ofs⟩:=haddr h
  have ad0 : a.getReg .x10+signExtend12 0#12=addr (route p) k := by change (b1a58 s).getReg .x10+0#64=_;rw [BitVec.add_zero,ad]
  have ok : accessValid (addr (route p) k) 4=true := by cases rt:route p <;>fin_cases k <;>decide +kernel
  have B:=b1a6c_steps a rfl (by rw [ad0];exact ok)
  have f (x : Word) (hx : x∉[slot 120,slot 128]) : a.getMem x=s.getMem x := prefix_frame h.stack x hx
  have rom : rodata a := by
    intro x lo hi;rw [f];exact h.rom x lo hi
    rw [sign_dataBase] at lo
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro (rfl|rfl) <;> exact (by decide : ¬0xf94980≤_) lo
  have H:=(Parameters.layout_loaded rom (route p) k).2.1
  refine ⟨A.trans B,rfl,?_,ofs,?_⟩
  · change (LoadKind.read a (a.getReg .x10+signExtend12 0#12) .wu)=_
    rw [ad0];apply BitVec.eq_of_toNat_eq
    change ((a.getWord32 _).zeroExtend 64).toNat=(word (height p k)).toNat
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,H]
  · intro j hj;cases j <;>first | exact (hj (by decide)).elim | rfl
#print axioms header_run
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
structure TailInput (s : MachineState) (p : Logical.Position) (k : Fin 4) : Prop where
  stack : s.getReg .x2=sp
  layer : s.getReg .x20=word k.val
  coord : s.getReg .x13=word (loc p k)
  bits : s.getReg .x16=word (before p k)
  hh : s.getReg .x11=word (height p k)
  maskAt : s.getMem (slot 72)=mask p
  routeAt : s.getMem (slot 80)=routeWord p

theorem saved (s : MachineState) (p : Logical.Position) (k : Fin 4) (h : TailInput s p k) :
    (tail s).getMem (slot 112)=word (height p k) ∧ (tail s).getMem (slot 96)=word (HtRoute.parent p k) ∧
    (tail s).getMem (slot 104)=word (HtRoute.remaining p k) := by
  constructor
  · simp [tail,Result.toState_getMem,tailSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,slot,sp,word,h.hh]
  constructor
  · simpa [tail,Result.toState_getMem,tailSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,h.coord,h.hh,slot,sp,word] using
      parent_math p k
  · simpa [tail,Result.toState_getMem,tailSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,h.bits,h.hh,slot,sp,word,remWord] using
      rem_math p k

theorem real_tree (s : MachineState) (p : Logical.Position) (k : Fin 4) (h : TailInput s p k) :
    (tail s).getReg .x9=word (treeId p k) := by
  have E : (tail s).getReg .x9=wrap (remWord (s.getReg .x16) (s.getReg .x11))
      ((s.getReg .x13) >>> ((s.getReg .x11).toNat%64)) := rfl
  rw [E,h.bits,h.hh,h.coord,parent_math,rem_math,tagged]
theorem real_leaf (s : MachineState) (p : Logical.Position) (k : Fin 4) (h : TailInput s p k) :
    (tail s).getReg .x18=word (leafId p k) := by
  have E : (tail s).getReg .x18=(wordResult .add ((lowMask (s.getReg .x11) &&& s.getReg .x13).truncate 32)
      ((bias (s.getMem (s.getReg .x2+72#64)) (s.getReg .x20)).truncate 32)).signExtend 64 := by
    simp only [tail,Result.toState_getReg,tailSym.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,bias,lowMask]
    rfl
  have m : s.getMem (s.getReg .x2+72#64)=mask p := by rw [h.stack];exact h.maskAt
  rw [E,h.hh,h.coord,h.layer,m,index_math,leaf_math]
theorem exit_regs (s : MachineState) (p : Logical.Position) (k : Fin 4) (h : TailInput s p k) :
    (tail s).pc=0x1194#64 ∧ (tail s).getReg .x1=0x1ae4#64 ∧ (tail s).getReg .x10=0xdffef8#64 ∧
    (tail s).getReg .x11=routeWord p ∧ (tail s).getReg .x12=word k.val ∧
    (tail s).getReg .x13=word (treeId p k) ∧ (tail s).getReg .x14=word (leafId p k) := by
  refine ⟨rfl,rfl,?_,?_,?_,real_tree s p k h,real_leaf s p k h⟩
  · change s.getReg .x2+136#64=_;rw [h.stack];rfl
  · change s.getMem (s.getReg .x2+80#64)=_;rw [h.stack];exact h.routeAt
  · change (wordResult .add ((s.getReg .x20).truncate 32) 0#32).signExtend 64=_
    rw [h.layer];fin_cases k <;>rfl
#print axioms exit_regs
#print axioms saved
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem run : Run := by
  intro s sk p k h
  let u:=header s
  have ⟨initialSteps,pc,hh,ofs,ur⟩:=header_run h
  have eq (a : Word) (bare : a∉[slot 120,slot 128]) : u.getMem a=s.getMem a := prefix_frame h.stack a bare
  have arg : TailInput u p k := ⟨(ur _ (by decide)).trans h.stack,(ur _ (by decide)).trans h.layer,
     (ur _ (by decide)).trans h.coord,(ur _ (by decide)).trans h.bits,hh,(eq _ (by decide)).trans h.maskAt,(eq _ (by decide)).trans h.routeAt⟩
  let t:=tail u
  have C:=tail_run u pc arg.stack
  have ⟨tp,link,root,route,layer,tree,leaf⟩:=exit_regs u p k arg
  have ⟨heightAt,parentAt,remAt⟩:=saved u p k arg
  have R : RegsPreserved touched s t := fun j hj=>(tail_clean u j hj).trans (ur j (by cases j <;>first|decide|exact (hj (by decide)).elim))
  have F : frame s t := by
    intro a ha
    apply (tail_frame u arg.stack a ?_).trans (eq a ?_)
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at ha ⊢;tauto
  have raw : Frame s t := by
    intro a ha
    apply F
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro (rfl|rfl|rfl|rfl|rfl) <;>
      rw [sign_dataBase] at ha <;> rcases ha with l|m <;> first | exact (by decide : ¬_ < 80) l | exact (by decide : ¬0xf94980≤_) m
  have paramsAt : Stage.Input t sk p k :=
    ⟨tp,(R _ (by decide)).trans h.stack,root,route,layer,tree,leaf,(frame_sk s t raw).trans h.secret,frame_rodata s t h.rom raw⟩
  have ⟨v18,v15⟩:=prefix_save s h.stack
  exact ⟨t,initialSteps.trans C,⟨paramsAt,link,R,F,heightAt,parentAt,remAt,(tail_frame u arg.stack _ (by decide)).trans v18,
          (tail_frame u arg.stack _ (by decide)).trans v15,real_tree u p k arg,real_leaf u p k arg,
          (show t.getReg .x21=u.getReg .x21 from rfl).trans ofs⟩⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end
