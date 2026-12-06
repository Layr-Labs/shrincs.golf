import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev hiAnswer(s:MachineState):Word:=(s.getReg .x14 <<< 32)|||(s.getReg .x12 &&& s.getReg .x29)
abbrev x1w(s:MachineState):Word:=s.getReg .x10 >>> 32
abbrev arg1(s:MachineState):Word:=(s.getReg .x13 <<< 32)|||x1w s
abbrev q1w(s:MachineState):Word:=rv64_divu (arg1 s) (s.getReg .x11)
abbrev r1w(s:MachineState):Word:=BinOp.eval (.w .sub) (x1w s) (q1w s*s.getReg .x11)
abbrev arg0(s:MachineState):Word:=(r1w s <<< 32)|||(s.getReg .x10 &&& s.getReg .x29)
abbrev middleR(d x3 x2:Nat):=R d (R d 0 x3) x2
abbrev highQ(d x3 x2:Nat):=Q d 0 x3*B+Q d (R d 0 x3) x2
abbrev lastR(d x3 x2 x1:Nat):=R d (middleR d x3 x2) x1
structure Middle (t:MachineState)(d x3 x2 x1 x0:Nat):Prop where
  high : t.getReg .x14=W (highQ d x3 x2)
  q1 : t.getReg .x13=W (Q d (middleR d x3 x2) x1)
  arg : t.getReg .x12=W (lastR d x3 x2 x1*B+x0)

theorem limb_pair (h l:Nat)(hb:h<B)(lb:l<B):
  h*B+l<2^64 ∧ (h*B+l)/B=h ∧ (h*B+l)%B=l:=by
  constructor
  · change h<2^32 at hb;change l<2^32 at lb;change h*2^32+l<2^64;omega
  · rw [Nat.mul_comm h B,Nat.mul_add_div (by decide : B>0),Nat.div_eq_of_lt lb,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt lb];exact ⟨rfl,rfl⟩

theorem middle (s:MachineState)(pc:s.pc=0x1b44#64)(d x3 x2 x1 x0:Nat)(dp:0<d)(db:d<2^31)
    (b3:x3<B)(b2:x2<B)(b1:x1<B)(b0:x0<B)(post:Upper s d x3 x2)
    (low:s.getReg .x10=W (x1*B+x0))(den:s.getReg .x11=W d)(mask:s.getReg .x29=0xffffffff#64):
    Steps signImage s 12 18 (b1b44 s) ∧ (b1b44 s).pc=0x1b74#64 ∧ Middle (b1b44 s) d x3 x2 x1 x0:=by
  obtain ⟨u0,v0⟩:=quotient_pair d 0 x3 dp dp b3
  obtain ⟨u1,v1⟩:=quotient_pair d _ x2 dp v0 b2
  obtain ⟨u2,v2⟩:=quotient_pair d _ x1 dp v1 b1
  obtain ⟨size,top,bottomEq⟩:=limb_pair x1 x0 b1 b0
  have high:hiAnswer s=W (highQ d x3 x2):=by
    rw [hiAnswer,post.q3,post.q2,mask,bottom _ _ (by change _<2^64;change _<2^32 at u1;omega) (Nat.mod_eq_of_lt u1),pack _ _ u0 u1]
  have hi:x1w s=W x1:=by rw [x1w,low,down _ size,top]
  have par:arg1 s=W (middleR d x3 x2*B+x1):=by rw [arg1,post.r2,hi,pack _ _ (by change _<2^32;omega) b1]
  have val:q1w s=W (Q d (middleR d x3 x2) x1):=by rw [q1w,par,den,quotient _ _ _ dp db v1 b1]
  have rem:r1w s=W (lastR d x3 x2 x1):=by rw [r1w,hi,val,den];exact rest_low _ _ _ _ dp db v1 b1 rfl
  have tail:arg0 s=W (lastR d x3 x2 x1*B+x0):=by
    rw [arg0,low,rem,mask,bottom _ _ size bottomEq,pack _ _ (lt_trans (show lastR d x3 x2 x1<d from v2) (by change d<2^32;omega)) b0]
  exact ⟨b1b44_steps s pc (by trivial),rfl,high,val,tail⟩
#print axioms middle
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffe70#64
abbrev store(k:Fin 4):Word:=W (0x11ba0+16*k.val)
abbrev lowQ(d x3 x2 x1 x0:Nat):=Q d (middleR d x3 x2) x1*B+Q d (lastR d x3 x2 x1) x0
abbrev q0w(s:MachineState):Word:=rv64_divu (s.getReg .x12) (s.getReg .x11)
abbrev joined(s:MachineState):Word:=(s.getReg .x13 <<< 32)|||(q0w s &&& s.getReg .x29)
abbrev addr(s:MachineState):Word:=(s.getReg .x20 <<< 4)+s.getMem (s.getReg .x2+40#64)

structure Written (s t:MachineState)(d x3 x2 x1 x0:Nat)(k:Fin 4):Prop where
  q0:t.getReg .x12=W (Q d (lastR d x3 x2 x1) x0)
  low:t.getMem (store k)=W (lowQ d x3 x2 x1 x0)
  high:t.getMem (store k+8#64)=W (highQ d x3 x2)
  next:t.getReg .x13=s.getMem (sp+32#64)+s.getReg .x21
  frame(x:Word)(lo:x≠store k)(hi:x≠store k+8#64):t.getMem x=s.getMem x

theorem write (s:MachineState)(pc:s.pc=0x1b74#64)(d x3 x2 x1 x0:Nat)(dp:0<d)(db:d<2^31)
    (b3:x3<B)(b2:x2<B)(b1:x1<B)(b0:x0<B)(post:Middle s d x3 x2 x1 x0)
    (den:s.getReg .x11=W d)(mask:s.getReg .x29=0xffffffff#64)(k:Fin 4)(stk:s.getReg .x2=sp)
    (layer:s.getReg .x20=W k.val)(base:s.getMem (sp+40#64)=0x11ba0#64):
    Steps signImage s 11 14 (b1b74 s) ∧ (b1b74 s).pc=0x1ba0#64 ∧ Written s (b1b74 s) d x3 x2 x1 x0 k:=by
  obtain ⟨_,r3⟩:=quotient_pair d 0 x3 dp dp b3
  obtain ⟨_,r2⟩:=quotient_pair d _ x2 dp r3 b2
  obtain ⟨q1,r1⟩:=quotient_pair d _ x1 dp r2 b1
  obtain ⟨q0,_⟩:=quotient_pair d _ x0 dp r1 b0
  have v:q0w s=W (Q d (lastR d x3 x2 x1) x0):=by rw [q0w,post.arg,den,quotient _ _ _ dp db r1 b0]
  have low:joined s=W (lowQ d x3 x2 x1 x0):=by
    rw [joined,v,post.q1,mask,bottom _ _ (by apply lt_trans q0;decide) (Nat.mod_eq_of_lt q0),pack _ _ q1 q0]
  have location:addr s=store k:=by rw [addr,stk,layer,base];fin_cases k <;>rfl
  have machine:=b1b74_steps s pc (by
    simp only [Result.obligs,b1b74Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,stk,layer,base]
    fin_cases k <;>decide +kernel)
  have read(x:Word):(b1b74 s).getMem x=(if x=store k then joined s else if x=store k+8#64 then s.getReg .x14 else s.getMem x):=by
    simp only [b1b74,b1b74Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    rw [←location]
    rfl
  have apart:store k+8#64≠store k:=by fin_cases k <;>decide +kernel
  refine ⟨machine,rfl,v,?_,?_,?_,?_⟩
  · rw [read,if_pos rfl,low]
  · rw [read,if_neg apart,if_pos rfl,post.high]
  · change s.getMem (s.getReg .x2+32#64)+s.getReg .x21=_;rw [stk]
  · intro x l h;rw [read,if_neg l,if_neg h]
#print axioms write
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b103cWords : List (BitVec 32) := [0x14068a63#32]
theorem b103cAt : CodeAt signImage 0x103c#64 b103cWords :=
  Code.codeAt 15 b103cWords (by decide) (by decide +kernel)
shrincs_block b103cSym := symRun {noAlias:=true} b103cWords 0x103c#64 2
abbrev b103c (s : MachineState) := b103cSym.res.toState s
theorem b103c_steps (s : MachineState) (p : s.pc=0x103c#64) (valid : b103cSym.res.obligs s) :
    Steps signImage s 1 1 (b103c s) :=
  symRun_sound b103cSym b103cAt s p valid

def b1040Words : List (BitVec 32) := [0xf4010113#32,0x0a113c23#32,0x0a813823#32,0x0a913423#32,0x0b213023#32,0x09313c23#32,0x09413823#32,0x09513423#32,0x09613023#32,0x07713c23#32,0x07813823#32,0x07913423#32]
theorem b1040At : CodeAt signImage 0x1040#64 b1040Words :=
  Code.codeAt 16 b1040Words (by decide) (by decide +kernel)
shrincs_block b1040Sym := symRun {noAlias:=true} b1040Words 0x1040#64 13
abbrev b1040 (s : MachineState) := b1040Sym.res.toState s
theorem b1040_steps (s : MachineState) (p : s.pc=0x1040#64) (valid : b1040Sym.res.obligs s) :
    Steps signImage s 12 12 (b1040 s) :=
  symRun_sound b1040Sym b1040At s p valid

def b1070Words : List (BitVec 32) := [0x00070413#32,0x00060493#32,0x00000913#32,0x02051513#32,0x02055513#32,0x02059593#32,0x0185d593#32,0x00a589b3#32,0x02069693#32,0x0206da13#32,0x00102ab7#32,0x80000537#32]
theorem b1070At : CodeAt signImage 0x1070#64 b1070Words :=
  Code.codeAt 28 b1070Words (by decide) (by decide +kernel)
shrincs_block b1070Sym := symRun {noAlias:=true} b1070Words 0x1070#64 13
abbrev b1070 (s : MachineState) := b1070Sym.res.toState s
theorem b1070_steps (s : MachineState) (p : s.pc=0x1070#64) (valid : b1070Sym.res.obligs s) :
    Steps signImage s 12 12 (b1070 s) :=
  symRun_sound b1070Sym b1070At s p valid

def b10a0Words : List (BitVec 32) := [0xfff5051b#32,0x00d51b13#32,0x00001bb7#32,0x00162537#32,0x04050c1b#32,0x01800c93#32]
theorem b10a0At : CodeAt signImage 0x10a0#64 b10a0Words :=
  Code.codeAt 40 b10a0Words (by decide) (by decide +kernel)
shrincs_block b10a0Sym := symRun {noAlias:=true} b10a0Words 0x10a0#64 7
abbrev b10a0 (s : MachineState) := b10a0Sym.res.toState s
theorem b10a0_steps (s : MachineState) (p : s.pc=0x10a0#64) (valid : b10a0Sym.res.obligs s) :
    Steps signImage s 6 6 (b10a0 s) :=
  symRun_sound b10a0Sym b10a0At s p valid

def b10b8Words : List (BitVec 32) := [0x03590533#32,0x01657533#32,0x00a98533#32,0x02a13423#32,0x02913823#32,0x00003503#32,0x02a13c23#32,0x00803503#32,0x02991693#32,0x0206d693#32,0x04a13023#32,0x04013423#32]
theorem b10b8At : CodeAt signImage 0x10b8#64 b10b8Words :=
  Code.codeAt 46 b10b8Words (by decide) (by decide +kernel)
shrincs_block b10b8Sym := symRun {noAlias:=true} b10b8Words 0x10b8#64 13
abbrev b10b8 (s : MachineState) := b10b8Sym.res.toState s
theorem b10b8_steps (s : MachineState) (p : s.pc=0x10b8#64) (valid : b10b8Sym.res.obligs s) :
    Steps signImage s 12 15 (b10b8 s) :=
  symRun_sound b10b8Sym b10b8At s p valid

def b10e8Words : List (BitVec 32) := [0x04013823#32,0x04013c23#32,0x06013023#32,0x00160737#32]
theorem b10e8At : CodeAt signImage 0x10e8#64 b10e8Words :=
  Code.codeAt 58 b10e8Words (by decide) (by decide +kernel)
shrincs_block b10e8Sym := symRun {noAlias:=true} b10e8Words 0x10e8#64 5
abbrev b10e8 (s : MachineState) := b10e8Sym.res.toState s
theorem b10e8_steps (s : MachineState) (p : s.pc=0x10e8#64) (valid : b10e8Sym.res.obligs s) :
    Steps signImage s 4 4 (b10e8 s) :=
  symRun_sound b10e8Sym b10e8At s p valid

def b10f8Words : List (BitVec 32) := [0x02810513#32,0x04000593#32,0x00810613#32,0x00000293#32]
theorem b10f8At : CodeAt signImage 0x10f8#64 b10f8Words :=
  Code.codeAt 62 b10f8Words (by decide) (by decide +kernel)
shrincs_block b10f8Sym := symRun {noAlias:=true} b10f8Words 0x10f8#64 5
abbrev b10f8 (s : MachineState) := b10f8Sym.res.toState s
theorem b10f8_steps (s : MachineState) (p : s.pc=0x10f8#64) (valid : b10f8Sym.res.obligs s) :
    Steps signImage s 4 4 (b10f8 s) :=
  symRun_sound b10f8Sym b10f8At s p valid

def b1108Words : List (BitVec 32) := [0x00000073#32]
theorem b1108At : CodeAt signImage 0x1108#64 b1108Words :=
  Code.codeAt 66 b1108Words (by decide) (by decide +kernel)
theorem b1108_fetch (s : MachineState) (p : s.pc=0x1108#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b1108At s p).trans rfl

def b110cWords : List (BitVec 32) := [0x02013503#32,0x00a73c23#32,0x01813503#32,0x00a73823#32,0x01013503#32,0x00a73423#32,0x00813503#32,0x00a73023#32,0x02813503#32,0x01750533#32,0x02070713#32,0x02a13423#32]
theorem b110cAt : CodeAt signImage 0x110c#64 b110cWords :=
  Code.codeAt 67 b110cWords (by decide) (by decide +kernel)
shrincs_block b110cSym := symRun {noAlias:=true} b110cWords 0x110c#64 13
abbrev b110c (s : MachineState) := b110cSym.res.toState s
theorem b110c_steps (s : MachineState) (p : s.pc=0x110c#64) (valid : b110cSym.res.obligs s) :
    Steps signImage s 12 12 (b110c s) :=
  symRun_sound b110cSym b110cAt s p valid

def b113cWords : List (BitVec 32) := [0xfb871ee3#32]
theorem b113cAt : CodeAt signImage 0x113c#64 b113cWords :=
  Code.codeAt 79 b113cWords (by decide) (by decide +kernel)
shrincs_block b113cSym := symRun {noAlias:=true} b113cWords 0x113c#64 2
abbrev b113c (s : MachineState) := b113cSym.res.toState s
theorem b113c_steps (s : MachineState) (p : s.pc=0x113c#64) (valid : b113cSym.res.obligs s) :
    Steps signImage s 1 1 (b113c s) :=
  symRun_sound b113cSym b113cAt s p valid
#print axioms b103c_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1140Words : List (BitVec 32) := [0x03968633#32,0x00c40633#32,0x00160537#32,0x20000593#32,0x00003097#32,0xc00080e7#32]
theorem b1140At : CodeAt signImage 0x1140#64 b1140Words :=
  Code.codeAt 80 b1140Words (by decide) (by decide +kernel)
shrincs_block b1140Sym := symRun {noAlias:=true} b1140Words 0x1140#64 7
abbrev b1140 (s : MachineState) := b1140Sym.res.toState s
theorem b1140_steps (s : MachineState) (p : s.pc=0x1140#64) (valid : b1140Sym.res.obligs s) :
    Steps signImage s 6 9 (b1140 s) :=
  symRun_sound b1140Sym b1140At s p valid

def b1158Words : List (BitVec 32) := [0x00190913#32,0xf5491ee3#32]
theorem b1158At : CodeAt signImage 0x1158#64 b1158Words :=
  Code.codeAt 86 b1158Words (by decide) (by decide +kernel)
shrincs_block b1158Sym := symRun {noAlias:=true} b1158Words 0x1158#64 3
abbrev b1158 (s : MachineState) := b1158Sym.res.toState s
theorem b1158_steps (s : MachineState) (p : s.pc=0x1158#64) (valid : b1158Sym.res.obligs s) :
    Steps signImage s 2 2 (b1158 s) :=
  symRun_sound b1158Sym b1158At s p valid

def b1160Words : List (BitVec 32) := [0x0b813083#32,0x0b013403#32,0x0a813483#32,0x0a013903#32,0x09813983#32,0x09013a03#32,0x08813a83#32,0x08013b03#32,0x07813b83#32,0x07013c03#32,0x06813c83#32,0x0c010113#32]
theorem b1160At : CodeAt signImage 0x1160#64 b1160Words :=
  Code.codeAt 88 b1160Words (by decide) (by decide +kernel)
shrincs_block b1160Sym := symRun {noAlias:=true} b1160Words 0x1160#64 13
abbrev b1160 (s : MachineState) := b1160Sym.res.toState s
theorem b1160_steps (s : MachineState) (p : s.pc=0x1160#64) (valid : b1160Sym.res.obligs s) :
    Steps signImage s 12 12 (b1160 s) :=
  symRun_sound b1160Sym b1160At s p valid

def b1190Words : List (BitVec 32) := [0x00008067#32]
theorem b1190At : CodeAt signImage 0x1190#64 b1190Words :=
  Code.codeAt 100 b1190Words (by decide) (by decide +kernel)
shrincs_block b1190Sym := symRun {noAlias:=true} b1190Words 0x1190#64 2
abbrev b1190 (s : MachineState) := b1190Sym.res.toState s
theorem b1190_steps (s : MachineState) (p : s.pc=0x1190#64) (valid : b1190Sym.res.obligs s) :
    Steps signImage s 1 1 (b1190 s) :=
  symRun_sound b1190Sym b1190At s p valid
#print axioms b1140_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b23c0Words : List (BitVec 32) := [0x001f1293#32,0x00128c13#32,0x020c1c13#32,0x01dc5c13#32,0x018b8c33#32,0x00ac3023#32,0x03159513#32,0x00a66533#32,0x00228293#32,0x02029293#32,0x01d2d613#32,0x00cb8633#32]
theorem b23c0At : CodeAt signImage 0x23c0#64 b23c0Words :=
  Code.codeAt 1264 b23c0Words (by decide) (by decide +kernel)
shrincs_block b23c0Sym := symRun {noAlias:=true} b23c0Words 0x23c0#64 13
abbrev b23c0 (s : MachineState) := b23c0Sym.res.toState s
theorem b23c0_steps (s : MachineState) (p : s.pc=0x23c0#64) (valid : b23c0Sym.res.obligs s) :
    Steps signImage s 12 12 (b23c0 s) :=
  symRun_sound b23c0Sym b23c0At s p valid

def b23f0Words : List (BitVec 32) := [0x00a63023#32,0x19813503#32,0x00f5d593#32,0x01e595b3#32,0x00b56533#32,0x001f0f13#32,0x18a13c23#32,0x13cf0063#32]
theorem b23f0At : CodeAt signImage 0x23f0#64 b23f0Words :=
  Code.codeAt 1276 b23f0Words (by decide) (by decide +kernel)
shrincs_block b23f0Sym := symRun {noAlias:=true} b23f0Words 0x23f0#64 9
abbrev b23f0 (s : MachineState) := b23f0Sym.res.toState s
theorem b23f0_steps (s : MachineState) (p : s.pc=0x23f0#64) (valid : b23f0Sym.res.obligs s) :
    Steps signImage s 8 8 (b23f0 s) :=
  symRun_sound b23f0Sym b23f0At s p valid

def b2410Words : List (BitVec 32) := [0x00088c63#32]
theorem b2410At : CodeAt signImage 0x2410#64 b2410Words :=
  Code.codeAt 1284 b2410Words (by decide) (by decide +kernel)
shrincs_block b2410Sym := symRun {noAlias:=true} b2410Words 0x2410#64 2
abbrev b2410 (s : MachineState) := b2410Sym.res.toState s
theorem b2410_steps (s : MachineState) (p : s.pc=0x2410#64) (valid : b2410Sym.res.obligs s) :
    Steps signImage s 1 1 (b2410 s) :=
  symRun_sound b2410Sym b2410At s p valid

def b2414Words : List (BitVec 32) := [0x01e80533#32]
theorem b2414At : CodeAt signImage 0x2414#64 b2414Words :=
  Code.codeAt 1285 b2414Words (by decide) (by decide +kernel)
shrincs_block b2414Sym := symRun {noAlias:=true} b2414Words 0x2414#64 2
abbrev b2414 (s : MachineState) := b2414Sym.res.toState s
theorem b2414_steps (s : MachineState) (p : s.pc=0x2414#64) (valid : b2414Sym.res.obligs s) :
    Steps signImage s 1 1 (b2414 s) :=
  symRun_sound b2414Sym b2414At s p valid

def b2418Words : List (BitVec 32) := [0x00054283#32]
theorem b2418At : CodeAt signImage 0x2418#64 b2418Words :=
  Code.codeAt 1286 b2418Words (by decide) (by decide +kernel)
def b2418 (s : MachineState) := (s.setReg .x5 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2418_steps (s : MachineState) (p : s.pc=0x2418#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b2418 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x5 .x10 0#12)) := (CodeAt.fetch b2418At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x5 .x10 0#12))=some (.load .bu .x5 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b241cWords : List (BitVec 32) := [0x034f05b3#32,0x00b885b3#32,0x0180006f#32]
theorem b241cAt : CodeAt signImage 0x241c#64 b241cWords :=
  Code.codeAt 1287 b241cWords (by decide) (by decide +kernel)
shrincs_block b241cSym := symRun {noAlias:=true} b241cWords 0x241c#64 4
abbrev b241c (s : MachineState) := b241cSym.res.toState s
theorem b241c_steps (s : MachineState) (p : s.pc=0x241c#64) (valid : b241cSym.res.obligs s) :
    Steps signImage s 3 6 (b241c s) :=
  symRun_sound b241cSym b241cAt s p valid

def b2428Words : List (BitVec 32) := [0x00000293#32,0x01ee8533#32,0x02051513#32,0x029535b3#32,0x012585b3#32]
theorem b2428At : CodeAt signImage 0x2428#64 b2428Words :=
  Code.codeAt 1290 b2428Words (by decide) (by decide +kernel)
shrincs_block b2428Sym := symRun {noAlias:=true} b2428Words 0x2428#64 6
abbrev b2428 (s : MachineState) := b2428Sym.res.toState s
theorem b2428_steps (s : MachineState) (p : s.pc=0x2428#64) (valid : b2428Sym.res.obligs s) :
    Steps signImage s 5 8 (b2428 s) :=
  symRun_sound b2428Sym b2428At s p valid

def b243cWords : List (BitVec 32) := [0x0005b503#32,0x0085b603#32,0x0105b583#32,0x002f1c13#32,0x01868c33#32]
theorem b243cAt : CodeAt signImage 0x243c#64 b243cWords :=
  Code.codeAt 1295 b243cWords (by decide) (by decide +kernel)
shrincs_block b243cSym := symRun {noAlias:=true} b243cWords 0x243c#64 6
abbrev b243c (s : MachineState) := b243cSym.res.toState s
theorem b243c_steps (s : MachineState) (p : s.pc=0x243c#64) (valid : b243cSym.res.obligs s) :
    Steps signImage s 5 5 (b243c s) :=
  symRun_sound b243cSym b243cAt s p valid

def b2450Words : List (BitVec 32) := [0x000c6c83#32]
theorem b2450At : CodeAt signImage 0x2450#64 b2450Words :=
  Code.codeAt 1300 b2450Words (by decide) (by decide +kernel)
def b2450 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x24+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2450_steps (s : MachineState) (p : s.pc=0x2450#64) (valid : accessValid (s.getReg .x24+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2450 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x25 .x24 0#12)) := (CodeAt.fetch b2450At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x25 .x24 0#12))=some (.load .wu .x25 .x24 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2454Words : List (BitVec 32) := [0x075f0c13#32,0x02fc0c33#32,0x030c0c13#32,0x0189fc33#32]
theorem b2454At : CodeAt signImage 0x2454#64 b2454Words :=
  Code.codeAt 1301 b2454Words (by decide) (by decide +kernel)
shrincs_block b2454Sym := symRun {noAlias:=true} b2454Words 0x2454#64 5
abbrev b2454 (s : MachineState) := b2454Sym.res.toState s
theorem b2454_steps (s : MachineState) (p : s.pc=0x2454#64) (valid : b2454Sym.res.obligs s) :
    Steps signImage s 4 7 (b2454 s) :=
  symRun_sound b2454Sym b2454At s p valid

def b2464Words : List (BitVec 32) := [0x000fbc23#32,0x000fb823#32,0x000fb423#32,0x000fb023#32,0x018f1d13#32,0x01a40d33#32,0x02029d93#32,0x01bd0d33#32,0x1da13023#32,0x1ce13423#32]
theorem b2464At : CodeAt signImage 0x2464#64 b2464Words :=
  Code.codeAt 1305 b2464Words (by decide) (by decide +kernel)
shrincs_block b2464Sym := symRun {noAlias:=true} b2464Words 0x2464#64 11
abbrev b2464 (s : MachineState) := b2464Sym.res.toState s
theorem b2464_steps (s : MachineState) (p : s.pc=0x2464#64) (valid : b2464Sym.res.obligs s) :
    Steps signImage s 10 10 (b2464 s) :=
  symRun_sound b2464Sym b2464At s p valid

def b248cWords : List (BitVec 32) := [0x000c0863#32]
theorem b248cAt : CodeAt signImage 0x248c#64 b248cWords :=
  Code.codeAt 1315 b248cWords (by decide) (by decide +kernel)
shrincs_block b248cSym := symRun {noAlias:=true} b248cWords 0x248c#64 2
abbrev b248c (s : MachineState) := b248cSym.res.toState s
theorem b248c_steps (s : MachineState) (p : s.pc=0x248c#64) (valid : b248cSym.res.obligs s) :
    Steps signImage s 1 1 (b248c s) :=
  symRun_sound b248cSym b248cAt s p valid

def b2490Words : List (BitVec 32) := [0x00ac3023#32,0x00cc3423#32,0x00bc3823#32]
theorem b2490At : CodeAt signImage 0x2490#64 b2490Words :=
  Code.codeAt 1316 b2490Words (by decide) (by decide +kernel)
shrincs_block b2490Sym := symRun {noAlias:=true} b2490Words 0x2490#64 4
abbrev b2490 (s : MachineState) := b2490Sym.res.toState s
theorem b2490_steps (s : MachineState) (p : s.pc=0x2490#64) (valid : b2490Sym.res.obligs s) :
    Steps signImage s 3 3 (b2490 s) :=
  symRun_sound b2490Sym b2490At s p valid

def b249cWords : List (BitVec 32) := [0xf392f2e3#32]
theorem b249cAt : CodeAt signImage 0x249c#64 b249cWords :=
  Code.codeAt 1319 b249cWords (by decide) (by decide +kernel)
shrincs_block b249cSym := symRun {noAlias:=true} b249cWords 0x249c#64 2
abbrev b249c (s : MachineState) := b249cSym.res.toState s
theorem b249c_steps (s : MachineState) (p : s.pc=0x249c#64) (valid : b249cSym.res.obligs s) :
    Steps signImage s 1 1 (b249c s) :=
  symRun_sound b249cSym b249cAt s p valid
#print axioms b23c0_steps
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b24a0Words : List (BitVec 32) := [0x405c8cb3#32,0x034282b3#32,0x005c02b3#32,0x02828d13#32,0x0100006f#32]
theorem b24a0At : CodeAt signImage 0x24a0#64 b24a0Words :=
  Code.codeAt 1320 b24a0Words (by decide) (by decide +kernel)
shrincs_block b24a0Sym := symRun {noAlias:=true} b24a0Words 0x24a0#64 6
abbrev b24a0 (s : MachineState) := b24a0Sym.res.toState s
theorem b24a0_steps (s : MachineState) (p : s.pc=0x24a0#64) (valid : b24a0Sym.res.obligs s) :
    Steps signImage s 5 8 (b24a0 s) :=
  symRun_sound b24a0Sym b24a0At s p valid

def b24b4Words : List (BitVec 32) := [0xfffc8c93#32,0x018d0d13#32,0xf00c82e3#32]
theorem b24b4At : CodeAt signImage 0x24b4#64 b24b4Words :=
  Code.codeAt 1325 b24b4Words (by decide) (by decide +kernel)
shrincs_block b24b4Sym := symRun {noAlias:=true} b24b4Words 0x24b4#64 4
abbrev b24b4 (s : MachineState) := b24b4Sym.res.toState s
theorem b24b4_steps (s : MachineState) (p : s.pc=0x24b4#64) (valid : b24b4Sym.res.obligs s) :
    Steps signImage s 3 3 (b24b4 s) :=
  symRun_sound b24b4Sym b24b4At s p valid

def b24c0Words : List (BitVec 32) := [0x1ca13823#32,0x1cc13c23#32,0x1eb13823#32,0x1c010513#32,0x04000593#32,0x1a010613#32,0x00000293#32]
theorem b24c0At : CodeAt signImage 0x24c0#64 b24c0Words :=
  Code.codeAt 1328 b24c0Words (by decide) (by decide +kernel)
shrincs_block b24c0Sym := symRun {noAlias:=true} b24c0Words 0x24c0#64 8
abbrev b24c0 (s : MachineState) := b24c0Sym.res.toState s
theorem b24c0_steps (s : MachineState) (p : s.pc=0x24c0#64) (valid : b24c0Sym.res.obligs s) :
    Steps signImage s 7 7 (b24c0 s) :=
  symRun_sound b24c0Sym b24c0At s p valid

def b24dcWords : List (BitVec 32) := [0x00000073#32]
theorem b24dcAt : CodeAt signImage 0x24dc#64 b24dcWords :=
  Code.codeAt 1335 b24dcWords (by decide) (by decide +kernel)
theorem b24dc_fetch (s : MachineState) (p : s.pc=0x24dc#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b24dcAt s p).trans rfl

def b24e0Words : List (BitVec 32) := [0x1b013583#32,0x1b813603#32,0x1a013503#32,0x1a813283#32,0x0355f5b3#32,0x03567633#32,0x02760633#32,0x00b605b3#32]
theorem b24e0At : CodeAt signImage 0x24e0#64 b24e0Words :=
  Code.codeAt 1336 b24e0Words (by decide) (by decide +kernel)
shrincs_block b24e0Sym := symRun {noAlias:=true} b24e0Words 0x24e0#64 9
abbrev b24e0 (s : MachineState) := b24e0Sym.res.toState s
theorem b24e0_steps (s : MachineState) (p : s.pc=0x24e0#64) (valid : b24e0Sym.res.obligs s) :
    Steps signImage s 8 17 (b24e0 s) :=
  symRun_sound b24e0Sym b24e0At s p valid

def b2500Words : List (BitVec 32) := [0x1c013d83#32,0x00f29613#32,0x00f65613#32,0x0355f5b3#32,0x016d8db3#32,0x1db13023#32,0xf80c0ee3#32]
theorem b2500At : CodeAt signImage 0x2500#64 b2500Words :=
  Code.codeAt 1344 b2500Words (by decide) (by decide +kernel)
shrincs_block b2500Sym := symRun {noAlias:=true} b2500Words 0x2500#64 8
abbrev b2500 (s : MachineState) := b2500Sym.res.toState s
theorem b2500_steps (s : MachineState) (p : s.pc=0x2500#64) (valid : b2500Sym.res.obligs s) :
    Steps signImage s 7 10 (b2500 s) :=
  symRun_sound b2500Sym b2500At s p valid

def b251cWords : List (BitVec 32) := [0xfead3823#32,0xfecd3c23#32,0x00bd3023#32,0xf8dff06f#32]
theorem b251cAt : CodeAt signImage 0x251c#64 b251cWords :=
  Code.codeAt 1351 b251cWords (by decide) (by decide +kernel)
shrincs_block b251cSym := symRun {noAlias:=true} b251cWords 0x251c#64 5
abbrev b251c (s : MachineState) := b251cSym.res.toState s
theorem b251c_steps (s : MachineState) (p : s.pc=0x251c#64) (valid : b251cSym.res.obligs s) :
    Steps signImage s 4 4 (b251c s) :=
  symRun_sound b251cSym b251cAt s p valid
#print axioms b24a0_steps
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2298Words : List (BitVec 32) := [0xda010113#32,0x24813c23#32,0x24913823#32,0x25213423#32,0x25313023#32,0x23413c23#32,0x23513823#32,0x23613423#32,0x23713023#32,0x21813c23#32,0x21913823#32,0x21a13423#32]
theorem b2298At : CodeAt signImage 0x2298#64 b2298Words :=
  Code.codeAt 1190 b2298Words (by decide) (by decide +kernel)
shrincs_block b2298Sym := symRun {noAlias:=true} b2298Words 0x2298#64 13
abbrev b2298 (s : MachineState) := b2298Sym.res.toState s
theorem b2298_steps (s : MachineState) (p : s.pc=0x2298#64) (valid : b2298Sym.res.obligs s) :
    Steps signImage s 12 12 (b2298 s) :=
  symRun_sound b2298Sym b2298At s p valid

def b22c8Words : List (BitVec 32) := [0x21b13023#32,0x00050313#32,0x00005537#32,0x6b15039b#32,0x16013423#32,0x16013823#32,0x16013c23#32,0x18013023#32,0x18013423#32,0x18013823#32,0x18013c23#32,0x00861413#32]
theorem b22c8At : CodeAt signImage 0x22c8#64 b22c8Words :=
  Code.codeAt 1202 b22c8Words (by decide) (by decide +kernel)
shrincs_block b22c8Sym := symRun {noAlias:=true} b22c8Words 0x22c8#64 13
abbrev b22c8 (s : MachineState) := b22c8Sym.res.toState s
theorem b22c8_steps (s : MachineState) (p : s.pc=0x22c8#64) (valid : b22c8Sym.res.obligs s) :
    Steps signImage s 12 12 (b22c8 s) :=
  symRun_sound b22c8Sym b22c8At s p valid

def b22f8Words : List (BitVec 32) := [0x02069513#32,0x01455513#32,0x00850433#32,0x00459513#32,0x00ffa297#32,0x22c28293#32,0x00a28533#32,0x00261293#32,0x00550533#32]
theorem b22f8At : CodeAt signImage 0x22f8#64 b22f8Words :=
  Code.codeAt 1214 b22f8Words (by decide) (by decide +kernel)
shrincs_block b22f8Sym := symRun {noAlias:=true} b22f8Words 0x22f8#64 10
abbrev b22f8 (s : MachineState) := b22f8Sym.res.toState s
theorem b22f8_steps (s : MachineState) (p : s.pc=0x22f8#64) (valid : b22f8Sym.res.obligs s) :
    Steps signImage s 9 9 (b22f8 s) :=
  symRun_sound b22f8Sym b22f8At s p valid

def b231cWords : List (BitVec 32) := [0x00056e03#32]
theorem b231cAt : CodeAt signImage 0x231c#64 b231cWords :=
  Code.codeAt 1223 b231cWords (by decide) (by decide +kernel)
def b231c (s : MachineState) := (s.setReg .x28 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b231c_steps (s : MachineState) (p : s.pc=0x231c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b231c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x28 .x10 0#12)) := (CodeAt.fetch b231cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x28 .x10 0#12))=some (.load .wu .x28 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2320Words : List (BitVec 32) := [0x01871513#32,0x00850533#32,0x01c50513#32,0x02a13023#32,0x1e0e0e63#32]
theorem b2320At : CodeAt signImage 0x2320#64 b2320Words :=
  Code.codeAt 1224 b2320Words (by decide) (by decide +kernel)
shrincs_block b2320Sym := symRun {noAlias:=true} b2320Words 0x2320#64 6
abbrev b2320 (s : MachineState) := b2320Sym.res.toState s
theorem b2320_steps (s : MachineState) (p : s.pc=0x2320#64) (valid : b2320Sym.res.obligs s) :
    Steps signImage s 5 5 (b2320 s) :=
  symRun_sound b2320Sym b2320At s p valid

def b2334Words : List (BitVec 32) := [0xffd60513#32,0x00153513#32,0x00b032b3#32,0x00a2f533#32,0x00051663#32]
theorem b2334At : CodeAt signImage 0x2334#64 b2334Words :=
  Code.codeAt 1229 b2334Words (by decide) (by decide +kernel)
shrincs_block b2334Sym := symRun {noAlias:=true} b2334Words 0x2334#64 6
abbrev b2334 (s : MachineState) := b2334Sym.res.toState s
theorem b2334_steps (s : MachineState) (p : s.pc=0x2334#64) (valid : b2334Sym.res.obligs s) :
    Steps signImage s 5 5 (b2334 s) :=
  symRun_sound b2334Sym b2334At s p valid

def b2348Words : List (BitVec 32) := [0x02de0eb3#32,0x0100006f#32]
theorem b2348At : CodeAt signImage 0x2348#64 b2348Words :=
  Code.codeAt 1234 b2348Words (by decide) (by decide +kernel)
shrincs_block b2348Sym := symRun {noAlias:=true} b2348Words 0x2348#64 3
abbrev b2348 (s : MachineState) := b2348Sym.res.toState s
theorem b2348_steps (s : MachineState) (p : s.pc=0x2348#64) (valid : b2348Sym.res.obligs s) :
    Steps signImage s 2 5 (b2348 s) :=
  symRun_sound b2348Sym b2348At s p valid

def b2350Words : List (BitVec 32) := [0x01400513#32,0x02a68533#32,0x07c50e93#32]
theorem b2350At : CodeAt signImage 0x2350#64 b2350Words :=
  Code.codeAt 1236 b2350Words (by decide) (by decide +kernel)
shrincs_block b2350Sym := symRun {noAlias:=true} b2350Words 0x2350#64 4
abbrev b2350 (s : MachineState) := b2350Sym.res.toState s
theorem b2350_steps (s : MachineState) (p : s.pc=0x2350#64) (valid : b2350Sym.res.obligs s) :
    Steps signImage s 3 6 (b2350 s) :=
  symRun_sound b2350Sym b2350At s p valid

def b235cWords : List (BitVec 32) := [0x00000f13#32,0x1e010f93#32,0x01840413#32,0x00300493#32,0x02349493#32,0x00220937#32,0x00d7c6b3#32,0x00d039b3#32,0x05c00513#32,0x02a606b3#32,0x17000513#32,0x02a58533#32]
theorem b235cAt : CodeAt signImage 0x235c#64 b235cWords :=
  Code.codeAt 1239 b235cWords (by decide) (by decide +kernel)
shrincs_block b235cSym := symRun {noAlias:=true} b235cWords 0x235c#64 13
abbrev b235c (s : MachineState) := b235cSym.res.toState s
theorem b235c_steps (s : MachineState) (p : s.pc=0x235c#64) (valid : b235cSym.res.obligs s) :
    Steps signImage s 12 18 (b235c s) :=
  symRun_sound b235cSym b235cAt s p valid

def b238cWords : List (BitVec 32) := [0x00ffb597#32,0xffc58593#32,0x00a58533#32,0x00d506b3#32,0x69000793#32,0xfff98993#32,0x01800a13#32,0x00009537#32,0xcef50a9b#32,0x00100b13#32,0x020b1b13#32,0x02010b93#32,0x0540006f#32]
theorem b238cAt : CodeAt signImage 0x238c#64 b238cWords :=
  Code.codeAt 1251 b238cWords (by decide) (by decide +kernel)
shrincs_block b238cSym := symRun {noAlias:=true} b238cWords 0x238c#64 14
abbrev b238c (s : MachineState) := b238cSym.res.toState s
theorem b238c_steps (s : MachineState) (p : s.pc=0x238c#64) (valid : b238cSym.res.obligs s) :
    Steps signImage s 13 13 (b238c s) :=
  symRun_sound b238cSym b238cAt s p valid
#print axioms b2298_steps
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b252cWords : List (BitVec 32) := [0x02010513#32,0x18000593#32,0x00010613#32,0x00000293#32]
theorem b252cAt : CodeAt signImage 0x252c#64 b252cWords :=
  Code.codeAt 1355 b252cWords (by decide) (by decide +kernel)
shrincs_block b252cSym := symRun {noAlias:=true} b252cWords 0x252c#64 5
abbrev b252c (s : MachineState) := b252cSym.res.toState s
theorem b252c_steps (s : MachineState) (p : s.pc=0x252c#64) (valid : b252cSym.res.obligs s) :
    Steps signImage s 4 4 (b252c s) :=
  symRun_sound b252cSym b252cAt s p valid

def b253cWords : List (BitVec 32) := [0x00000073#32]
theorem b253cAt : CodeAt signImage 0x253c#64 b253cWords :=
  Code.codeAt 1359 b253cWords (by decide) (by decide +kernel)
theorem b253c_fetch (s : MachineState) (p : s.pc=0x253c#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b253cAt s p).trans rfl

def b2540Words : List (BitVec 32) := [0x00013503#32,0x00813583#32,0x00a33023#32,0x01059593#32,0x0105d593#32,0x00b33423#32,0x01013503#32,0x01813583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32]
theorem b2540At : CodeAt signImage 0x2540#64 b2540Words :=
  Code.codeAt 1360 b2540Words (by decide) (by decide +kernel)
shrincs_block b2540Sym := symRun {noAlias:=true} b2540Words 0x2540#64 13
abbrev b2540 (s : MachineState) := b2540Sym.res.toState s
theorem b2540_steps (s : MachineState) (p : s.pc=0x2540#64) (valid : b2540Sym.res.obligs s) :
    Steps signImage s 12 18 (b2540 s) :=
  symRun_sound b2540Sym b2540At s p valid

def b2570Words : List (BitVec 32) := [0x027585b3#32,0x00a58533#32,0x02c57533#32,0x00a33823#32]
theorem b2570At : CodeAt signImage 0x2570#64 b2570Words :=
  Code.codeAt 1372 b2570Words (by decide) (by decide +kernel)
shrincs_block b2570Sym := symRun {noAlias:=true} b2570Words 0x2570#64 5
abbrev b2570 (s : MachineState) := b2570Sym.res.toState s
theorem b2570_steps (s : MachineState) (p : s.pc=0x2570#64) (valid : b2570Sym.res.obligs s) :
    Steps signImage s 4 10 (b2570 s) :=
  symRun_sound b2570Sym b2570At s p valid

def b2580Words : List (BitVec 32) := [0x25813403#32,0x25013483#32,0x24813903#32,0x24013983#32,0x23813a03#32,0x23013a83#32,0x22813b03#32,0x22013b83#32,0x21813c03#32,0x21013c83#32,0x20813d03#32,0x20013d83#32]
theorem b2580At : CodeAt signImage 0x2580#64 b2580Words :=
  Code.codeAt 1376 b2580Words (by decide) (by decide +kernel)
shrincs_block b2580Sym := symRun {noAlias:=true} b2580Words 0x2580#64 13
abbrev b2580 (s : MachineState) := b2580Sym.res.toState s
theorem b2580_steps (s : MachineState) (p : s.pc=0x2580#64) (valid : b2580Sym.res.obligs s) :
    Steps signImage s 12 12 (b2580 s) :=
  symRun_sound b2580Sym b2580At s p valid

def b25b0Words : List (BitVec 32) := [0x26010113#32,0x00008067#32]
theorem b25b0At : CodeAt signImage 0x25b0#64 b25b0Words :=
  Code.codeAt 1388 b25b0Words (by decide) (by decide +kernel)
shrincs_block b25b0Sym := symRun {noAlias:=true} b25b0Words 0x25b0#64 3
abbrev b25b0 (s : MachineState) := b25b0Sym.res.toState s
theorem b25b0_steps (s : MachineState) (p : s.pc=0x25b0#64) (valid : b25b0Sym.res.obligs s) :
    Steps signImage s 2 2 (b25b0 s) :=
  symRun_sound b25b0Sym b25b0At s p valid
#print axioms b252c_steps
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1194Words : List (BitVec 32) := [0xf2010113#32,0x0c113c23#32,0x0c813823#32,0x0c913423#32,0x0d213023#32,0x0b313c23#32,0x0b413823#32,0x0b513423#32,0x0b613023#32,0x09713c23#32,0x09813823#32,0x09913423#32]
theorem b1194At : CodeAt signImage 0x1194#64 b1194Words :=
  Code.codeAt 101 b1194Words (by decide) (by decide +kernel)
shrincs_block b1194Sym := symRun {noAlias:=true} b1194Words 0x1194#64 13
abbrev b1194 (s : MachineState) := b1194Sym.res.toState s
theorem b1194_steps (s : MachineState) (p : s.pc=0x1194#64) (valid : b1194Sym.res.obligs s) :
    Steps signImage s 12 12 (b1194 s) :=
  symRun_sound b1194Sym b1194At s p valid

def b11c4Words : List (BitVec 32) := [0x09a13023#32,0x07b13c23#32,0x00300793#32,0x00068993#32,0x00060413#32,0x00050a13#32,0x00b13823#32,0x00070d13#32,0x2cf61e63#32]
theorem b11c4At : CodeAt signImage 0x11c4#64 b11c4Words :=
  Code.codeAt 113 b11c4Words (by decide) (by decide +kernel)
shrincs_block b11c4Sym := symRun {noAlias:=true} b11c4Words 0x11c4#64 10
abbrev b11c4 (s : MachineState) := b11c4Sym.res.toState s
theorem b11c4_steps (s : MachineState) (p : s.pc=0x11c4#64) (valid : b11c4Sym.res.obligs s) :
    Steps signImage s 9 9 (b11c4 s) :=
  symRun_sound b11c4Sym b11c4At s p valid

def b11e8Words : List (BitVec 32) := [0x00000a93#32,0x00102b37#32,0x00001bb7#32,0x00162537#32,0x04050c1b#32,0x01800c93#32,0x002204b7#32,0x00500913#32]
theorem b11e8At : CodeAt signImage 0x11e8#64 b11e8Words :=
  Code.codeAt 122 b11e8Words (by decide) (by decide +kernel)
shrincs_block b11e8Sym := symRun {noAlias:=true} b11e8Words 0x11e8#64 9
abbrev b11e8 (s : MachineState) := b11e8Sym.res.toState s
theorem b11e8_steps (s : MachineState) (p : s.pc=0x11e8#64) (valid : b11e8Sym.res.obligs s) :
    Steps signImage s 8 8 (b11e8 s) :=
  symRun_sound b11e8Sym b11e8At s p valid

def b1208Words : List (BitVec 32) := [0x036a8533#32,0x32d50513#32,0x02a13c23#32,0x05313023#32,0x00003503#32,0x04a13423#32,0x00803503#32,0x009a9693#32,0x04a13823#32,0x04013c23#32,0x06013023#32,0x06013423#32]
theorem b1208At : CodeAt signImage 0x1208#64 b1208Words :=
  Code.codeAt 130 b1208Words (by decide) (by decide +kernel)
shrincs_block b1208Sym := symRun {noAlias:=true} b1208Words 0x1208#64 13
abbrev b1208 (s : MachineState) := b1208Sym.res.toState s
theorem b1208_steps (s : MachineState) (p : s.pc=0x1208#64) (valid : b1208Sym.res.obligs s) :
    Steps signImage s 12 15 (b1208 s) :=
  symRun_sound b1208Sym b1208At s p valid

def b1238Words : List (BitVec 32) := [0x06013823#32,0x00160737#32]
theorem b1238At : CodeAt signImage 0x1238#64 b1238Words :=
  Code.codeAt 142 b1238Words (by decide) (by decide +kernel)
shrincs_block b1238Sym := symRun {noAlias:=true} b1238Words 0x1238#64 3
abbrev b1238 (s : MachineState) := b1238Sym.res.toState s
theorem b1238_steps (s : MachineState) (p : s.pc=0x1238#64) (valid : b1238Sym.res.obligs s) :
    Steps signImage s 2 2 (b1238 s) :=
  symRun_sound b1238Sym b1238At s p valid

def b1240Words : List (BitVec 32) := [0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b1240At : CodeAt signImage 0x1240#64 b1240Words :=
  Code.codeAt 144 b1240Words (by decide) (by decide +kernel)
shrincs_block b1240Sym := symRun {noAlias:=true} b1240Words 0x1240#64 5
abbrev b1240 (s : MachineState) := b1240Sym.res.toState s
theorem b1240_steps (s : MachineState) (p : s.pc=0x1240#64) (valid : b1240Sym.res.obligs s) :
    Steps signImage s 4 4 (b1240 s) :=
  symRun_sound b1240Sym b1240At s p valid

def b1250Words : List (BitVec 32) := [0x00000073#32]
theorem b1250At : CodeAt signImage 0x1250#64 b1250Words :=
  Code.codeAt 148 b1250Words (by decide) (by decide +kernel)
theorem b1250_fetch (s : MachineState) (p : s.pc=0x1250#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b1250At s p).trans rfl

def b1254Words : List (BitVec 32) := [0x03013503#32,0x00a73c23#32,0x02813503#32,0x00a73823#32,0x02013503#32,0x00a73423#32,0x01813503#32,0x00a73023#32,0x03813503#32,0x01750533#32,0x02070713#32,0x02a13c23#32]
theorem b1254At : CodeAt signImage 0x1254#64 b1254Words :=
  Code.codeAt 149 b1254Words (by decide) (by decide +kernel)
shrincs_block b1254Sym := symRun {noAlias:=true} b1254Words 0x1254#64 13
abbrev b1254 (s : MachineState) := b1254Sym.res.toState s
theorem b1254_steps (s : MachineState) (p : s.pc=0x1254#64) (valid : b1254Sym.res.obligs s) :
    Steps signImage s 12 12 (b1254 s) :=
  symRun_sound b1254Sym b1254At s p valid

def b1284Words : List (BitVec 32) := [0xfb871ee3#32]
theorem b1284At : CodeAt signImage 0x1284#64 b1284Words :=
  Code.codeAt 161 b1284Words (by decide) (by decide +kernel)
shrincs_block b1284Sym := symRun {noAlias:=true} b1284Words 0x1284#64 2
abbrev b1284 (s : MachineState) := b1284Sym.res.toState s
theorem b1284_steps (s : MachineState) (p : s.pc=0x1284#64) (valid : b1284Sym.res.obligs s) :
    Steps signImage s 1 1 (b1284 s) :=
  symRun_sound b1284Sym b1284At s p valid

def b1288Words : List (BitVec 32) := [0x03968633#32,0x00960633#32,0x00160537#32,0x20000593#32,0x00003097#32,0xab8080e7#32]
theorem b1288At : CodeAt signImage 0x1288#64 b1288Words :=
  Code.codeAt 162 b1288Words (by decide) (by decide +kernel)
shrincs_block b1288Sym := symRun {noAlias:=true} b1288Words 0x1288#64 7
abbrev b1288 (s : MachineState) := b1288Sym.res.toState s
theorem b1288_steps (s : MachineState) (p : s.pc=0x1288#64) (valid : b1288Sym.res.obligs s) :
    Steps signImage s 6 9 (b1288 s) :=
  symRun_sound b1288Sym b1288At s p valid
#print axioms b1194_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b12a0Words : List (BitVec 32) := [0x001a8a93#32,0xf72a92e3#32]
theorem b12a0At : CodeAt signImage 0x12a0#64 b12a0Words :=
  Code.codeAt 168 b12a0Words (by decide) (by decide +kernel)
shrincs_block b12a0Sym := symRun {noAlias:=true} b12a0Words 0x12a0#64 3
abbrev b12a0 (s : MachineState) := b12a0Sym.res.toState s
theorem b12a0_steps (s : MachineState) (p : s.pc=0x12a0#64) (valid : b12a0Sym.res.obligs s) :
    Steps signImage s 2 2 (b12a0 s) :=
  symRun_sound b12a0Sym b12a0At s p valid

def b12a8Words : List (BitVec 32) := [0x0050a537#32,0x32d5051b#32,0x02a13c23#32,0x05313023#32,0x00003503#32,0x04a13423#32,0x00803503#32,0x04a13823#32,0x04013c23#32,0x06013023#32,0x06013423#32,0x06013823#32]
theorem b12a8At : CodeAt signImage 0x12a8#64 b12a8Words :=
  Code.codeAt 170 b12a8Words (by decide) (by decide +kernel)
shrincs_block b12a8Sym := symRun {noAlias:=true} b12a8Words 0x12a8#64 13
abbrev b12a8 (s : MachineState) := b12a8Sym.res.toState s
theorem b12a8_steps (s : MachineState) (p : s.pc=0x12a8#64) (valid : b12a8Sym.res.obligs s) :
    Steps signImage s 12 12 (b12a8 s) :=
  symRun_sound b12a8Sym b12a8At s p valid

def b12d8Words : List (BitVec 32) := [0x001606b7#32,0x00001737#32,0x3006879b#32]
theorem b12d8At : CodeAt signImage 0x12d8#64 b12d8Words :=
  Code.codeAt 182 b12d8Words (by decide) (by decide +kernel)
shrincs_block b12d8Sym := symRun {noAlias:=true} b12d8Words 0x12d8#64 4
abbrev b12d8 (s : MachineState) := b12d8Sym.res.toState s
theorem b12d8_steps (s : MachineState) (p : s.pc=0x12d8#64) (valid : b12d8Sym.res.obligs s) :
    Steps signImage s 3 3 (b12d8 s) :=
  symRun_sound b12d8Sym b12d8At s p valid

def b12e4Words : List (BitVec 32) := [0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b12e4At : CodeAt signImage 0x12e4#64 b12e4Words :=
  Code.codeAt 185 b12e4Words (by decide) (by decide +kernel)
shrincs_block b12e4Sym := symRun {noAlias:=true} b12e4Words 0x12e4#64 5
abbrev b12e4 (s : MachineState) := b12e4Sym.res.toState s
theorem b12e4_steps (s : MachineState) (p : s.pc=0x12e4#64) (valid : b12e4Sym.res.obligs s) :
    Steps signImage s 4 4 (b12e4 s) :=
  symRun_sound b12e4Sym b12e4At s p valid

def b12f4Words : List (BitVec 32) := [0x00000073#32]
theorem b12f4At : CodeAt signImage 0x12f4#64 b12f4Words :=
  Code.codeAt 189 b12f4Words (by decide) (by decide +kernel)
theorem b12f4_fetch (s : MachineState) (p : s.pc=0x12f4#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b12f4At s p).trans rfl

def b12f8Words : List (BitVec 32) := [0x03013503#32,0x00a6bc23#32,0x02813503#32,0x00a6b823#32,0x02013503#32,0x00a6b423#32,0x01813503#32,0x00a6b023#32,0x03813503#32,0x00e50533#32,0x02068693#32,0x02a13c23#32]
theorem b12f8At : CodeAt signImage 0x12f8#64 b12f8Words :=
  Code.codeAt 190 b12f8Words (by decide) (by decide +kernel)
shrincs_block b12f8Sym := symRun {noAlias:=true} b12f8Words 0x12f8#64 13
abbrev b12f8 (s : MachineState) := b12f8Sym.res.toState s
theorem b12f8_steps (s : MachineState) (p : s.pc=0x12f8#64) (valid : b12f8Sym.res.obligs s) :
    Steps signImage s 12 12 (b12f8 s) :=
  symRun_sound b12f8Sym b12f8At s p valid

def b1328Words : List (BitVec 32) := [0xfaf69ee3#32]
theorem b1328At : CodeAt signImage 0x1328#64 b1328Words :=
  Code.codeAt 202 b1328Words (by decide) (by decide +kernel)
shrincs_block b1328Sym := symRun {noAlias:=true} b1328Words 0x1328#64 2
abbrev b1328 (s : MachineState) := b1328Sym.res.toState s
theorem b1328_steps (s : MachineState) (p : s.pc=0x1328#64) (valid : b1328Sym.res.obligs s) :
    Steps signImage s 1 1 (b1328 s) :=
  symRun_sound b1328Sym b1328At s p valid

def b132cWords : List (BitVec 32) := [0x00160537#32,0x02c00593#32,0x0022f637#32,0x0022f4b7#32,0x00003097#32,0xa14080e7#32]
theorem b132cAt : CodeAt signImage 0x132c#64 b132cWords :=
  Code.codeAt 203 b132cWords (by decide) (by decide +kernel)
shrincs_block b132cSym := symRun {noAlias:=true} b132cWords 0x132c#64 7
abbrev b132c (s : MachineState) := b132cSym.res.toState s
theorem b132c_steps (s : MachineState) (p : s.pc=0x132c#64) (valid : b132cSym.res.obligs s) :
    Steps signImage s 6 6 (b132c s) :=
  symRun_sound b132cSym b132cAt s p valid

def b1344Words : List (BitVec 32) := [0x00000a93#32,0x00102b37#32,0x00522537#32,0x32d50b9b#32,0x00001c37#32,0x00162537#32,0x04050c9b#32,0x01800913#32,0x42048d9b#32,0x00700493#32]
theorem b1344At : CodeAt signImage 0x1344#64 b1344Words :=
  Code.codeAt 209 b1344Words (by decide) (by decide +kernel)
shrincs_block b1344Sym := symRun {noAlias:=true} b1344Words 0x1344#64 11
abbrev b1344 (s : MachineState) := b1344Sym.res.toState s
theorem b1344_steps (s : MachineState) (p : s.pc=0x1344#64) (valid : b1344Sym.res.obligs s) :
    Steps signImage s 10 10 (b1344 s) :=
  symRun_sound b1344Sym b1344At s p valid

def b136cWords : List (BitVec 32) := [0x036a8533#32,0x01750533#32,0x02a13c23#32,0x05313023#32,0x00003503#32,0x04a13423#32,0x00803503#32,0x009a9693#32,0x04a13823#32,0x04013c23#32,0x06013023#32,0x06013423#32]
theorem b136cAt : CodeAt signImage 0x136c#64 b136cWords :=
  Code.codeAt 219 b136cWords (by decide) (by decide +kernel)
shrincs_block b136cSym := symRun {noAlias:=true} b136cWords 0x136c#64 13
abbrev b136c (s : MachineState) := b136cSym.res.toState s
theorem b136c_steps (s : MachineState) (p : s.pc=0x136c#64) (valid : b136cSym.res.obligs s) :
    Steps signImage s 12 15 (b136c s) :=
  symRun_sound b136cSym b136cAt s p valid
#print axioms b12a0_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b139cWords : List (BitVec 32) := [0x06013823#32,0x00160737#32]
theorem b139cAt : CodeAt signImage 0x139c#64 b139cWords :=
  Code.codeAt 231 b139cWords (by decide) (by decide +kernel)
shrincs_block b139cSym := symRun {noAlias:=true} b139cWords 0x139c#64 3
abbrev b139c (s : MachineState) := b139cSym.res.toState s
theorem b139c_steps (s : MachineState) (p : s.pc=0x139c#64) (valid : b139cSym.res.obligs s) :
    Steps signImage s 2 2 (b139c s) :=
  symRun_sound b139cSym b139cAt s p valid

def b13a4Words : List (BitVec 32) := [0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b13a4At : CodeAt signImage 0x13a4#64 b13a4Words :=
  Code.codeAt 233 b13a4Words (by decide) (by decide +kernel)
shrincs_block b13a4Sym := symRun {noAlias:=true} b13a4Words 0x13a4#64 5
abbrev b13a4 (s : MachineState) := b13a4Sym.res.toState s
theorem b13a4_steps (s : MachineState) (p : s.pc=0x13a4#64) (valid : b13a4Sym.res.obligs s) :
    Steps signImage s 4 4 (b13a4 s) :=
  symRun_sound b13a4Sym b13a4At s p valid

def b13b4Words : List (BitVec 32) := [0x00000073#32]
theorem b13b4At : CodeAt signImage 0x13b4#64 b13b4Words :=
  Code.codeAt 237 b13b4Words (by decide) (by decide +kernel)
theorem b13b4_fetch (s : MachineState) (p : s.pc=0x13b4#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b13b4At s p).trans rfl

def b13b8Words : List (BitVec 32) := [0x03013503#32,0x00a73c23#32,0x02813503#32,0x00a73823#32,0x02013503#32,0x00a73423#32,0x01813503#32,0x00a73023#32,0x03813503#32,0x01850533#32,0x02070713#32,0x02a13c23#32]
theorem b13b8At : CodeAt signImage 0x13b8#64 b13b8Words :=
  Code.codeAt 238 b13b8Words (by decide) (by decide +kernel)
shrincs_block b13b8Sym := symRun {noAlias:=true} b13b8Words 0x13b8#64 13
abbrev b13b8 (s : MachineState) := b13b8Sym.res.toState s
theorem b13b8_steps (s : MachineState) (p : s.pc=0x13b8#64) (valid : b13b8Sym.res.obligs s) :
    Steps signImage s 12 12 (b13b8 s) :=
  symRun_sound b13b8Sym b13b8At s p valid

def b13e8Words : List (BitVec 32) := [0xfb971ee3#32]
theorem b13e8At : CodeAt signImage 0x13e8#64 b13e8Words :=
  Code.codeAt 250 b13e8Words (by decide) (by decide +kernel)
shrincs_block b13e8Sym := symRun {noAlias:=true} b13e8Words 0x13e8#64 2
abbrev b13e8 (s : MachineState) := b13e8Sym.res.toState s
theorem b13e8_steps (s : MachineState) (p : s.pc=0x13e8#64) (valid : b13e8Sym.res.obligs s) :
    Steps signImage s 1 1 (b13e8 s) :=
  symRun_sound b13e8Sym b13e8At s p valid

def b13ecWords : List (BitVec 32) := [0x03268633#32,0x01b60633#32,0x00160537#32,0x20000593#32,0x00003097#32,0x954080e7#32]
theorem b13ecAt : CodeAt signImage 0x13ec#64 b13ecWords :=
  Code.codeAt 251 b13ecWords (by decide) (by decide +kernel)
shrincs_block b13ecSym := symRun {noAlias:=true} b13ecWords 0x13ec#64 7
abbrev b13ec (s : MachineState) := b13ecSym.res.toState s
theorem b13ec_steps (s : MachineState) (p : s.pc=0x13ec#64) (valid : b13ecSym.res.obligs s) :
    Steps signImage s 6 9 (b13ec s) :=
  symRun_sound b13ecSym b13ecAt s p valid

def b1404Words : List (BitVec 32) := [0x001a8a93#32,0xf69a92e3#32]
theorem b1404At : CodeAt signImage 0x1404#64 b1404Words :=
  Code.codeAt 257 b1404Words (by decide) (by decide +kernel)
shrincs_block b1404Sym := symRun {noAlias:=true} b1404Words 0x1404#64 3
abbrev b1404 (s : MachineState) := b1404Sym.res.toState s
theorem b1404_steps (s : MachineState) (p : s.pc=0x1404#64) (valid : b1404Sym.res.obligs s) :
    Steps signImage s 2 2 (b1404 s) :=
  symRun_sound b1404Sym b1404At s p valid

def b140cWords : List (BitVec 32) := [0x00c30537#32,0x32d5051b#32,0x02a13c23#32,0x05313023#32,0x00003503#32,0x04a13423#32,0x00803503#32,0x04a13823#32,0x04013c23#32,0x06013023#32,0x06013423#32,0x06013823#32]
theorem b140cAt : CodeAt signImage 0x140c#64 b140cWords :=
  Code.codeAt 259 b140cWords (by decide) (by decide +kernel)
shrincs_block b140cSym := symRun {noAlias:=true} b140cWords 0x140c#64 13
abbrev b140c (s : MachineState) := b140cSym.res.toState s
theorem b140c_steps (s : MachineState) (p : s.pc=0x140c#64) (valid : b140cSym.res.obligs s) :
    Steps signImage s 12 12 (b140c s) :=
  symRun_sound b140cSym b140cAt s p valid

def b143cWords : List (BitVec 32) := [0x001606b7#32,0x00001737#32,0x00161537#32,0x2c05079b#32]
theorem b143cAt : CodeAt signImage 0x143c#64 b143cWords :=
  Code.codeAt 271 b143cWords (by decide) (by decide +kernel)
shrincs_block b143cSym := symRun {noAlias:=true} b143cWords 0x143c#64 5
abbrev b143c (s : MachineState) := b143cSym.res.toState s
theorem b143c_steps (s : MachineState) (p : s.pc=0x143c#64) (valid : b143cSym.res.obligs s) :
    Steps signImage s 4 4 (b143c s) :=
  symRun_sound b143cSym b143cAt s p valid

def b144cWords : List (BitVec 32) := [0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b144cAt : CodeAt signImage 0x144c#64 b144cWords :=
  Code.codeAt 275 b144cWords (by decide) (by decide +kernel)
shrincs_block b144cSym := symRun {noAlias:=true} b144cWords 0x144c#64 5
abbrev b144c (s : MachineState) := b144cSym.res.toState s
theorem b144c_steps (s : MachineState) (p : s.pc=0x144c#64) (valid : b144cSym.res.obligs s) :
    Steps signImage s 4 4 (b144c s) :=
  symRun_sound b144cSym b144cAt s p valid
#print axioms b139c_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b145cWords : List (BitVec 32) := [0x00000073#32]
theorem b145cAt : CodeAt signImage 0x145c#64 b145cWords :=
  Code.codeAt 279 b145cWords (by decide) (by decide +kernel)
theorem b145c_fetch (s : MachineState) (p : s.pc=0x145c#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b145cAt s p).trans rfl

def b1460Words : List (BitVec 32) := [0x03013503#32,0x00a6bc23#32,0x02813503#32,0x00a6b823#32,0x02013503#32,0x00a6b423#32,0x01813503#32,0x00a6b023#32,0x03813503#32,0x00e50533#32,0x02068693#32,0x02a13c23#32]
theorem b1460At : CodeAt signImage 0x1460#64 b1460Words :=
  Code.codeAt 280 b1460Words (by decide) (by decide +kernel)
shrincs_block b1460Sym := symRun {noAlias:=true} b1460Words 0x1460#64 13
abbrev b1460 (s : MachineState) := b1460Sym.res.toState s
theorem b1460_steps (s : MachineState) (p : s.pc=0x1460#64) (valid : b1460Sym.res.obligs s) :
    Steps signImage s 12 12 (b1460 s) :=
  symRun_sound b1460Sym b1460At s p valid

def b1490Words : List (BitVec 32) := [0xfaf69ee3#32]
theorem b1490At : CodeAt signImage 0x1490#64 b1490Words :=
  Code.codeAt 292 b1490Words (by decide) (by decide +kernel)
shrincs_block b1490Sym := symRun {noAlias:=true} b1490Words 0x1490#64 2
abbrev b1490 (s : MachineState) := b1490Sym.res.toState s
theorem b1490_steps (s : MachineState) (p : s.pc=0x1490#64) (valid : b1490Sym.res.obligs s) :
    Steps signImage s 1 1 (b1490 s) :=
  symRun_sound b1490Sym b1490At s p valid

def b1494Words : List (BitVec 32) := [0x00244537#32,0x4205061b#32,0x00160537#32,0x12800593#32,0x00003097#32,0x8ac080e7#32]
theorem b1494At : CodeAt signImage 0x1494#64 b1494Words :=
  Code.codeAt 293 b1494Words (by decide) (by decide +kernel)
shrincs_block b1494Sym := symRun {noAlias:=true} b1494Words 0x1494#64 7
abbrev b1494 (s : MachineState) := b1494Sym.res.toState s
theorem b1494_steps (s : MachineState) (p : s.pc=0x1494#64) (valid : b1494Sym.res.obligs s) :
    Steps signImage s 6 6 (b1494 s) :=
  symRun_sound b1494Sym b1494At s p valid

def b14acWords : List (BitVec 32) := [0x00900b13#32,0x20000513#32,0x00a13423#32,0x13e00c13#32,0x1100006f#32]
theorem b14acAt : CodeAt signImage 0x14ac#64 b14acWords :=
  Code.codeAt 299 b14acWords (by decide) (by decide +kernel)
shrincs_block b14acSym := symRun {noAlias:=true} b14acWords 0x14ac#64 6
abbrev b14ac (s : MachineState) := b14acSym.res.toState s
theorem b14ac_steps (s : MachineState) (p : s.pc=0x14ac#64) (valid : b14acSym.res.obligs s) :
    Steps signImage s 5 5 (b14ac s) :=
  symRun_sound b14acSym b14acAt s p valid

def b14c0Words : List (BitVec 32) := [0x00459513#32,0x00ffb597#32,0x0d058593#32,0x00a585b3#32,0x00241613#32,0x00c585b3#32]
theorem b14c0At : CodeAt signImage 0x14c0#64 b14c0Words :=
  Code.codeAt 304 b14c0Words (by decide) (by decide +kernel)
shrincs_block b14c0Sym := symRun {noAlias:=true} b14c0Words 0x14c0#64 7
abbrev b14c0 (s : MachineState) := b14c0Sym.res.toState s
theorem b14c0_steps (s : MachineState) (p : s.pc=0x14c0#64) (valid : b14c0Sym.res.obligs s) :
    Steps signImage s 6 6 (b14c0 s) :=
  symRun_sound b14c0Sym b14c0At s p valid

def b14d8Words : List (BitVec 32) := [0x0005ab03#32]
theorem b14d8At : CodeAt signImage 0x14d8#64 b14d8Words :=
  Code.codeAt 310 b14d8Words (by decide) (by decide +kernel)
def b14d8 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b14d8_steps (s : MachineState) (p : s.pc=0x14d8#64) (valid : accessValid (s.getReg .x11+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b14d8 s) := by
  have hf : fetch signImage s=some (.base (.LW .x22 .x11 0#12)) := (CodeAt.fetch b14d8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x22 .x11 0#12))=some (.load .w .x22 .x11 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b14dcWords : List (BitVec 32) := [0x00ffb597#32,0x05858593#32,0x00a58533#32,0x00c50533#32]
theorem b14dcAt : CodeAt signImage 0x14dc#64 b14dcWords :=
  Code.codeAt 311 b14dcWords (by decide) (by decide +kernel)
shrincs_block b14dcSym := symRun {noAlias:=true} b14dcWords 0x14dc#64 5
abbrev b14dc (s : MachineState) := b14dcSym.res.toState s
theorem b14dc_steps (s : MachineState) (p : s.pc=0x14dc#64) (valid : b14dcSym.res.obligs s) :
    Steps signImage s 4 4 (b14dc s) :=
  symRun_sound b14dcSym b14dcAt s p valid

def b14ecWords : List (BitVec 32) := [0x00052503#32]
theorem b14ecAt : CodeAt signImage 0x14ec#64 b14ecWords :=
  Code.codeAt 315 b14ecWords (by decide) (by decide +kernel)
def b14ec (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b14ec_steps (s : MachineState) (p : s.pc=0x14ec#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b14ec s) := by
  have hf : fetch signImage s=some (.base (.LW .x10 .x10 0#12)) := (CodeAt.fetch b14ecAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x10 .x10 0#12))=some (.load .w .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b14f0Words : List (BitVec 32) := [0x00100593#32,0x0165153b#32,0x00955a9b#32,0x01659c3b#32,0x0c0a8463#32]
theorem b14f0At : CodeAt signImage 0x14f0#64 b14f0Words :=
  Code.codeAt 316 b14f0Words (by decide) (by decide +kernel)
shrincs_block b14f0Sym := symRun {noAlias:=true} b14f0Words 0x14f0#64 6
abbrev b14f0 (s : MachineState) := b14f0Sym.res.toState s
theorem b14f0_steps (s : MachineState) (p : s.pc=0x14f0#64) (valid : b14f0Sym.res.obligs s) :
    Steps signImage s 5 5 (b14f0 s) :=
  symRun_sound b14f0Sym b14f0At s p valid
#print axioms b145c_fetch
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1504Words : List (BitVec 32) := [0x00000b93#32,0x00841513#32,0x02d50c93#32,0x00001db7#32,0x00162537#32,0x0405049b#32,0x00220937#32]
theorem b1504At : CodeAt signImage 0x1504#64 b1504Words :=
  Code.codeAt 321 b1504Words (by decide) (by decide +kernel)
shrincs_block b1504Sym := symRun {noAlias:=true} b1504Words 0x1504#64 8
abbrev b1504 (s : MachineState) := b1504Sym.res.toState s
theorem b1504_steps (s : MachineState) (p : s.pc=0x1504#64) (valid : b1504Sym.res.obligs s) :
    Steps signImage s 7 7 (b1504 s) :=
  symRun_sound b1504Sym b1504At s p valid

def b1520Words : List (BitVec 32) := [0x00102537#32,0x02ab8533#32,0x00ac8533#32,0x02a13c23#32,0x05313023#32,0x00003503#32,0x04a13423#32,0x00803503#32,0x009b9693#32,0x04a13823#32,0x04013c23#32,0x06013023#32]
theorem b1520At : CodeAt signImage 0x1520#64 b1520Words :=
  Code.codeAt 328 b1520Words (by decide) (by decide +kernel)
shrincs_block b1520Sym := symRun {noAlias:=true} b1520Words 0x1520#64 13
abbrev b1520 (s : MachineState) := b1520Sym.res.toState s
theorem b1520_steps (s : MachineState) (p : s.pc=0x1520#64) (valid : b1520Sym.res.obligs s) :
    Steps signImage s 12 15 (b1520 s) :=
  symRun_sound b1520Sym b1520At s p valid

def b1550Words : List (BitVec 32) := [0x06013423#32,0x06013823#32,0x00160737#32]
theorem b1550At : CodeAt signImage 0x1550#64 b1550Words :=
  Code.codeAt 340 b1550Words (by decide) (by decide +kernel)
shrincs_block b1550Sym := symRun {noAlias:=true} b1550Words 0x1550#64 4
abbrev b1550 (s : MachineState) := b1550Sym.res.toState s
theorem b1550_steps (s : MachineState) (p : s.pc=0x1550#64) (valid : b1550Sym.res.obligs s) :
    Steps signImage s 3 3 (b1550 s) :=
  symRun_sound b1550Sym b1550At s p valid

def b155cWords : List (BitVec 32) := [0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b155cAt : CodeAt signImage 0x155c#64 b155cWords :=
  Code.codeAt 343 b155cWords (by decide) (by decide +kernel)
shrincs_block b155cSym := symRun {noAlias:=true} b155cWords 0x155c#64 5
abbrev b155c (s : MachineState) := b155cSym.res.toState s
theorem b155c_steps (s : MachineState) (p : s.pc=0x155c#64) (valid : b155cSym.res.obligs s) :
    Steps signImage s 4 4 (b155c s) :=
  symRun_sound b155cSym b155cAt s p valid

def b156cWords : List (BitVec 32) := [0x00000073#32]
theorem b156cAt : CodeAt signImage 0x156c#64 b156cWords :=
  Code.codeAt 347 b156cWords (by decide) (by decide +kernel)
theorem b156c_fetch (s : MachineState) (p : s.pc=0x156c#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b156cAt s p).trans rfl

def b1570Words : List (BitVec 32) := [0x03013503#32,0x00a73c23#32,0x02813503#32,0x00a73823#32,0x02013503#32,0x00a73423#32,0x01813503#32,0x00a73023#32,0x03813503#32,0x01b50533#32,0x02070713#32,0x02a13c23#32]
theorem b1570At : CodeAt signImage 0x1570#64 b1570Words :=
  Code.codeAt 348 b1570Words (by decide) (by decide +kernel)
shrincs_block b1570Sym := symRun {noAlias:=true} b1570Words 0x1570#64 13
abbrev b1570 (s : MachineState) := b1570Sym.res.toState s
theorem b1570_steps (s : MachineState) (p : s.pc=0x1570#64) (valid : b1570Sym.res.obligs s) :
    Steps signImage s 12 12 (b1570 s) :=
  symRun_sound b1570Sym b1570At s p valid

def b15a0Words : List (BitVec 32) := [0xfa971ee3#32]
theorem b15a0At : CodeAt signImage 0x15a0#64 b15a0Words :=
  Code.codeAt 360 b15a0Words (by decide) (by decide +kernel)
shrincs_block b15a0Sym := symRun {noAlias:=true} b15a0Words 0x15a0#64 2
abbrev b15a0 (s : MachineState) := b15a0Sym.res.toState s
theorem b15a0_steps (s : MachineState) (p : s.pc=0x15a0#64) (valid : b15a0Sym.res.obligs s) :
    Steps signImage s 1 1 (b15a0 s) :=
  symRun_sound b15a0Sym b15a0At s p valid

def b15a4Words : List (BitVec 32) := [0x01800513#32,0x02a68633#32,0x01260633#32,0x00160537#32,0x20000593#32,0x00002097#32,0x798080e7#32]
theorem b15a4At : CodeAt signImage 0x15a4#64 b15a4Words :=
  Code.codeAt 361 b15a4Words (by decide) (by decide +kernel)
shrincs_block b15a4Sym := symRun {noAlias:=true} b15a4Words 0x15a4#64 8
abbrev b15a4 (s : MachineState) := b15a4Sym.res.toState s
theorem b15a4_steps (s : MachineState) (p : s.pc=0x15a4#64) (valid : b15a4Sym.res.obligs s) :
    Steps signImage s 7 10 (b15a4 s) :=
  symRun_sound b15a4Sym b15a4At s p valid

def b15c0Words : List (BitVec 32) := [0x001b8b93#32,0xf55b9ee3#32]
theorem b15c0At : CodeAt signImage 0x15c0#64 b15c0Words :=
  Code.codeAt 368 b15c0Words (by decide) (by decide +kernel)
shrincs_block b15c0Sym := symRun {noAlias:=true} b15c0Words 0x15c0#64 3
abbrev b15c0 (s : MachineState) := b15c0Sym.res.toState s
theorem b15c0_steps (s : MachineState) (p : s.pc=0x15c0#64) (valid : b15c0Sym.res.obligs s) :
    Steps signImage s 2 2 (b15c0 s) :=
  symRun_sound b15c0Sym b15c0At s p valid

def b15c8Words : List (BitVec 32) := [0x01813423#32]
theorem b15c8At : CodeAt signImage 0x15c8#64 b15c8Words :=
  Code.codeAt 370 b15c8Words (by decide) (by decide +kernel)
shrincs_block b15c8Sym := symRun {noAlias:=true} b15c8Words 0x15c8#64 2
abbrev b15c8 (s : MachineState) := b15c8Sym.res.toState s
theorem b15c8_steps (s : MachineState) (p : s.pc=0x15c8#64) (valid : b15c8Sym.res.obligs s) :
    Steps signImage s 1 1 (b15c8 s) :=
  symRun_sound b15c8Sym b15c8At s p valid
#print axioms b1504_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b15ccWords : List (BitVec 32) := [0x00000a93#32,0x00300c93#32,0x07b00b93#32,0x023c9d93#32,0x000204b7#32,0x05c0006f#32]
theorem b15ccAt : CodeAt signImage 0x15cc#64 b15ccWords :=
  Code.codeAt 371 b15ccWords (by decide) (by decide +kernel)
shrincs_block b15ccSym := symRun {noAlias:=true} b15ccWords 0x15cc#64 7
abbrev b15cc (s : MachineState) := b15ccSym.res.toState s
theorem b15cc_steps (s : MachineState) (p : s.pc=0x15cc#64) (valid : b15ccSym.res.obligs s) :
    Steps signImage s 6 6 (b15cc s) :=
  symRun_sound b15ccSym b15ccAt s p valid

def b15e4Words : List (BitVec 32) := [0x00813503#32,0x01550533#32]
theorem b15e4At : CodeAt signImage 0x15e4#64 b15e4Words :=
  Code.codeAt 377 b15e4Words (by decide) (by decide +kernel)
shrincs_block b15e4Sym := symRun {noAlias:=true} b15e4Words 0x15e4#64 3
abbrev b15e4 (s : MachineState) := b15e4Sym.res.toState s
theorem b15e4_steps (s : MachineState) (p : s.pc=0x15e4#64) (valid : b15e4Sym.res.obligs s) :
    Steps signImage s 2 2 (b15e4 s) :=
  symRun_sound b15e4Sym b15e4At s p valid

def b15ecWords : List (BitVec 32) := [0x02051513#32,0x03b53533#32,0x00950933#32,0x03810513#32,0x00040613#32,0x000a8693#32,0x00098713#32,0x00078d13#32,0x00000813#32,0x00000893#32,0x00001097#32,0xc84080e7#32]
theorem b15ecAt : CodeAt signImage 0x15ec#64 b15ecWords :=
  Code.codeAt 379 b15ecWords (by decide) (by decide +kernel)
shrincs_block b15ecSym := symRun {noAlias:=true} b15ecWords 0x15ec#64 13
abbrev b15ec (s : MachineState) := b15ecSym.res.toState s
theorem b15ec_steps (s : MachineState) (p : s.pc=0x15ec#64) (valid : b15ecSym.res.obligs s) :
    Steps signImage s 12 15 (b15ec s) :=
  symRun_sound b15ecSym b15ecAt s p valid

def b161cWords : List (BitVec 32) := [0x04813503#32,0x00a93823#32,0x04013503#32,0x00a93423#32,0x03813503#32,0x001a8a9b#32,0x00a93023#32,0x035c0e63#32]
theorem b161cAt : CodeAt signImage 0x161c#64 b161cWords :=
  Code.codeAt 391 b161cWords (by decide) (by decide +kernel)
shrincs_block b161cSym := symRun {noAlias:=true} b161cWords 0x161c#64 9
abbrev b161c (s : MachineState) := b161cSym.res.toState s
theorem b161c_steps (s : MachineState) (p : s.pc=0x161c#64) (valid : b161cSym.res.obligs s) :
    Steps signImage s 8 8 (b161c s) :=
  symRun_sound b161cSym b161cAt s p valid

def b163cWords : List (BitVec 32) := [0x01940a63#32]
theorem b163cAt : CodeAt signImage 0x163c#64 b163cWords :=
  Code.codeAt 399 b163cWords (by decide) (by decide +kernel)
shrincs_block b163cSym := symRun {noAlias:=true} b163cWords 0x163c#64 2
abbrev b163c (s : MachineState) := b163cSym.res.toState s
theorem b163c_steps (s : MachineState) (p : s.pc=0x163c#64) (valid : b163cSym.res.obligs s) :
    Steps signImage s 1 1 (b163c s) :=
  symRun_sound b163cSym b163cAt s p valid

def b1640Words : List (BitVec 32) := [0x01013583#32,0x000d0793#32,0xf9941ee3#32]
theorem b1640At : CodeAt signImage 0x1640#64 b1640Words :=
  Code.codeAt 400 b1640Words (by decide) (by decide +kernel)
shrincs_block b1640Sym := symRun {noAlias:=true} b1640Words 0x1640#64 4
abbrev b1640 (s : MachineState) := b1640Sym.res.toState s
theorem b1640_steps (s : MachineState) (p : s.pc=0x1640#64) (valid : b1640Sym.res.obligs s) :
    Steps signImage s 3 3 (b1640 s) :=
  symRun_sound b1640Sym b1640At s p valid

def b164cWords : List (BitVec 32) := [0x0140006f#32]
theorem b164cAt : CodeAt signImage 0x164c#64 b164cWords :=
  Code.codeAt 403 b164cWords (by decide) (by decide +kernel)
shrincs_block b164cSym := symRun {noAlias:=true} b164cWords 0x164c#64 2
abbrev b164c (s : MachineState) := b164cSym.res.toState s
theorem b164c_steps (s : MachineState) (p : s.pc=0x164c#64) (valid : b164cSym.res.obligs s) :
    Steps signImage s 1 1 (b164c s) :=
  symRun_sound b164cSym b164cAt s p valid

def b1650Words : List (BitVec 32) := [0x07cab513#32,0x00154593#32,0x000d0793#32,0xf99414e3#32]
theorem b1650At : CodeAt signImage 0x1650#64 b1650Words :=
  Code.codeAt 404 b1650Words (by decide) (by decide +kernel)
shrincs_block b1650Sym := symRun {noAlias:=true} b1650Words 0x1650#64 5
abbrev b1650 (s : MachineState) := b1650Sym.res.toState s
theorem b1650_steps (s : MachineState) (p : s.pc=0x1650#64) (valid : b1650Sym.res.obligs s) :
    Steps signImage s 4 4 (b1650 s) :=
  symRun_sound b1650Sym b1650At s p valid

def b1660Words : List (BitVec 32) := [0x015be663#32]
theorem b1660At : CodeAt signImage 0x1660#64 b1660Words :=
  Code.codeAt 408 b1660Words (by decide) (by decide +kernel)
shrincs_block b1660Sym := symRun {noAlias:=true} b1660Words 0x1660#64 2
abbrev b1660 (s : MachineState) := b1660Sym.res.toState s
theorem b1660_steps (s : MachineState) (p : s.pc=0x1660#64) (valid : b1660Sym.res.obligs s) :
    Steps signImage s 1 1 (b1660 s) :=
  symRun_sound b1660Sym b1660At s p valid

def b1664Words : List (BitVec 32) := [0x200ae513#32,0xf85ff06f#32]
theorem b1664At : CodeAt signImage 0x1664#64 b1664Words :=
  Code.codeAt 409 b1664Words (by decide) (by decide +kernel)
shrincs_block b1664Sym := symRun {noAlias:=true} b1664Words 0x1664#64 3
abbrev b1664 (s : MachineState) := b1664Sym.res.toState s
theorem b1664_steps (s : MachineState) (p : s.pc=0x1664#64) (valid : b1664Sym.res.obligs s) :
    Steps signImage s 2 2 (b1664 s) :=
  symRun_sound b1664Sym b1664At s p valid
#print axioms b15cc_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end
