import ShrincsGolfCandidate.Caps2833.PacketFields
import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode
import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.PacketArray

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketDisposition
open PacketModel PacketAlgorithm PacketFields PacketLongDiv PacketPlane
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem equal (g : Nat) (ans : Nat→BitVec 256) (ok : g=512 ∨ g=44 ∨ g=296) :
    remain (input ans g) g=table g ↔ exceptional g ans :=by
  simpa [accepts,exceptional] using fallback g ok ans

theorem different_count (g : Nat) (ans : Nat→BitVec 256) (ok : g=512 ∨ g=44 ∨ g=296)
    (len : (remain (input ans g) g).length≠boundWidth g) : ¬exceptional g ans :=by
  intro rare
  have eq:=congrArg List.length ((equal g ans ok).mpr rare)
  exact len (eq.trans (digits_length _ _))

theorem active_bound (g j : Nat) (ans : Nat→BitVec 256) (ok : g=512 ∨ g=44 ∨ g=296) :
    (remain (input ans g) j).length≤256 :=by
  have h:=PacketFields.width (input ans g) j
  have len : (input ans g).length=8*highWords g:=digits_length _ _
  have bound : 8*highWords g≤256 :=by rcases ok with rfl|rfl|rfl <;> decide
  omega
#print axioms equal
end ShrincsGolfCandidate.Caps2833.PacketDisposition
end

section

namespace ShrincsGolfCandidate.Caps2833.PacketFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def code : List (BitVec 32) := [0x0068a023#32,0x00488893#32,0x00480813#32,0xfc5896e3#32]
theorem kg_code : CodeAt keygenImage 0x1a60#64 code := KG.Code.codeAt 664 _ (by decide) (by decide +kernel)
theorem sg_code : CodeAt signImage 0x3e20#64 code := Signer.Code.codeAt 2952 _ (by decide) (by decide +kernel)

def endPc (B next stop : Word) : Word := if next=stop then B+16#64 else B-40#64

theorem commit {image : Image} {B : Word} (hc : CodeAt image B code) (s : MachineState) (p : s.pc=B)
    (dst : Word) (outReg : s.getReg .x17=dst) (valid : accessValid dst 4=true) :
    ∃ t,Steps image s 4 4 t ∧ t.pc=endPc B (dst+4#64) (s.getReg .x5) ∧ t.getReg .x17=dst+4#64 ∧
    t.getReg .x16=s.getReg .x16+4#64 ∧ RegsPreserved [.x16,.x17] s t ∧
    ∀ a,t.getMem a=(s.setWord32 dst ((s.getReg .x6).truncate 32)).getMem a := by
  let s1:=(s.setWord32 dst ((s.getReg .x6).truncate 32)).setPC (B+4#64)
  have f0 : fetch image s=some (.base (.SW .x17 .x6 0#12)) :=
    (CodeAt.fetch_at hc 0 0x0068a023#32 rfl s (by simpa using p)).trans rfl
  have a : Steps image s 1 1 s1 := by
    refine (Steps.step f0 ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.store .w .x17 .x6 0) rfl]
    simp only [Micro.exec,outReg,StoreKind.width,StoreKind.write,p]
    rw [show (dst+(0:Word))=dst by bv_omega,valid]
    rfl
  let s2:=(s1.setReg .x17 (dst+4#64)).setPC (B+8#64)
  have f1 : fetch image s1=some (.base (.ADDI .x17 .x17 4#12)) :=
    (CodeAt.fetch_at hc 1 0x00488893#32 rfl s1 (by rfl)).trans rfl
  have b : Steps image s1 1 1 s2 := by
    refine (Steps.step f1 ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.alu .x17 .add (.reg .x17) (.imm 4)) rfl]
    change some ((s1.setReg .x17 (s.getReg .x17+4#64)).setPC ((B+4#64)+4#64))=_
    rw [outReg,BitVec.add_assoc];rfl
  let s3:=(s2.setReg .x16 (s.getReg .x16+4#64)).setPC (B+12#64)
  have f2 : fetch image s2=some (.base (.ADDI .x16 .x16 4#12)) :=
    (CodeAt.fetch_at hc 2 0x00480813#32 rfl s2 (by rfl)).trans rfl
  have c : Steps image s2 1 1 s3 := by
    refine (Steps.step f2 ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.alu .x16 .add (.reg .x16) (.imm 4)) rfl]
    change some ((s2.setReg .x16 (s.getReg .x16+4#64)).setPC ((B+8#64)+4#64))=_
    rw [BitVec.add_assoc];rfl
  have f3 : fetch image s3=some (.base (.BNE .x17 .x5 8140#13)) :=
    (CodeAt.fetch_at hc 3 0xfc5896e3#32 rfl s3 (by rfl)).trans rfl
  let t:=s3.setPC (endPc B (dst+4#64) (s.getReg .x5))
  have d : Steps image s3 1 1 t := by
    refine (Steps.step f3 ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (m:=.branch .ne .x17 .x5 (.ofInt 64 (-52))) rfl]
    change some (s3.setPC (if dst+4#64!=s.getReg .x5 then (B+12#64)+BitVec.ofInt 64 (-52) else (B+12#64)+4#64))=_
    apply congrArg (fun w : Word=>some (s3.setPC w))
    by_cases h : dst+4#64=s.getReg .x5
    · simp [endPc,h,BitVec.add_assoc]
    · have h' : (dst+4#64 != s.getReg .x5)=true :=by simpa using h
      rw [h',if_pos rfl,endPc,if_neg h];bv_omega
  exact ⟨t,((a.trans b).trans c).trans d,rfl,rfl,rfl,
    fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩

#print axioms commit
end ShrincsGolfCandidate.Caps2833.PacketFill
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def code : List (BitVec 32) := [0xffe84303#32,0xffd84383#32,0xfff84e03#32,0x00084e83#32]
theorem keygen_at : CodeAt keygenImage 0x1a38#64 code := KG.Code.codeAt 654 code (by decide) (by decide +kernel)
theorem sign_at : CodeAt signImage 0x3df8#64 code := Signer.Code.codeAt 2942 code (by decide) (by decide +kernel)

def atByte (s : MachineState) (p : Word) (j : Nat) : Word := (s.getByte (p+BitVec.ofNat 64 j)).zeroExtend 64

private theorem load (s : MachineState) (i : Instruction) (rd : Reg) (disp addr pc answer : Word)
    (hc : classify i = some (.load .bu rd .x16 disp)) (hr : s.getReg .x16+disp=addr)
    (hv : accessValid addr 1 = true) (hw : (s.getByte addr).zeroExtend 64=answer) (hp : s.pc+4=pc) :
    ordinaryStep s i = some ((s.setReg rd answer).setPC pc) := by
  rw [classify_sound hc];simp only [Micro.exec,hr,LoadKind.width,hv,if_true,LoadKind.read,hp,hw]
theorem run {image : Image} {B : Word} (hc : CodeAt image B code) (s : MachineState) (p : Word)
    (hp : s.pc=B) (ptr : s.getReg .x16=p+3#64) (valid : ∀ j : Fin 4,accessValid (p+BitVec.ofNat 64 j.val) 1=true) :
    ∃ t,Steps image s 4 4 t ∧ t.pc=B+16#64 ∧ t.getReg .x6=atByte s p 1 ∧ t.getReg .x7=atByte s p 0 ∧
      t.getReg .x28=atByte s p 2 ∧ t.getReg .x29=atByte s p 3 ∧ RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      ∀ a,t.getMem a=s.getMem a := by
  let s1:=(s.setReg .x6 (atByte s p 1)).setPC (B+4#64)
  have a0 : Steps image s 1 1 s1 := by
    have find : fetch image s=some (.base (.LBU .x6 .x16 4094#12)) := (CodeAt.fetch_at hc 0 0xffe84303#32 rfl s (by simpa using hp)).trans rfl
    have eq : s.getReg .x16+BitVec.ofInt 64 (-2)=p+1#64 := by
      change s.getReg .x16+BitVec.ofInt 64 (-2)=_;rw [ptr,BitVec.add_assoc];rfl
    have pc : s.pc+4=B+4#64 := by rw [hp];rfl
    exact (Steps.step find (load s _ .x6 (.ofInt 64 (-2)) (p+1#64) _ _ rfl eq (valid 1) rfl pc) (.refl _)).of_eq rfl (by decide)
  let s2:=(s1.setReg .x7 (atByte s p 0)).setPC (B+8#64)
  have a1 : Steps image s1 1 1 s2 := by
    have find : fetch image s1=some (.base (.LBU .x7 .x16 4093#12)) := (CodeAt.fetch_at hc 1 0xffd84383#32 rfl s1 (by rfl)).trans rfl
    have eq : s1.getReg .x16+BitVec.ofInt 64 (-3)=p+0#64 := by
      change s.getReg .x16+BitVec.ofInt 64 (-3)=_;rw [ptr,BitVec.add_assoc];rfl
    have pc : s1.pc+4=B+8#64 := by change (B+4#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step find (load s1 _ .x7 (.ofInt 64 (-3)) (p+0#64) _ _ rfl eq (valid 0) rfl pc) (.refl _)).of_eq rfl (by decide)
  let s3:=(s2.setReg .x28 (atByte s p 2)).setPC (B+12#64)
  have a2 : Steps image s2 1 1 s3 := by
    have find : fetch image s2=some (.base (.LBU .x28 .x16 4095#12)) := (CodeAt.fetch_at hc 2 0xfff84e03#32 rfl s2 (by rfl)).trans rfl
    have eq : s2.getReg .x16+BitVec.ofInt 64 (-1)=p+2#64 := by
      change s.getReg .x16+BitVec.ofInt 64 (-1)=_;rw [ptr,BitVec.add_assoc];rfl
    have pc : s2.pc+4=B+12#64 := by change (B+8#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step find (load s2 _ .x28 (.ofInt 64 (-1)) (p+2#64) _ _ rfl eq (valid 2) rfl pc) (.refl _)).of_eq rfl (by decide)
  let s4:=(s3.setReg .x29 (atByte s p 3)).setPC (B+16#64)
  have a3 : Steps image s3 1 1 s4 := by
    have find : fetch image s3=some (.base (.LBU .x29 .x16 0#12)) := (CodeAt.fetch_at hc 3 0x00084e83#32 rfl s3 (by rfl)).trans rfl
    have eq : s3.getReg .x16+BitVec.ofInt 64 (0)=p+3#64 := by
      change s.getReg .x16+BitVec.ofInt 64 (0)=_;rw [ptr,BitVec.add_assoc];rfl
    have pc : s3.pc+4=B+16#64 := by change (B+12#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step find (load s3 _ .x29 (.ofInt 64 (0)) (p+3#64) _ _ rfl eq (valid 3) rfl pc) (.refl _)).of_eq rfl (by decide)
  exact ⟨s4,((a0.trans a1).trans a2).trans a3,rfl,rfl,rfl,rfl,rfl,
    fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketGather
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCellFacts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
theorem addressFacts : ∀ i:Fin 512,
    BitVec.ofNat 64 i.val*113#64=BitVec.ofNat 64 (113*i.val) ∧
    (BinOp.w .srl).eval (BitVec.ofNat 64 (113*i.val)) 3=BitVec.ofNat 64 (113*i.val/8) ∧
    BitVec.ofNat 64 i.val*24#64=BitVec.ofNat 64 (24*i.val) ∧
    (BinOp.w .srl).eval (BitVec.ofNat 64 (113*i.val)+64#64) 3=BitVec.ofNat 64 (113*i.val/8+8) :=by decide +kernel
theorem shiftR : ∀ j:Fin 8,(BitVec.ofNat 64 j.val).toNat%64=j.val :=by decide +kernel
def masked (raw : Word) (shift : Nat) : Word := ((raw >>> shift) <<< 15) >>> 15
theorem masked_nat (raw : Word) (shift : Nat) : (masked raw shift).toNat=(raw.toNat/2^shift)%2^49 :=by
  rw [masked,ShrincsGolfCandidate.F5_2871.Machine.Base.bv_shl_shr_toNat _ 15 (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
end ShrincsGolfCandidate.Caps2833.PacketCellFacts
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCellKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCellFacts
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem start (s : MachineState) (j : Fin 512) (input : Word) (pc : s.pc=0x1b9c#64)
    (idx : s.getReg .x17=BitVec.ofNat 64 j.val) (w : s.getReg .x28=113#64) (ip : s.getReg .x10=input) :
    let t:=b1b9c s
    Steps keygenImage s 3 6 t ∧ t.pc=0x1ba8#64 ∧ t.getReg .x19=BitVec.ofNat 64 (113*j.val) ∧
    t.getReg .x20=BitVec.ofNat 64 (113*j.val/8) ∧ t.getReg .x21=input+BitVec.ofNat 64 (113*j.val/8) ∧
    RegsPreserved [.x19,.x20,.x21] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  have f:=addressFacts j
  have bits : s.getReg .x17*s.getReg .x28=BitVec.ofNat 64 (113*j.val) :=by rw [idx,w,f.1]
  have off : (BinOp.w .srl).eval (s.getReg .x17*s.getReg .x28) 3=BitVec.ofNat 64 (113*j.val/8) :=by rw [bits,f.2.1]
  exact ⟨b1b9c_steps s pc (by trivial),rfl,bits,off,by change s.getReg .x10+((BinOp.w .srl).eval (s.getReg .x17*s.getReg .x28) 3)=_;rw [ip,off],
    SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

theorem middle (s : MachineState) (j : Fin 512) (input output low : Word) (pc : s.pc=0x1aa8#64)
    (i : s.getReg .x17=BitVec.ofNat 64 j.val) (w : s.getReg .x31=24#64) (outReg : s.getReg .x12=output)
    (inReg : s.getReg .x10=input) (bit : s.getReg .x19=BitVec.ofNat 64 (113*j.val)) (data : s.getReg .x21=low)
    (valid : accessValid (output+BitVec.ofNat 64 (24*j.val)) 8=true) :
    let dst:=output+BitVec.ofNat 64 (24*j.val)
    let t:=b1aa8 s
    Steps keygenImage s 6 9 t ∧ t.pc=0x1ac0#64 ∧ t.getReg .x20=dst ∧ t.getReg .x19=input+BitVec.ofNat 64 (113*j.val/8+8) ∧
    RegsPreserved [.x19,.x20] s t ∧ ∀ x,t.getMem x=(s.setMem dst low).getMem x :=by
  have f:=addressFacts j
  have target : s.getReg .x12+s.getReg .x17*s.getReg .x31=output+BitVec.ofNat 64 (24*j.val) :=by rw [i,w,outReg,f.2.2.1]
  have lower : (BinOp.w .srl).eval (s.getReg .x19+64#64) 3=BitVec.ofNat 64 (113*j.val/8+8) :=by rw [bit,f.2.2.2]
  refine ⟨b1aa8_steps s pc (by simp [Result.obligs,b1aa8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,target,valid]),rfl,target,?_,
       SymState.regsPreserved (by decide) s _,?_⟩
  · change s.getReg .x10+(BinOp.w .srl).eval (s.getReg .x19+64#64) 3=_;rw [inReg,lower]
  · intro x
    change memEval s b1aa8Sym.res.st.mem x=_
    simp only [b1aa8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,target,data]
    by_cases h : x=output+BitVec.ofNat 64 (24*j.val) <;> simp [h]

theorem finish (s : MachineState) (j g : Nat) (room : j<g) (limit : g≤512) (sh : Fin 8) (dest raw rem : Word)
    (pc : s.pc=0x1b0c#64) (ix : s.getReg .x17=BitVec.ofNat 64 j) (stop : s.getReg .x6=BitVec.ofNat 64 g)
    (read : s.getReg .x19=raw) (offset : s.getReg .x18=BitVec.ofNat 64 sh.val) (whereAt : s.getReg .x20=dest)
    (r : s.getReg .x9=rem) (v8 : accessValid (dest+8#64) 8=true) (v16 : accessValid (dest+16#64) 8=true) :
    let hi:=masked raw sh.val
    let t:=b1b0c s
    Steps keygenImage s 7 7 t ∧ t.pc=(if j+1=g then 0x1c2c#64 else 0x1b28#64) ∧
    t.getReg .x17=BitVec.ofNat 64 (j+1) ∧ RegsPreserved [.x17,.x18] s t ∧
    ∀ x,t.getMem x=((s.setMem (dest+8#64) hi).setMem (dest+16#64) rem).getMem x :=by
  have high : ((s.getReg .x19 >>> ((s.getReg .x18).toNat%64)) <<< 15) >>> 15=masked raw sh.val :=by rw [read,offset,shiftR];rfl
  have next : s.getReg .x17+1#64=BitVec.ofNat 64 (j+1) :=by rw [ix,BitVec.ofNat_add]
  have nextTest : (s.getReg .x17+1#64==s.getReg .x6)=decide (j+1=g) :=by
    rw [next,stop];by_cases eq:j+1=g
    · simp [eq]
    · have diff : BitVec.ofNat 64 (j+1)≠BitVec.ofNat 64 g :=by
        intro h;have h':=congrArg BitVec.toNat h;change (j+1)%2^64=g%2^64 at h';omega
      simp [diff,eq]
  have safe : b1b0cSym.res.obligs s :=by
    simp [Result.obligs,b1b0cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,whereAt,v8,v16]
  refine ⟨b1b0c_steps s pc safe,?_,next,SymState.regsPreserved (by decide) s _,?_⟩
  · change (if s.getReg .x17+1#64==s.getReg .x6 then 0x1c2c#64 else 0x1b28#64)=_
    rw [nextTest];by_cases eq:j+1=g <;> simp [eq]
  · intro x
    change memEval s b1b0cSym.res.st.mem x=_
    simp only [b1b0cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,whereAt,r,high]
    by_cases h8 : x=dest+8#64 <;> by_cases h16 : x=dest+16#64 <;> simp [h8,h16,high]
#print axioms start
#print axioms middle
#print axioms finish
end ShrincsGolfCandidate.Caps2833.PacketCellKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCellSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCellFacts
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem start (s : MachineState) (j : Fin 512) (input : Word) (pc : s.pc=0x3f5c#64)
    (idx : s.getReg .x17=BitVec.ofNat 64 j.val) (w : s.getReg .x28=113#64) (ip : s.getReg .x10=input) :
    let t:=b1b9c s
    Steps signImage s 3 6 t ∧ t.pc=0x3f68#64 ∧ t.getReg .x19=BitVec.ofNat 64 (113*j.val) ∧
    t.getReg .x20=BitVec.ofNat 64 (113*j.val/8) ∧ t.getReg .x21=input+BitVec.ofNat 64 (113*j.val/8) ∧
    RegsPreserved [.x19,.x20,.x21] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  have f:=addressFacts j
  have bits : s.getReg .x17*s.getReg .x28=BitVec.ofNat 64 (113*j.val) :=by rw [idx,w,f.1]
  have off : (BinOp.w .srl).eval (s.getReg .x17*s.getReg .x28) 3=BitVec.ofNat 64 (113*j.val/8) :=by rw [bits,f.2.1]
  exact ⟨b1b9c_steps s pc (by trivial),rfl,bits,off,by change s.getReg .x10+((BinOp.w .srl).eval (s.getReg .x17*s.getReg .x28) 3)=_;rw [ip,off],
    SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

theorem middle (s : MachineState) (j : Fin 512) (input output low : Word) (pc : s.pc=0x3e68#64)
    (i : s.getReg .x17=BitVec.ofNat 64 j.val) (w : s.getReg .x31=24#64) (outReg : s.getReg .x12=output)
    (inReg : s.getReg .x10=input) (bit : s.getReg .x19=BitVec.ofNat 64 (113*j.val)) (data : s.getReg .x21=low)
    (valid : accessValid (output+BitVec.ofNat 64 (24*j.val)) 8=true) :
    let dst:=output+BitVec.ofNat 64 (24*j.val)
    let t:=b1aa8 s
    Steps signImage s 6 9 t ∧ t.pc=0x3e80#64 ∧ t.getReg .x20=dst ∧ t.getReg .x19=input+BitVec.ofNat 64 (113*j.val/8+8) ∧
    RegsPreserved [.x19,.x20] s t ∧ ∀ x,t.getMem x=(s.setMem dst low).getMem x :=by
  have f:=addressFacts j
  have target : s.getReg .x12+s.getReg .x17*s.getReg .x31=output+BitVec.ofNat 64 (24*j.val) :=by rw [i,w,outReg,f.2.2.1]
  have lower : (BinOp.w .srl).eval (s.getReg .x19+64#64) 3=BitVec.ofNat 64 (113*j.val/8+8) :=by rw [bit,f.2.2.2]
  refine ⟨b1aa8_steps s pc (by simp [Result.obligs,b1aa8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,target,valid]),rfl,target,?_,
       SymState.regsPreserved (by decide) s _,?_⟩
  · change s.getReg .x10+(BinOp.w .srl).eval (s.getReg .x19+64#64) 3=_;rw [inReg,lower]
  · intro x
    change memEval s b1aa8Sym.res.st.mem x=_
    simp only [b1aa8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,target,data]
    by_cases h : x=output+BitVec.ofNat 64 (24*j.val) <;> simp [h]

theorem finish (s : MachineState) (j g : Nat) (room : j<g) (limit : g≤512) (sh : Fin 8) (dest raw rem : Word)
    (pc : s.pc=0x3ecc#64) (ix : s.getReg .x17=BitVec.ofNat 64 j) (stop : s.getReg .x6=BitVec.ofNat 64 g)
    (read : s.getReg .x19=raw) (offset : s.getReg .x18=BitVec.ofNat 64 sh.val) (whereAt : s.getReg .x20=dest)
    (r : s.getReg .x9=rem) (v8 : accessValid (dest+8#64) 8=true) (v16 : accessValid (dest+16#64) 8=true) :
    let hi:=masked raw sh.val
    let t:=b1b0c s
    Steps signImage s 7 7 t ∧ t.pc=(if j+1=g then 0x3fec#64 else 0x3ee8#64) ∧
    t.getReg .x17=BitVec.ofNat 64 (j+1) ∧ RegsPreserved [.x17,.x18] s t ∧
    ∀ x,t.getMem x=((s.setMem (dest+8#64) hi).setMem (dest+16#64) rem).getMem x :=by
  have high : ((s.getReg .x19 >>> ((s.getReg .x18).toNat%64)) <<< 15) >>> 15=masked raw sh.val :=by rw [read,offset,shiftR];rfl
  have next : s.getReg .x17+1#64=BitVec.ofNat 64 (j+1) :=by rw [ix,BitVec.ofNat_add]
  have nextTest : (s.getReg .x17+1#64==s.getReg .x6)=decide (j+1=g) :=by
    rw [next,stop];by_cases eq:j+1=g
    · simp [eq]
    · have diff : BitVec.ofNat 64 (j+1)≠BitVec.ofNat 64 g :=by
        intro h;have h':=congrArg BitVec.toNat h;change (j+1)%2^64=g%2^64 at h';omega
      simp [diff,eq]
  have safe : b1b0cSym.res.obligs s :=by
    simp [Result.obligs,b1b0cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,whereAt,v8,v16]
  refine ⟨b1b0c_steps s pc safe,?_,next,SymState.regsPreserved (by decide) s _,?_⟩
  · change (if s.getReg .x17+1#64==s.getReg .x6 then 0x3fec#64 else 0x3ee8#64)=_
    rw [nextTest];by_cases eq:j+1=g <;> simp [eq]
  · intro x
    change memEval s b1b0cSym.res.st.mem x=_
    simp only [b1b0cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,whereAt,r,high]
    by_cases h8 : x=dest+8#64 <;> by_cases h16 : x=dest+16#64 <;> simp [h8,h16,high]
#print axioms start
#print axioms middle
#print axioms finish
end ShrincsGolfCandidate.Caps2833.PacketCellSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketGather
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def code : List (BitVec 32) := [0x00831313#32,0x00736333#32,0x010e1e13#32,0x018e9e93#32,0x01de63b3#32,0x00736333#32]
theorem kg_code : CodeAt keygenImage 0x1a48#64 code := KG.Code.codeAt 658 _ (by decide) (by decide +kernel)
theorem sg_code : CodeAt signImage 0x3e08#64 code := Signer.Code.codeAt 2946 _ (by decide) (by decide +kernel)
shrincs_block joinBlock := symRun {} code 0x1000#64 7
theorem independent : allPcIndep code=true :=by decide +kernel

/-- The arithmetic result is exactly the concatenation of four consecutive bytes. -/
def word (c0 c1 c2 c3 : Word) : Word := ((c1 <<< 8) ||| c0) ||| ((c2 <<< 16) ||| (c3 <<< 24))

theorem run {image : Image} {B : Word} (hc : CodeAt image B code) (s : MachineState) (p : s.pc=B) :
  ∃ t,Steps image s 6 6 t ∧ t.pc=B+24#64 ∧ t.getReg .x6=word (s.getReg .x7) (s.getReg .x6) (s.getReg .x28) (s.getReg .x29) ∧
   RegsPreserved [.x6,.x7,.x28,.x29] s t ∧ ∀ x,t.getMem x=s.getMem x := by
  have y:=symRun_reloc joinBlock independent hc s p (by trivial)
  refine ⟨_,y,?_,rfl,?_,fun _=>rfl⟩
  · change 0x1018#64+(B-0x1000#64)=B+24#64;bv_omega
  · intro j hj;cases j <;> first | exact False.elim (hj (by decide)) | rfl

theorem packed (b0 b1 b2 b3 : BitVec 8) :
    (word (b0.zeroExtend 64) (b1.zeroExtend 64) (b2.zeroExtend 64) (b3.zeroExtend 64)).truncate 32 =
      b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_append]
  interval_cases i <;>
    simp [word,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.truncate_eq_setWidth,BitVec.getLsbD_of_ge]

#print axioms run
#print axioms packed
end ShrincsGolfCandidate.Caps2833.PacketJoin
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev regs : List Reg := [.x6,.x7,.x16,.x17,.x28,.x29]

structure Site (image : Image) (B : Word) : Prop where
  load : CodeAt image B PacketGather.code
  join : CodeAt image (B+16#64) PacketJoin.code
  store : CodeAt image (B+40#64) PacketFill.code

theorem kg : Site keygenImage 0x1a38#64 := ⟨PacketGather.keygen_at,PacketJoin.kg_code,PacketFill.kg_code⟩
theorem sg : Site signImage 0x3df8#64 := ⟨PacketGather.sign_at,PacketJoin.sg_code,PacketFill.sg_code⟩

def bytes (s : MachineState) (p : Word) : BitVec 32 :=
  s.getByte (p+3#64) ++ s.getByte (p+2#64) ++ s.getByte (p+1#64) ++ s.getByte p

/-- All 14 machine instructions that transfer one arbitrary high-plane limb.
    The branch selects the next limb or the digit-expansion loop. -/
theorem one {image : Image} {B : Word} (site : Site image B) (s : MachineState) (p d : Word)
    (pc : s.pc=B) (src : s.getReg .x16=p+3#64) (dest : s.getReg .x17=d)
    (v : ∀ i : Fin 4,accessValid (p+BitVec.ofNat 64 i.val) 1=true)
    (w : accessValid d 4=true) :
    ∃ t,Steps image s 14 14 t ∧ t.pc=(if d+4#64=s.getReg .x5 then B+56#64 else B) ∧
    t.getReg .x16=(p+4#64)+3#64 ∧ t.getReg .x17=d+4#64 ∧ RegsPreserved regs s t ∧
    ∀ a,t.getMem a=(s.setWord32 d (bytes s p)).getMem a := by
  obtain ⟨u,load,uc,r1,r0,r2,r3,uf,um⟩:=PacketGather.run site.load s p pc src v
  obtain ⟨z,join,zc,zword,zf,zm⟩:=PacketJoin.run site.join u uc
  have stable : RegsPreserved [.x6,.x7,.x28,.x29] s z := fun i h=>(zf i h).trans (uf i h)
  have sw : (z.getReg .x6).truncate 32=bytes s p := by
    rw [zword,r0,r1,r2,r3]
    unfold PacketGather.atByte
    rw [PacketJoin.packed];simp [bytes]
  have zc' : z.pc=B+40#64 := by rw [zc,BitVec.add_assoc];rfl
  obtain ⟨t,store,tc,d',p',tf,tm⟩:=PacketFill.commit site.store z zc' d ((stable .x17 (by decide)).trans dest) w
  refine ⟨t,(load.trans join).trans store,?_,?_,d',?_,?_⟩
  · rw [tc,PacketFill.endPc,stable .x5 (by decide)]
    split <;> bv_omega
  · rw [p',stable .x16 (by decide),src];bv_omega
  · exact stable.trans tf (by decide) (by decide)
  · intro a;rw [tm,sw]
    simp only [MachineState.setWord32,MachineState.getMem,MachineState.setMem]
    split <;> first | exact (zm _).trans (um _) | congr 1;exact (zm _).trans (um _)

#print axioms one
end ShrincsGolfCandidate.Caps2833.PacketHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- The order here is the physical ascending gather loop, before the first descending division. -/
def fillMem (s : MachineState) (p d : Word) : Nat → MachineState
| 0=>s
| n+1=>fillMem (s.setWord32 d (bytes s p)) (p+4#64) (d+4#64) n

theorem bytes_congr (s t : MachineState) (p : Word) (mem : ∀ a,t.getMem a=s.getMem a) :
    bytes t p=bytes s p :=by simp only [bytes,MachineState.getByte,mem]

theorem store_congr (s t : MachineState) (a : Word) (w : BitVec 32) (mem : ∀ a,t.getMem a=s.getMem a) :
  ∀ x,(t.setWord32 a w).getMem x=(s.setWord32 a w).getMem x :=by
  intro x;by_cases hx : x=alignToDword a
  · subst x;simp only [MachineState.setWord32,MachineState.getMem_setMem_eq,mem]
  · rw [getMem_setWord32_ne _ _ _ _ hx,getMem_setWord32_ne _ _ _ _ hx,mem]

theorem fill_congr (s t : MachineState) (p d : Word) (n : Nat) (mem : ∀ a,t.getMem a=s.getMem a) :
  ∀ x,(fillMem t p d n).getMem x=(fillMem s p d n).getMem x := by
  induction n generalizing s t p d with
  | zero=>exact mem
  | succ n ih=>
    rw [fillMem,fillMem,bytes_congr s t p mem]
    exact ih _ _ _ _ (store_congr _ _ _ _ mem)

theorem fill_run {image : Image} {B : Word} (site : Site image B) (n : Nat) (s : MachineState) (p d : Word)
    (pc : s.pc=if n=0 then B+56#64 else B) (pr : s.getReg .x16=p+3#64) (dr : s.getReg .x17=d)
    (stop : s.getReg .x5=addr d n) (aligned : d.toNat%4=0)
    (srcRange : p.toNat+4*n≤MEMORY_BYTES) (dstRange : d.toNat+4*n≤MEMORY_BYTES) :
    ∃ t,Steps image s (14*n) (14*n) t ∧ t.pc=B+56#64 ∧ RegsPreserved regs s t ∧
     ∀ a,t.getMem a=(fillMem s p d n).getMem a := by
  induction n generalizing s p d with
  | zero=>exact ⟨s,Steps.refl _,pc,RegsPreserved.refl regs s,fun _=>rfl⟩
  | succ n ih=>
    have hsrc : p.toNat+4*(n+1)≤16777216:=srcRange
    have hdst : d.toNat+4*(n+1)≤16777216:=dstRange
    have addr' : (addr d (n+1)).toNat=d.toNat+4*(n+1):=addr_nat _ _ (by omega)
    have natP : (p+4#64).toNat=p.toNat+4 :=by simp only [BitVec.toNat_add];change (p.toNat+4)%2^64=_;omega
    have natD : (d+4#64).toNat=d.toNat+4 :=by simp only [BitVec.toNat_add];change (d.toNat+4)%2^64=_;omega
    have va (k : Fin 4) : accessValid (p+BitVec.ofNat 64 k.val) 1=true :=by
      have kr:=k.isLt
      have ak : (p+BitVec.ofNat 64 k.val).toNat=p.toNat+k.val :=by simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
      exact accessValid_of_nat _ _ (by change _≤16777216;omega) (Nat.mod_one _)
    obtain ⟨u,first,whereTo,pr',dr',frame,mem⟩:=one site s p d pc pr dr va
      (accessValid_of_nat _ _ (by change _≤16777216;omega) aligned)
    have endEq : addr (d+4#64) n=addr d (n+1) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_nat _ _ (by omega),addr',natD];omega
    have test : d+4#64=s.getReg .x5 ↔ n=0 := by
      rw [stop];constructor
      · intro e;have j:=congrArg BitVec.toNat e;rw [natD,addr'] at j;omega
      · rintro rfl;rfl
    have next : u.pc=(if n=0 then B+56#64 else B) :=by rw [whereTo];simp only [test]
    obtain ⟨t,run,final,fr,keep⟩:=ih u (p+4#64) (d+4#64) next pr' dr'
      ((frame .x5 (by decide)).trans (stop.trans endEq.symm)) (by rw [natD];omega)
      (by change _≤16777216;omega) (by change _≤16777216;omega)
    refine ⟨t,(first.trans run).of_eq (by omega) (by omega),final,fun i h=>(fr i h).trans (frame i h),?_⟩
    intro x;rw [keep];exact fill_congr _ u _ _ _ mem x

#print axioms fill_run
end ShrincsGolfCandidate.Caps2833.PacketHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 440000

theorem byte_below (s : MachineState) (p d : Word) (v : BitVec 32) (below : p.toNat+8≤d.toNat) :
    (s.setWord32 d v).getByte p=s.getByte p :=by
  unfold MachineState.getByte
  rw [getMem_setWord32_ne]
  intro e
  have a:=alignToDword_add_byteOffset p
  have b:=alignToDword_add_byteOffset d
  have c:=ShrincsGolfCandidate.F5_2871.Machine.Base.byteOffset_lt_8 d
  have f:=congrArg BitVec.toNat e;omega

theorem bytes_below (s : MachineState) (p d : Word) (v : BitVec 32) (below : p.toNat+12≤d.toNat) :
    bytes (s.setWord32 d v) p=bytes s p :=by
  have r:=d.isLt
  have h (k : Fin 4) : (p+BitVec.ofNat 64 k.val).toNat+8≤d.toNat :=by
    have :=k.isLt;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  unfold bytes
  rw [byte_below s (p+3#64) d v (h 3),byte_below s (p+2#64) d v (h 2),byte_below s (p+1#64) d v (h 1),byte_below s p d v (by omega)]

theorem addr_succ (p : Word) (i : Nat) : addr p (i+1)=addr (p+4#64) i :=by
  unfold addr
  rw [show 4*(i+1)=4+4*i by omega,BitVec.ofNat_add,←BitVec.add_assoc]

/-- Fills above an aligned address preserve its already written 32-bit limb. -/
theorem fill_above (s : MachineState) (p d a : Word) (n : Nat) (al : a.toNat%4=0) (dl : d.toNat%4=0)
    (lt : a.toNat<d.toNat) (room : d.toNat+4*n<2^64) :
    (fillMem s p d n).getWord32 a=s.getWord32 a :=by
  induction n generalizing s d p with
  | zero=>rfl
  | succ n ih=>
    have h : (d+4#64).toNat=d.toNat+4 :=by
      simp only [BitVec.toNat_add];change (d.toNat+4)%2^64=_;omega
    rw [fillMem,ih _ _ _ (by omega) (by omega) (by omega)]
    exact getWord32_setWord32_ne s d a _ dl al (fun e=>by have t:=congrArg BitVec.toNat e;omega)

/-- Each physically written destination is exactly the original four input bytes. -/
theorem read_filled (s : MachineState) (p d : Word) (n i : Nat) (inside : i<n) (dl : d.toNat%4=0)
    (below : p.toNat+4*n+8≤d.toNat) (room : d.toNat+4*n<2^64) :
    (fillMem s p d n).getWord32 (addr d i)=bytes s (addr p i) :=by
  induction n generalizing s p d i with
  | zero=>omega
  | succ n ih=>
    have dp : (d+4#64).toNat=d.toNat+4 :=by simp only [BitVec.toNat_add];change (d.toNat+4)%2^64=_;omega
    have pp : (p+4#64).toNat=p.toNat+4 :=by simp only [BitVec.toNat_add];change (p.toNat+4)%2^64=_;omega
    rw [fillMem]
    cases i with
    | zero=>
      have a0 : addr d 0=d :=BitVec.add_zero _
      have p0 : addr p 0=p :=BitVec.add_zero _
      rw [a0,p0,fill_above _ _ _ _ _ dl (by omega) (by omega) (by omega)]
      exact getWord32_setWord32_eq ..
    | succ i=>
      rw [addr_succ,addr_succ p,ih _ _ _ _ (by omega) (by omega) (by omega) (by omega),bytes_below]
      have h:=addr_nat (p+4#64) i (by omega);omega

/-- A descending stack read of all the stored limbs recovers a known chronological plane. -/
theorem reads_plane (s : MachineState) (base : Word) (n raw : Nat)
    (rep : ∀ i<n,(s.getWord32 (addr base (i+1))).toNat=raw/PacketModel.limbBase^i%PacketModel.limbBase) :
  reads s base n=PacketPlane.digits raw n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [reads,PacketPlane.digits,rep n (by omega),ih (fun i hi=>rep i (by omega))]

#print axioms read_filled
#print axioms reads_plane
end ShrincsGolfCandidate.Caps2833.PacketHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open PacketMemory PacketModel PacketPlane PacketContract
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem snoc (s : MachineState) (p : Word) (n : Nat) :
    words s p (n+1)=words s p n++[s.getWord32 (addr p n)] :=by
  induction n generalizing p with
  | zero=>simp [words,addr]
  | succ n ih=>
    change s.getWord32 p::words s (p+4#64) (n+1)=s.getWord32 p::(words s (p+4#64) n++[s.getWord32 (addr p (n+1))])
    rw [ih,PacketHigh.addr_succ]

def reverseDigits (xs : List (BitVec 32)) : List Nat := (xs.map BitVec.toNat).reverse

theorem stack (s : MachineState) (base : Word) (n : Nat) :
    reverseDigits (words s (base+4#64) n)=reads s base n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold reverseDigits at ih ⊢
    rw [snoc,List.map_append,List.reverse_append,ih,reads,PacketHigh.addr_succ]
    rfl

theorem reference (s : MachineState) (p : Word) (g n : Nat)
    (loaded : ThresholdAt s p g) (room : n≤PacketAlgorithm.boundWidth g) :
    reverseDigits (words s p n)=digits (limit g) n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold reverseDigits at ih ⊢
    rw [snoc,List.map_append,List.reverse_append,ih (by omega),digits]
    change (s.getWord32 (addr p n)).toNat::_=_::_
    rw [addr,loaded n (by omega)]
    rfl

private theorem map_inj (xs ys : List (BitVec 32)) (h : xs.map BitVec.toNat=ys.map BitVec.toNat) : xs=ys :=by
  induction xs generalizing ys with
  | nil=>cases ys with | nil=>rfl | cons y ys=>cases h
  | cons x xs ih=>
    cases ys with
    | nil=>cases h
    | cons y ys=>
      obtain ⟨eq,rest⟩:=List.cons.inj h
      rw [BitVec.eq_of_toNat_eq eq,ih ys rest]

theorem data_eq (s : MachineState) (base ptr : Word) (g n : Nat) (loaded : ThresholdAt s ptr g)
    (width : n=PacketAlgorithm.boundWidth g) :
  words s (base+4#64) n=words s ptr n ↔ reads s base n=PacketAlgorithm.table g :=by
  subst n
  have act:=stack s base (PacketAlgorithm.boundWidth g)
  have rhs:=reference s ptr g (PacketAlgorithm.boundWidth g) loaded (by omega)
  constructor
  · intro eq;exact act.symm.trans ((congrArg reverseDigits eq).trans rhs)
  · intro eq
    have same := act.trans (eq.trans rhs.symm)
    have restore:=congrArg List.reverse same
    simp only [reverseDigits,List.reverse_reverse] at restore
    exact map_inj _ _ restore
#print axioms data_eq
end ShrincsGolfCandidate.Caps2833.PacketCompare
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel
set_option autoImplicit false
set_option maxHeartbeats 320000

/-- The actual high-plane byte-gather loop establishes the exact initial limb array used by the mathematical decoder. -/
theorem plane_run {image : Image} {B : Word} (site : Site image B) (s : MachineState) (p base : Word) (g : Nat)
    (ans : Nat→BitVec 256) (ok : g=512 ∨ g=44 ∨ g=296) (pc : s.pc=B)
    (start : s.getReg .x16=p+3#64) (dest : s.getReg .x17=base+4#64)
    (stop : s.getReg .x5=addr (base+4#64) (8*highWords g))
    (align : base.toNat%4=0) (room : base.toNat+4+4*(8*highWords g)≤MEMORY_BYTES)
    (apart : p.toNat+4*(8*highWords g)+8≤base.toNat+4)
    (rep : ∀ i<8*highWords g,(bytes s (addr p i)).toNat=plane ans (lowWords g) (highWords g)/limbBase^i%limbBase) :
  ∃ t,Steps image s (14*(8*highWords g)) (14*(8*highWords g)) t ∧ t.pc=B+56#64 ∧ RegsPreserved regs s t ∧
      reads t base (8*highWords g)=PacketAlgorithm.input ans g ∧
      ∀ a,t.getMem a=(fillMem s p (base+4#64) (8*highWords g)).getMem a :=by
  let n:=8*highWords g
  have pos : n≠0 :=by rcases ok with rfl|rfl|rfl <;> decide
  have size : base.toNat+4+4*n≤16777216:=room
  have sep : p.toNat+4*n+8≤base.toNat+4:=apart
  have d : (base+4#64).toNat=base.toNat+4 :=by simp only [BitVec.toNat_add];change (base.toNat+4)%2^64=_;omega
  have al : (base+4#64).toNat%4=0 :=by omega
  obtain ⟨t,run,final,fr,keep⟩:=fill_run site n s p (base+4#64) (by rwa [if_neg pos]) start dest stop al
    (by change _≤16777216;omega) (by change _≤16777216;omega)
  refine ⟨t,run,final,fr,reads_plane t base n _ ?_,keep⟩
  intro i hi
  have get : t.getWord32 (addr base (i+1))=(fillMem s p (base+4#64) n).getWord32 (addr base (i+1)) :=by simp only [MachineState.getWord32,keep]
  rw [get,addr_succ,read_filled s p _ n i hi al (by omega) (by omega),rep i hi]

#print axioms plane_run
end ShrincsGolfCandidate.Caps2833.PacketHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketContract
set_option autoImplicit false
set_option maxHeartbeats 320000

structure Config where
  group : Nat
  answers : Nat→BitVec 256
  input : Word
  output : Word
  frame : Word
  threshold : Word
  entry : Word
  finish : Word

def active (c : Config) (j : Nat) : List Nat :=
    PacketLongDiv.remain (PacketAlgorithm.input c.answers c.group) j

def Place (c : Config) (j : Nat) (k : Fin 3) : Word := slot c.output j k.val

structure Live (c : Config) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc=if j=c.group then c.finish else c.entry
  idx : s.getReg .x17=BitVec.ofNat 64 j
  count : s.getReg .x15=BitVec.ofNat 64 (active c j).length
  array : reads s (c.frame+12#64) (active c j).length=active c j
  base : s.getReg .x7=c.frame+12#64
  raw : s.getReg .x10=c.input
  cohort : s.getReg .x11=BitVec.ofNat 64 c.group
  buffer : s.getReg .x12=c.output
  table : s.getReg .x13=c.threshold
  refcount : s.getReg .x14=BitVec.ofNat 64 (PacketAlgorithm.boundWidth c.group)
  stop : s.getReg .x6=BitVec.ofNat 64 c.group
  tag : s.getReg .x16=BitVec.ofNat 64 (c.group*2^32)
  ptr : s.getReg .x5=c.input+8#64
  stack : s.getReg .x2=c.frame
  multiplier : s.getReg .x30=BitVec.ofNat 64 magic
  negative : s.getReg .x8=BitVec.ofInt 64 (-36079)
  width : s.getReg .x28=113#64
  byteTest : s.getReg .x29=72#64
  stride : s.getReg .x31=24#64

def Outputs (c : Config) (n : Nat) (s : MachineState) : Prop :=
  ∀ j<n,∀ k : Fin 3,s.getMem (Place c j k)=PacketFields.data c.group c.answers j k.val

abbrev temp : List Reg := [.x9,.x15,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25]

def External (c : Config) (x : Word) : Prop :=
  away x c.output.toNat (24*c.group) ∧ away x (c.frame.toNat+16) 1024

structure Invariant (c : Config) (j : Nat) (s : MachineState) extends Live c j s where
  written : Outputs c j s
  tape : TapeAt s c.input c.group c.answers
  tableData : ThresholdAt s c.threshold c.group

def Iteration (image : Image) (c : Config) : Prop :=
  ∀ (j : Nat) (s : MachineState), j<c.group→Invariant c j s→
    ∃ k cy t,Steps image s k cy t ∧ k≤4800 ∧ cy≤6400 ∧ Invariant c (j+1) t ∧
        RegsPreserved temp s t ∧ ∀ x,External c x→t.getMem x=s.getMem x

theorem portion {image : Image} {c : Config} (one : Iteration image c)
    (j n : Nat) (bound : j+n≤c.group) (s : MachineState) (start : Invariant c j s) :
    ∃ k cy t,Steps image s k cy t ∧ k≤4800*n ∧ cy≤6400*n ∧ Invariant c (j+n) t ∧
        RegsPreserved temp s t ∧ ∀ x,External c x→t.getMem x=s.getMem x :=by
  induction n generalizing s j with
  | zero=>exact ⟨0,0,s,Steps.refl _,le_rfl,le_rfl,start,RegsPreserved.refl _ _,fun _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨k0,c0,u,first,ks,cs,more,rf,mem⟩:=one j s (by omega) start
    obtain ⟨k1,c1,t,rest,ks',cs',last,rg,mt⟩:=ih (j+1) (by omega) u more
    rw [show j+1+n=j+(n+1) by omega] at last
    exact ⟨_,_,t,first.trans rest,by omega,by omega,last,fun i h=>(rg i h).trans (rf i h),
       fun x h=>(mt x h).trans (mem x h)⟩

theorem all {image : Image} (c : Config) (one : Iteration image c)
    (size : c.group≤512) (s : MachineState) (start : Invariant c 0 s) :
    ∃ k cy t,Steps image s k cy t ∧ k≤2457600 ∧ cy≤3276800 ∧ Invariant c c.group t ∧
        RegsPreserved temp s t ∧ ∀ x,External c x→t.getMem x=s.getMem x :=by
  obtain ⟨k,cy,t,run,bk,bcy,out,regs,mem⟩:=portion one 0 c.group (by omega) s start
  exact ⟨k,cy,t,run,by omega,by omega,by simpa only [Nat.zero_add] using out,regs,mem⟩
#print axioms all
end ShrincsGolfCandidate.Caps2833.PacketLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketLowEight
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketGather
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def code : List (BitVec 32) := [0x001ac903#32, 0x000acb03#32, 0x002acb83#32, 0x003acc03#32, 0x00891913#32, 0x01696933#32, 0x010b9b93#32, 0x018c1c13#32, 0x004acb03#32, 0x005acc83#32, 0x017c6bb3#32, 0x012bebb3#32, 0x020b1b13#32, 0x028c9c93#32, 0x006acc03#32, 0x016ceb33#32, 0x0079f913#32, 0x007aca83#32, 0x030c1c13#32, 0x016c6b33#32, 0x017b6b33#32, 0x038a9a93#32, 0x016aeab3#32]
theorem keygen_at : CodeAt keygenImage 0x1ba8#64 code := KG.Code.codeAt 746 code (by decide) (by decide +kernel)
theorem sign_at : CodeAt signImage 0x3f68#64 code := Signer.Code.codeAt 3034 code (by decide) (by decide +kernel)

def packed (b : Nat→Word) : Word := ((b 7 <<< 56) ||| (((b 6 <<< 48) ||| ((b 5 <<< 40) ||| (b 4 <<< 32))) ||| (((b 3 <<< 24) ||| (b 2 <<< 16)) ||| ((b 1 <<< 8) ||| b 0))))
private theorem alu (s : MachineState) (i : Instruction) (rd : Reg) (op : BinOp) (a b : Src) (u v z pc : Word)
    (hc : classify i = some (.alu rd op a b)) (ha : a.eval s = u) (hb : b.eval s = v)
    (hv : op.eval u v = z) (hp : s.pc+4=pc) : ordinaryStep s i=some ((s.setReg rd z).setPC pc) :=by
  rw [classify_sound hc]; simp only [Micro.exec,ha,hb,hv,hp]
private theorem load (s : MachineState) (i : Instruction) (rd rs : Reg) (disp addr pc answer : Word)
    (hc : classify i=some (.load .bu rd rs disp)) (hr : s.getReg rs+disp=addr)
    (hv : accessValid addr 1=true) (hw : (s.getByte addr).zeroExtend 64=answer) (hp : s.pc+4=pc) :
  ordinaryStep s i=some ((s.setReg rd answer).setPC pc) :=by
  rw [classify_sound hc];simp only [Micro.exec,hr,LoadKind.width,hv,if_true,LoadKind.read,hp,hw]

/-- The nonaligned, little-endian raw input window is read byte-for-byte from original memory. -/
theorem run {image : Image} {B : Word} (hc : CodeAt image B code) (s : MachineState) (p : Word)
    (hp : s.pc=B) (ptr : s.getReg .x21=p) (valid : ∀ j : Fin 8,accessValid (p+BitVec.ofNat 64 j.val) 1=true) :
  ∃ t,Steps image s 23 23 t ∧ t.pc=B+92#64 ∧ t.getReg .x21=packed (atByte s p) ∧
      t.getReg .x18=(s.getReg .x19 &&& 7#64) ∧ RegsPreserved [.x18, .x21, .x22, .x23, .x24, .x25] s t ∧ ∀ a,t.getMem a=s.getMem a :=by
  let v0 : Word := atByte s p 1
  let s1:=(s.setReg .x18 v0).setPC (B+4#64)
  have h0 : Steps image s 1 1 s1 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s=some (.base (.LBU .x18 .x21 1#12)) :=
      (CodeAt.fetch_at hc 0 0x001ac903#32 rfl s (by simpa using hp)).trans rfl
    have pc : s.pc+4=B+4#64 :=by rw [hp];rfl
    exact (Steps.step fetch (load s _ .x18 .x21 1#64 (p+1#64) _ _ rfl (show s.getReg .x21+1#64=p+1#64 by change s.getReg .x21+1#64=_;rw [ptr]) (valid 1) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v1 : Word := atByte s p 0
  let s2:=(s1.setReg .x22 v1).setPC (B+8#64)
  have h1 : Steps image s1 1 1 s2 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s1=some (.base (.LBU .x22 .x21 0#12)) :=
      (CodeAt.fetch_at hc 1 0x000acb03#32 rfl s1 (by rfl)).trans rfl
    have pc : s1.pc+4=B+8#64 :=by change (B+4#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s1 _ .x22 .x21 0#64 (p+0#64) _ _ rfl (show s1.getReg .x21+0#64=p+0#64 by change s.getReg .x21+0#64=_;rw [ptr]) (valid 0) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v2 : Word := atByte s p 2
  let s3:=(s2.setReg .x23 v2).setPC (B+12#64)
  have h2 : Steps image s2 1 1 s3 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s2=some (.base (.LBU .x23 .x21 2#12)) :=
      (CodeAt.fetch_at hc 2 0x002acb83#32 rfl s2 (by rfl)).trans rfl
    have pc : s2.pc+4=B+12#64 :=by change (B+8#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s2 _ .x23 .x21 2#64 (p+2#64) _ _ rfl (show s2.getReg .x21+2#64=p+2#64 by change s.getReg .x21+2#64=_;rw [ptr]) (valid 2) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v3 : Word := atByte s p 3
  let s4:=(s3.setReg .x24 v3).setPC (B+16#64)
  have h3 : Steps image s3 1 1 s4 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s3=some (.base (.LBU .x24 .x21 3#12)) :=
      (CodeAt.fetch_at hc 3 0x003acc03#32 rfl s3 (by rfl)).trans rfl
    have pc : s3.pc+4=B+16#64 :=by change (B+12#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s3 _ .x24 .x21 3#64 (p+3#64) _ _ rfl (show s3.getReg .x21+3#64=p+3#64 by change s.getReg .x21+3#64=_;rw [ptr]) (valid 3) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v4 : Word := v0 <<< 8
  let s5:=(s4.setReg .x18 v4).setPC (B+20#64)
  have h4 : Steps image s4 1 1 s5 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s4=some (.base (.SLLI .x18 .x18 8#6)) :=
      (CodeAt.fetch_at hc 4 0x00891913#32 rfl s4 (by rfl)).trans rfl
    have pc : s4.pc+4=B+20#64 :=by change (B+16#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s4 _ .x18 .sll (.reg .x18) (.imm 8) v0 8 v4 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v5 : Word := v4 ||| v1
  let s6:=(s5.setReg .x18 v5).setPC (B+24#64)
  have h5 : Steps image s5 1 1 s6 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s5=some (.base (.OR .x18 .x18 .x22)) :=
      (CodeAt.fetch_at hc 5 0x01696933#32 rfl s5 (by rfl)).trans rfl
    have pc : s5.pc+4=B+24#64 :=by change (B+20#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s5 _ .x18 .or (.reg .x18) (.reg .x22) v4 v1 v5 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v6 : Word := v2 <<< 16
  let s7:=(s6.setReg .x23 v6).setPC (B+28#64)
  have h6 : Steps image s6 1 1 s7 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s6=some (.base (.SLLI .x23 .x23 16#6)) :=
      (CodeAt.fetch_at hc 6 0x010b9b93#32 rfl s6 (by rfl)).trans rfl
    have pc : s6.pc+4=B+28#64 :=by change (B+24#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s6 _ .x23 .sll (.reg .x23) (.imm 16) v2 16 v6 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v7 : Word := v3 <<< 24
  let s8:=(s7.setReg .x24 v7).setPC (B+32#64)
  have h7 : Steps image s7 1 1 s8 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s7=some (.base (.SLLI .x24 .x24 24#6)) :=
      (CodeAt.fetch_at hc 7 0x018c1c13#32 rfl s7 (by rfl)).trans rfl
    have pc : s7.pc+4=B+32#64 :=by change (B+28#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s7 _ .x24 .sll (.reg .x24) (.imm 24) v3 24 v7 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v8 : Word := atByte s p 4
  let s9:=(s8.setReg .x22 v8).setPC (B+36#64)
  have h8 : Steps image s8 1 1 s9 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s8=some (.base (.LBU .x22 .x21 4#12)) :=
      (CodeAt.fetch_at hc 8 0x004acb03#32 rfl s8 (by rfl)).trans rfl
    have pc : s8.pc+4=B+36#64 :=by change (B+32#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s8 _ .x22 .x21 4#64 (p+4#64) _ _ rfl (show s8.getReg .x21+4#64=p+4#64 by change s.getReg .x21+4#64=_;rw [ptr]) (valid 4) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v9 : Word := atByte s p 5
  let s10:=(s9.setReg .x25 v9).setPC (B+40#64)
  have h9 : Steps image s9 1 1 s10 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s9=some (.base (.LBU .x25 .x21 5#12)) :=
      (CodeAt.fetch_at hc 9 0x005acc83#32 rfl s9 (by rfl)).trans rfl
    have pc : s9.pc+4=B+40#64 :=by change (B+36#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s9 _ .x25 .x21 5#64 (p+5#64) _ _ rfl (show s9.getReg .x21+5#64=p+5#64 by change s.getReg .x21+5#64=_;rw [ptr]) (valid 5) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v10 : Word := v7 ||| v6
  let s11:=(s10.setReg .x23 v10).setPC (B+44#64)
  have h10 : Steps image s10 1 1 s11 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s10=some (.base (.OR .x23 .x24 .x23)) :=
      (CodeAt.fetch_at hc 10 0x017c6bb3#32 rfl s10 (by rfl)).trans rfl
    have pc : s10.pc+4=B+44#64 :=by change (B+40#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s10 _ .x23 .or (.reg .x24) (.reg .x23) v7 v6 v10 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v11 : Word := v10 ||| v5
  let s12:=(s11.setReg .x23 v11).setPC (B+48#64)
  have h11 : Steps image s11 1 1 s12 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s11=some (.base (.OR .x23 .x23 .x18)) :=
      (CodeAt.fetch_at hc 11 0x012bebb3#32 rfl s11 (by rfl)).trans rfl
    have pc : s11.pc+4=B+48#64 :=by change (B+44#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s11 _ .x23 .or (.reg .x23) (.reg .x18) v10 v5 v11 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v12 : Word := v8 <<< 32
  let s13:=(s12.setReg .x22 v12).setPC (B+52#64)
  have h12 : Steps image s12 1 1 s13 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s12=some (.base (.SLLI .x22 .x22 32#6)) :=
      (CodeAt.fetch_at hc 12 0x020b1b13#32 rfl s12 (by rfl)).trans rfl
    have pc : s12.pc+4=B+52#64 :=by change (B+48#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s12 _ .x22 .sll (.reg .x22) (.imm 32) v8 32 v12 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v13 : Word := v9 <<< 40
  let s14:=(s13.setReg .x25 v13).setPC (B+56#64)
  have h13 : Steps image s13 1 1 s14 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s13=some (.base (.SLLI .x25 .x25 40#6)) :=
      (CodeAt.fetch_at hc 13 0x028c9c93#32 rfl s13 (by rfl)).trans rfl
    have pc : s13.pc+4=B+56#64 :=by change (B+52#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s13 _ .x25 .sll (.reg .x25) (.imm 40) v9 40 v13 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v14 : Word := atByte s p 6
  let s15:=(s14.setReg .x24 v14).setPC (B+60#64)
  have h14 : Steps image s14 1 1 s15 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s14=some (.base (.LBU .x24 .x21 6#12)) :=
      (CodeAt.fetch_at hc 14 0x006acc03#32 rfl s14 (by rfl)).trans rfl
    have pc : s14.pc+4=B+60#64 :=by change (B+56#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s14 _ .x24 .x21 6#64 (p+6#64) _ _ rfl (show s14.getReg .x21+6#64=p+6#64 by change s.getReg .x21+6#64=_;rw [ptr]) (valid 6) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v15 : Word := v13 ||| v12
  let s16:=(s15.setReg .x22 v15).setPC (B+64#64)
  have h15 : Steps image s15 1 1 s16 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s15=some (.base (.OR .x22 .x25 .x22)) :=
      (CodeAt.fetch_at hc 15 0x016ceb33#32 rfl s15 (by rfl)).trans rfl
    have pc : s15.pc+4=B+64#64 :=by change (B+60#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s15 _ .x22 .or (.reg .x25) (.reg .x22) v13 v12 v15 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v16 : Word := (s.getReg .x19) &&& 7
  let s17:=(s16.setReg .x18 v16).setPC (B+68#64)
  have h16 : Steps image s16 1 1 s17 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s16=some (.base (.ANDI .x18 .x19 7#12)) :=
      (CodeAt.fetch_at hc 16 0x0079f913#32 rfl s16 (by rfl)).trans rfl
    have pc : s16.pc+4=B+68#64 :=by change (B+64#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s16 _ .x18 .and (.reg .x19) (.imm 7) (s.getReg .x19) 7 v16 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v17 : Word := atByte s p 7
  let s18:=(s17.setReg .x21 v17).setPC (B+72#64)
  have h17 : Steps image s17 1 1 s18 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s17=some (.base (.LBU .x21 .x21 7#12)) :=
      (CodeAt.fetch_at hc 17 0x007aca83#32 rfl s17 (by rfl)).trans rfl
    have pc : s17.pc+4=B+72#64 :=by change (B+68#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (load s17 _ .x21 .x21 7#64 (p+7#64) _ _ rfl (show s17.getReg .x21+7#64=p+7#64 by change s.getReg .x21+7#64=_;rw [ptr]) (valid 7) rfl pc) (.refl _)).of_eq rfl (by decide)
  let v18 : Word := v14 <<< 48
  let s19:=(s18.setReg .x24 v18).setPC (B+76#64)
  have h18 : Steps image s18 1 1 s19 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s18=some (.base (.SLLI .x24 .x24 48#6)) :=
      (CodeAt.fetch_at hc 18 0x030c1c13#32 rfl s18 (by rfl)).trans rfl
    have pc : s18.pc+4=B+76#64 :=by change (B+72#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s18 _ .x24 .sll (.reg .x24) (.imm 48) v14 48 v18 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v19 : Word := v18 ||| v15
  let s20:=(s19.setReg .x22 v19).setPC (B+80#64)
  have h19 : Steps image s19 1 1 s20 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s19=some (.base (.OR .x22 .x24 .x22)) :=
      (CodeAt.fetch_at hc 19 0x016c6b33#32 rfl s19 (by rfl)).trans rfl
    have pc : s19.pc+4=B+80#64 :=by change (B+76#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s19 _ .x22 .or (.reg .x24) (.reg .x22) v18 v15 v19 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v20 : Word := v19 ||| v11
  let s21:=(s20.setReg .x22 v20).setPC (B+84#64)
  have h20 : Steps image s20 1 1 s21 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s20=some (.base (.OR .x22 .x22 .x23)) :=
      (CodeAt.fetch_at hc 20 0x017b6b33#32 rfl s20 (by rfl)).trans rfl
    have pc : s20.pc+4=B+84#64 :=by change (B+80#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s20 _ .x22 .or (.reg .x22) (.reg .x23) v19 v11 v20 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v21 : Word := v17 <<< 56
  let s22:=(s21.setReg .x21 v21).setPC (B+88#64)
  have h21 : Steps image s21 1 1 s22 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s21=some (.base (.SLLI .x21 .x21 56#6)) :=
      (CodeAt.fetch_at hc 21 0x038a9a93#32 rfl s21 (by rfl)).trans rfl
    have pc : s21.pc+4=B+88#64 :=by change (B+84#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s21 _ .x21 .sll (.reg .x21) (.imm 56) v17 56 v21 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  let v22 : Word := v21 ||| v20
  let s23:=(s22.setReg .x21 v22).setPC (B+92#64)
  have h22 : Steps image s22 1 1 s23 :=by
    have fetch : ShrincsGolf.Riscv.fetch image s22=some (.base (.OR .x21 .x21 .x22)) :=
      (CodeAt.fetch_at hc 22 0x016aeab3#32 rfl s22 (by rfl)).trans rfl
    have pc : s22.pc+4=B+92#64 :=by change (B+88#64)+4#64=_;rw [BitVec.add_assoc];rfl
    exact (Steps.step fetch (alu s22 _ .x21 .or (.reg .x21) (.reg .x22) v21 v20 v22 _ rfl rfl rfl rfl pc) (.refl _)).of_eq rfl (by decide)
  exact ⟨s23,((((((((((((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17).trans h18).trans h19).trans h20).trans h21).trans h22),rfl,rfl,rfl,fun r hr=>by cases r <;> first | exact False.elim (hr (by decide)) | rfl,fun _=>rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketLowEight
end
