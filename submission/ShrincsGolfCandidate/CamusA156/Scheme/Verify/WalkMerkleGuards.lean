-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2100000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def part (x off : Nat):=word (x / 2^off)
theorem part_nat (x off : Nat) : (part x off).toNat=(x / 2^off) % 2^64:=by
 rw [part,word,BitVec.toNat_ofNat]
theorem join_two (x j : Nat) (hj : j≤64) :
  (word x >>> j) ||| (word (x/2^64) <<< (64-j))=word (x / 2^j):=by
 have e : 2^64=(2:Nat)^j * 2^(64-j):=by rw [← Nat.pow_add,Nat.add_sub_of_le hj]
 have u : 2^64=(2:Nat)^(64-j) * 2^j:=by rw [← Nat.pow_add,Nat.sub_add_cancel hj]
 have lo : x%2^64 / 2^j=x/2^j % 2^(64-j):=by
  rw [e,Nat.mod_mul_right_div_self]
 have hi : (x/2^64%2^64)*2^(64-j)%2^64=(x/2^j/2^(64-j)%2^j)*2^(64-j):=by
  rw [Nat.div_div_eq_div_mul,← e]
  conv=>lhs;rhs;rw [u]
  rw [Nat.mul_comm,Nat.mul_mod_mul_left,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj),Nat.mul_comm]
 apply BitVec.eq_of_toNat_eq
 simp only [BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
  Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
 rw [lo,hi,glue (64-j) (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
 conv=>rhs;rhs;rw [u]
 exact Nat.mod_mul.symm
theorem slice_two (x off : Nat) :
   let i:=off / 64
   let j:=off % 64
   (part x (64*i) >>> j) ||| (part x (64*(i+1)) <<< (64-j))=part x off:=by
 dsimp only [part]
 rw [Nat.mul_succ,Nat.pow_add,← Nat.div_div_eq_div_mul,join_two _ _ (by omega),
   Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.div_add_mod]
theorem slice_aligned (x off : Nat) (zero : off%64=0) :
  part x (64*(off/64))=part x off:=by
 rw [show 64*(off/64)=off by omega]
theorem trunc_shift (v j : Nat) (hj : j≤64) :
  (word v <<< j).toNat=(v % 2^(64-j)) * 2^j:=by
 rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
 conv=>lhs;rhs;rw [show (2:Nat)^64=2^j*2^(64-j) by rw [← Nat.pow_add,Nat.add_sub_of_le hj]]
 rw [Nat.mul_comm,Nat.mul_mod_mul_left,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),Nat.mul_comm]
theorem low_mask_n (x : Word) (j : Nat) (hj : j<64) :
  (x &&& ~~~(0xffffffffffffffff#64 <<< j)).toNat=x.toNat % 2^j:=by
 have u : (~~~(0xffffffffffffffff#64 <<< j)).toNat=2^j-1:=by
  have p : (2:Nat)^j < 2^64:=Nat.pow_lt_pow_right (by decide) hj
  rw [BitVec.toNat_not,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   show (0xffffffffffffffff#64).toNat=2^64-1 by decide,Nat.sub_mul,Nat.one_mul]
  have v : (2^64*2^j-2^j)%2^64=2^64-2^j:=by
   rw [show 2^64*2^j-2^j=2^64-2^j + 2^64*(2^j-1) by
    rw [Nat.mul_sub,Nat.mul_one];have:=Nat.pow_pos (n:=j) (by decide : 0<2);omega]
   rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have:=Nat.pow_pos (n:=j) (by decide : 0<2);omega)]
  rw [v];have:=Nat.pow_pos (n:=j) (by decide : 0<2);omega
 rw [BitVec.toNat_and,u,Nat.and_two_pow_sub_one_eq_mod]
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Merkle
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
open A156.VerifyWalk.Owner
theorem table_all : ∀ a b : Route156.Flag,∀ j : Fin 36,
  let loc:=atWidth a b j.val
  (extractByte (bytesToWordLE ((verifyImage.data.drop (8*(loc/8))).take 8)) (loc%8)).toNat =
   Route156.matched a b j.val:=by
 decide +kernel
theorem route_offsets : ∀ a b : Route156.Flag,∀ j : Fin 36,4 ≤ j.val→
  let u:=off a b j.val
  let m:=Route156.matched a b j.val
  450 ≤ u∧u ≤ 4020∧u+(64-m) ≤ 4076:=by
 decide +kernel
end A156.VerifyWalk.Merkle
end
section
namespace A156.VerifyWalk.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def body (b hi v x : Nat):=2^b * (2^(120-b)*hi + v%2^(120-b)) + x%2^b
theorem body_div (b hi v x : Nat) :
  body b hi v x / 2^b=2^(120-b)*hi + v%2^(120-b):=by
 have p : 0 < (2:Nat)^b:=Nat.pow_pos (by decide)
 rw [body,Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (Nat.mod_lt _ p),Nat.zero_add]
theorem body_low (b hi v x : Nat) (hb : b<64) :
  body b hi v x % 2^64=x%2^b + 2^b*(v%2^(64-b)):=by
 have u : body b hi v x % 2^b=x%2^b:=by
  rw [body,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_mod]
 have e : 2^64=(2:Nat)^b*2^(64-b):=by rw [← Nat.pow_add];congr 1;omega
 have f : (2:Nat)^(64-b) ∣ 2^(120-b):=Nat.pow_dvd_pow 2 (by omega)
 rw [e,Nat.mod_mul,u,body_div,Nat.add_comm (2^(120-b)*hi),
  Nat.add_mod,Nat.mod_mod_of_dvd _ f,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left f hi),
  Nat.add_zero,Nat.mod_mod]
theorem body_high (b hi v x : Nat) (hb : b<64) :
  body b hi v x / 2^64=2^56*hi + v/2^(64-b)%2^56:=by
 have e : 2^64=(2:Nat)^b*2^(64-b):=by rw [← Nat.pow_add];congr 1;omega
 have f : 2^(120-b)=(2:Nat)^(64-b)*2^56:=by rw [← Nat.pow_add];congr 1;omega
 have p : 0 < (2:Nat)^(64-b):=Nat.pow_pos (by decide)
 rw [e,← Nat.div_div_eq_div_mul,body_div,f,Nat.mul_assoc,Nat.add_comm,
  Nat.add_mul_div_left _ _ p,Nat.mod_mul_right_div_self,Nat.add_comm]
theorem glue_low (b hi v x : Nat) (hb : b<64) :
   (word v <<< b) ||| (word x &&& ~~~(0xffffffffffffffff#64 <<< b)) =
     word (body b hi v x):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_or,low_mask_n _ _ hb,trunc_shift _ _ (by omega),
   word,BitVec.toNat_ofNat,word,BitVec.toNat_ofNat,body_low _ _ _ _ hb,
   Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),Nat.or_comm,
   glue b (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
theorem glue_high (b hi v x : Nat) (hb : b<64) (hh : hi<152) :
   (word hi <<< (56:Nat)) ||| (word (v/2^(64-b)) &&& 0xffffffffffffff#64) =
     word (body b hi v x / 2^64):=by
 apply asWord
 rw [BitVec.toNat_or,BitVec.toNat_and,show (0xffffffffffffff#64).toNat = 2^56-1 by decide,
   Nat.and_two_pow_sub_one_eq_mod,trunc_shift _ _ (by decide),
   word,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 56 ≤ 64)),
   Nat.or_comm,glue 56 (Nat.mod_lt _ (by decide)),body_high _ _ _ _ hb]
 omega
end A156.VerifyWalk.Owner
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
theorem branch1ff4 (pc : s.pc=0x1ff4) {c : Prop} [Decidable c]
    (test : s.getReg .x25 ≠ s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x1f84 else 0x1ff8)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x25 .x0 8080)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x25 .x0 0xffffffffffffff90#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch2034 (pc : s.pc=0x2034) {c : Prop} [Decidable c]
    (test : BitVec.ult (s.getReg .x1) (s.getReg .x5)=true ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x20d8 else 0x2038)):=by
  have hf : fetch verifyImage s=some (.base (.BLTU .x1 .x5 164)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ltu .x1 .x5 0xa4#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,test]
  rfl
theorem branch20d4 (pc : s.pc=0x20d4) {c : Prop} [Decidable c]
    (test : s.getReg .x5 ≠ s.getReg .x27 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2060 else 0x20d8)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x5 .x27 8076)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x5 .x27 0xffffffffffffff8c#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch20d8 (pc : s.pc=0x20d8) {c : Prop} [Decidable c]
    (test : s.getReg .x7 ≠ s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x1e68 else 0x20dc)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x7 .x0 7568)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x7 .x0 0xfffffffffffffd90#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch20f4 (pc : s.pc=0x20f4) :
  Steps verifyImage s 1 1 (s.setPC 0x1e74):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 2096512)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xfffffffffffffd80#64) rfl,Micro.exec,pc]
 rfl
theorem branch1f10 (pc : s.pc=0x1f10) {c : Prop} [Decidable c]
    (test : s.getReg .x6=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x20f8 else 0x1f14)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x6 .x0 488)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x6 .x0 0x1e8#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
shrincs_block sendACode:=pathRun {} verifyImage 0 14 0x1f84 ptrInit
def sendA (s : MachineState):=sendACode.res.toState s
theorem sendA_steps (pc : s.pc=0x1f84) (f : Pointers s) :
   Steps verifyImage s 13 13 (sendA s)∧fetch verifyImage (sendA s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendACode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendA_safe (s : MachineState) : Safe s (sendA s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendACode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getACode:=pathRun {} verifyImage 0x1ff4 15 0x1fbc ptrInit
def getA (s : MachineState):=getACode.res.toState s
theorem getA_steps (pc : s.pc=0x1fbc) (f : Pointers s) :
  Steps verifyImage s 14 20 (getA s) :=
 ptr_steps getACode pc f (by change Oblig.all s [];trivial)
theorem getA_safe (s : MachineState) : Safe s (getA s):=fun _ _=>rfl
shrincs_block sendBCode:=pathRun {} verifyImage 0 14 0x2060 ptrInit
def sendB (s : MachineState):=sendBCode.res.toState s
theorem sendB_steps (pc : s.pc=0x2060) (f : Pointers s) :
   Steps verifyImage s 13 13 (sendB s)∧fetch verifyImage (sendB s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendBCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendB_safe (s : MachineState) : Safe s (sendB s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendBCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getBCode:=pathRun {} verifyImage 0x20d4 16 0x2098 ptrInit
def getB (s : MachineState):=getBCode.res.toState s
theorem getB_steps (pc : s.pc=0x2098) (f : Pointers s) :
  Steps verifyImage s 15 21 (getB s) :=
 ptr_steps getBCode pc f (by change Oblig.all s [];trivial)
theorem getB_safe (s : MachineState) : Safe s (getB s):=fun _ _=>rfl
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def take (s : MachineState) (rd : Reg) (v next : Word):=(s.setReg rd v).setPC next
variable {s : MachineState} {r d : Reg} {a pc x : Word}
theorem fetch_hu
  (h : s.pc=pc) (f : fetch verifyImage s=some (.base (.LHU d r 0)))
  (eq : s.getReg r=a)
  (ok : accessValid a 2=true) (read : LoadKind.read s a .hu=x) :
  Steps verifyImage s 1 1 (take s d x (pc+4)):=by
 refine Steps.step f ?_ (Steps.refl _)
 rw [classify_sound (m:= .load .hu d r 0#64) rfl]
 simp only [Micro.exec,LoadKind.width,BitVec.add_zero,eq,ok,read,h,↓reduceIte]
 rfl
theorem fetch_h
  (h : s.pc=pc) (f : fetch verifyImage s=some (.base (.LH d r 0)))
  (eq : s.getReg r=a)
  (ok : accessValid a 2=true) (read : LoadKind.read s a .h=x) :
  Steps verifyImage s 1 1 (take s d x (pc+4)):=by
 refine Steps.step f ?_ (Steps.refl _)
 rw [classify_sound (m:= .load .h d r 0#64) rfl]
 simp only [Micro.exec,LoadKind.width,BitVec.add_zero,eq,ok,read,h,↓reduceIte]
 rfl
theorem fetch_d {imm : BitVec 12}
    (h : s.pc=pc) (f : fetch verifyImage s=some (.base (.LD d r imm)))
    (eq : s.getReg r + imm.signExtend 64=a)
    (ok : accessValid a 8=true) (read : LoadKind.read s a .d=x) :
    Steps verifyImage s 1 1 (take s d x (pc+4)):=by
  refine Steps.step f ?_ (Steps.refl _)
  rw [classify_sound (m:= .load .d d r (imm.signExtend 64)) rfl]
  simp only [Micro.exec,LoadKind.width,eq,ok,read,h,↓reduceIte]
  rfl
theorem fetch_bu {imm : BitVec 12}
    (h : s.pc=pc) (f : fetch verifyImage s=some (.base (.LBU d r imm)))
    (eq : s.getReg r + imm.signExtend 64=a)
    (ok : accessValid a 1=true) (read : LoadKind.read s a .bu=x) :
    Steps verifyImage s 1 1 (take s d x (pc+4)):=by
  refine Steps.step f ?_ (Steps.refl _)
  rw [classify_sound (m:= .load .bu d r (imm.signExtend 64)) rfl]
  simp only [Micro.exec,LoadKind.width,eq,ok,read,h,↓reduceIte]
  rfl
theorem half_unsigned {n : Nat} (h : (s.getHalfword a).toNat=n) :
    LoadKind.read s a .hu=word n:=by
  apply asWord
  rw [LoadKind.read,BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega
theorem half_signed {n : Nat} (h : (s.getHalfword a).toNat=n) (hn : n<2053) :
    LoadKind.read s a .h=word n:=by
  apply asWord
  rw [LoadKind.read,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,h]
  rw [decide_eq_false (by omega : ¬ 2^(16-1) ≤ n)]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero]
  omega
theorem site_valid {i : Nat} (h : i≤38) : accessValid (siteAddr i) 2=true:=by
  simp only [accessValid,rangeValid,MEMORY_BYTES,site_nat _ h,Bool.and_eq_true,decide_eq_true_eq]
  omega
theorem power_valid {i : Nat} (h : i<38) : accessValid (powAddr i) 2=true:=by
  simp only [accessValid,rangeValid,MEMORY_BYTES,pow_nat _ h,Bool.and_eq_true,decide_eq_true_eq]
  omega
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
shrincs_block flipPairCode:=pathRun {} verifyImage 0x1e74 4 0x1e68 ptrInit
def flipPair (s : MachineState):=flipPairCode.res.toState s
theorem flipPair_steps (pc : s.pc=0x1e68) (f : Pointers s) :
  Steps verifyImage s 3 3 (flipPair s) :=
 ptr_steps flipPairCode pc f (by change Oblig.all s [];trivial)
shrincs_block holdPairCode:=pathRun {} verifyImage 0x20f4 7 0x20dc ptrInit
def holdPair (s : MachineState):=holdPairCode.res.toState s
theorem holdPair_steps (pc : s.pc=0x20dc) (f : Pointers s) :
  Steps verifyImage s 6 6 (holdPair s) :=
 ptr_steps holdPairCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendMCode:=pathRun {} verifyImage 0 26 0x1e78 ptrInit
def sendM (s : MachineState):=sendMCode.res.toState s
theorem sendM_steps (pc : s.pc=0x1e78) (f : Pointers s) :
   Steps verifyImage s 25 25 (sendM s)∧fetch verifyImage (sendM s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendMCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendM_safe (s : MachineState) : Safe s (sendM s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendMCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getMCode:=pathRun {} verifyImage 0x1f10 13 0x1ee0 ptrInit
def getM (s : MachineState):=getMCode.res.toState s
theorem getM_steps (pc : s.pc=0x1ee0) (f : Pointers s) :
  Steps verifyImage s 12 18 (getM s) :=
 ptr_steps getMCode pc f (by change Oblig.all s [];trivial)
theorem getM_safe (s : MachineState) : Safe s (getM s):=fun _ _=>rfl
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
shrincs_block downCode:=pathRun {} verifyImage 0x1f40 12 0x1f14 ptrInit
def down (s : MachineState):=downCode.res.toState s
theorem down_steps (pc : s.pc=0x1f14) (f : Pointers s) :
  Steps verifyImage s 11 11 (down s) :=
 ptr_steps downCode pc f (by change Oblig.all s [];trivial)
shrincs_block weightPtrCode:=pathRun {} verifyImage 0x1f48 2 0x1f44 ptrInit
def weightPtr (s : MachineState):=weightPtrCode.res.toState s
theorem weightPtr_steps (pc : s.pc=0x1f44) (f : Pointers s) :
  Steps verifyImage s 1 1 (weightPtr s) :=
 ptr_steps weightPtrCode pc f (by change Oblig.all s [];trivial)
shrincs_block childPtrCode:=pathRun {} verifyImage 0x1f50 2 0x1f4c ptrInit
def childPtr (s : MachineState):=childPtrCode.res.toState s
theorem childPtr_steps (pc : s.pc=0x1f4c) (f : Pointers s) :
  Steps verifyImage s 1 1 (childPtr s) :=
 ptr_steps childPtrCode pc f (by change Oblig.all s [];trivial)
shrincs_block fillACode:=pathRun {} verifyImage 0x1f84 13 0x1f54 ptrInit
def fillA (s : MachineState):=fillACode.res.toState s
theorem fillA_steps (pc : s.pc=0x1f54) (f : Pointers s) :
  Steps verifyImage s 12 15 (fillA s) :=
 ptr_steps fillACode pc f (by change Oblig.all s [];trivial)
theorem fillA_safe (s : MachineState) : Safe s (fillA s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [fillACode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
def digitAddress (k : Nat):=word (0xfcc368+k)
def chainBase (k : Nat):=word (0xfcc450 + 24*k)
def entryAddr (k off : Nat):=word (0xfcc450 + off + 24*k)
structure ChainRow (s : MachineState) (k j : Nat) (y : Node) : Prop where
 dig : (s.getByte (digitAddress k)).zeroExtend 64=word j
 lo : s.getMem (entryAddr k 16) = y.extractLsb' 0 64
 mid : s.getMem (entryAddr k 24) = y.extractLsb' 64 64
 hi : s.getMem (entryAddr k 32)=highNode y
theorem digit_num (k : Nat) (hk : k<46) : (digitAddress k).toNat=0xfcc368+k :=
 word_num (by omega)
theorem entry_num (k off : Nat) (hk : k<46) (ho : off≤32) :
  (entryAddr k off).toNat=0xfcc450 + off + 24*k :=
 word_num (by omega)
theorem digit_valid {k : Nat} (hk : k<46) : accessValid (digitAddress k) 1=true:=by
  simp only [accessValid,rangeValid,MEMORY_BYTES,digit_num k hk,Bool.and_eq_true,decide_eq_true_eq]
  omega
theorem entry_valid {k off : Nat} (hk : k<46) (hi : off=16∨off=24∨off=32) :
    accessValid (entryAddr k off) 8=true:=by
  simp only [accessValid,rangeValid,MEMORY_BYTES,entry_num k off hk (by omega),Bool.and_eq_true,decide_eq_true_eq]
  omega
theorem digit_address (k : Nat) :
  word 0xfcc310 + word k + (88#12).signExtend 64=digitAddress k:=by
 change word _ + word k + word 88=_
 rw [word_add,word_add]
 unfold digitAddress
 apply congrArg word;omega
theorem chain_base (k : Nat) : word k * 24#64 + 16565328#64=chainBase k:=by
 change word k * word 24 + word 0xfcc450=_
 unfold chainBase word
 rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,Nat.mul_comm k 24,Nat.add_comm]
theorem entry_address (k off : Nat) (hi : off=16∨off=24∨off=32) :
  chainBase k + (BitVec.ofNat 12 off).signExtend 64=entryAddr k off:=by
 have e : (BitVec.ofNat 12 off).signExtend 64=word off:=by
  rcases hi with rfl|rfl|rfl <;> rfl
 rw [e,chainBase,word_add,entryAddr,Nat.add_right_comm]
theorem ChainRow.keep {s t : MachineState} {k j : Nat} {y : Node} (r : ChainRow s k j y)
    (hk : k<46) (f : Safe s t) : ChainRow t k j y:=by
  have g (off) (b : off≤32) : t.getMem (entryAddr k off)=s.getMem (entryAddr k off):=by
    apply f;rw [entry_num k off hk b];omega
  refine ⟨?_,(g _ (by decide)).trans r.lo,(g _ (by decide)).trans r.mid,(g _ (by decide)).trans r.hi⟩
  rw [←r.dig,MachineState.getByte,MachineState.getByte,f]
  rw [alignToDword_toNat,digit_num k hk];omega
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState}
shrincs_block digitPtrCode:=pathRun {} verifyImage 0x200c 6 0x1ff8 ptrInit
def digitPtr (s : MachineState):=digitPtrCode.res.toState s
theorem digitPtr_steps (pc : s.pc=0x1ff8) (f : Pointers s) :
  Steps verifyImage s 5 8 (digitPtr s) :=
 ptr_steps digitPtrCode pc f (by change Oblig.all s [];trivial)
shrincs_block readyBCode:=pathRun {} verifyImage 0x2034 7 0x201c ptrInit
def readyB (s : MachineState):=readyBCode.res.toState s
theorem readyB_steps (pc : s.pc=0x201c) (f : Pointers s) :
  Steps verifyImage s 6 6 (readyB s) :=
 ptr_steps readyBCode pc f (by change Oblig.all s [];trivial)
theorem readyB_safe (s : MachineState) : Safe s (readyB s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [readyBCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block fillBCode:=pathRun {} verifyImage 0x2060 11 0x2038 ptrInit
def fillB (s : MachineState):=fillBCode.res.toState s
theorem fillB_steps (pc : s.pc=0x2038) (f : Pointers s) :
  Steps verifyImage s 10 10 (fillB s) :=
 ptr_steps fillBCode pc f (by change Oblig.all s [];trivial)
theorem fillB_safe (s : MachineState) : Safe s (fillB s):=fun _ _=>rfl
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.Trace
variable {s : MachineState} {k j : Nat} {y : Node}
def digIn (s : MachineState) (j : Nat) (_y : Node) :=
 take (digitPtr s) .x5 (word j) 0x2010
theorem digIn_step (a : (digitPtr s).getReg .x31=word 0xfcc310 + word k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (digitPtr s) 1 1 (digIn s j y):=by
 let u:=digitPtr s
 have ptr : u.getReg .x31 + (88#12).signExtend 64=digitAddress k:=by
  change (digitPtr s).getReg .x31 + (88#12).signExtend 64=_
  rw [a]
  exact digit_address k
 exact fetch_bu (pc:=0x200c) (d:=.x5) rfl
  (show fetch verifyImage u=some (.base (.LBU .x5 .x31 88)) by
   unfold fetch;rw [show u.pc=0x200c by rfl];rfl)
  ptr (digit_valid hk) row.dig
def cLo (s : MachineState) (j : Nat) (y : Node) :=
 take (digIn s j y) .x10 (y.extractLsb' 0 64) 0x2014
theorem cLo_step (a : (digitPtr s).getReg .x12=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (digIn s j y) 1 1 (cLo s j y):=by
 let u:=digIn s j y
 have ptr : u.getReg .x12 + (16#12).signExtend 64=entryAddr k 16:=by
  change (digitPtr s).getReg .x12 + (16#12).signExtend 64=_
  rw [a]
  exact entry_address k 16 (by decide)
 exact fetch_d (pc:=0x2010) (d:=.x10) rfl
  (show fetch verifyImage u=some (.base (.LD .x10 .x12 16)) by
   unfold fetch;rw [show u.pc=0x2010 by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.lo
def cMid (s : MachineState) (j : Nat) (y : Node) :=
 take (cLo s j y) .x11 (y.extractLsb' 64 64) 0x2018
theorem cMid_step (a : (digitPtr s).getReg .x12=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (cLo s j y) 1 1 (cMid s j y):=by
 let u:=cLo s j y
 have ptr : u.getReg .x12 + (24#12).signExtend 64=entryAddr k 24:=by
  change (digitPtr s).getReg .x12 + (24#12).signExtend 64=_
  rw [a]
  exact entry_address k 24 (by decide)
 exact fetch_d (pc:=0x2014) (d:=.x11) rfl
  (show fetch verifyImage u=some (.base (.LD .x11 .x12 24)) by
   unfold fetch;rw [show u.pc=0x2014 by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.mid
def cHi (s : MachineState) (j : Nat) (y : Node) :=
 take (cMid s j y) .x12 (highNode y) 0x201c
theorem cHi_step (a : (digitPtr s).getReg .x12=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (cMid s j y) 1 1 (cHi s j y):=by
 let u:=cMid s j y
 have ptr : u.getReg .x12 + (32#12).signExtend 64=entryAddr k 32:=by
  change (digitPtr s).getReg .x12 + (32#12).signExtend 64=_
  rw [a]
  exact entry_address k 32 (by decide)
 exact fetch_d (pc:=0x2018) (d:=.x12) rfl
  (show fetch verifyImage u=some (.base (.LD .x12 .x12 32)) by
   unfold fetch;rw [show u.pc=0x2018 by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.hi
def bState (s : MachineState) (j : Nat) (y : Node):=Ring.readyB (cHi s j y)
theorem loadedB (pc : s.pc=0x1ff8) (f : Pointers s) (b : s.getReg .x24=word 0xfcc310)
  (idx : s.getReg .x31=word k) (hk : k<46) (row : ChainRow s k j y) :
  Steps verifyImage s 15 18 (bState s j y):=by
 have a : (digitPtr s).getReg .x31=word 0xfcc310 + word k:=by
  change s.getReg .x24 + s.getReg .x31=_
  rw [idx,b]
 have c : (digitPtr s).getReg .x12=chainBase k:=by
  change s.getReg .x31 * 24#64 + 16565328#64=_
  rw [idx,chain_base]
 have p:=(digitPtr_steps pc f).trans (digIn_step a hk row)
 have q:=(p.trans (cLo_step c hk row)).trans (cMid_step c hk row)
 exact (q.trans (cHi_step c hk row)).trans (readyB_steps rfl ⟨rfl,rfl⟩)
theorem bState_safe (s : MachineState) (j : Nat) (y : Node) : Safe s (bState s j y) :=
 fun addr b=>readyB_safe (cHi s j y) addr b
end A156.VerifyWalk.Ring
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def digestWord (r : BitVec 97) (m : ShrincsGolf.Message) : Nat→ Word
 | 0=>3
 | 1 => r.extractLsb' 0 64
 | 2 => r.extractLsb' 64 64
 | 3 => m.extractLsb' 0 64
 | 4 => m.extractLsb' 64 64
 | 5 => m.extractLsb' 128 64
 | 6 => m.extractLsb' 192 64
 | _=>0
def digestBytes (r : BitVec 97) (m : ShrincsGolf.Message) : BitVec 512 :=
 BitVec.ofNat 512 (3 + r.toNat * 2^64 + m.toNat * 2^192)
theorem digest_as_append (r : BitVec 97) (m : ShrincsGolf.Message) :
   digestBytes r m=(m ++ (r.setWidth 128 ++ 3#64)).setWidth 512:=by
 apply BitVec.eq_of_toNat_eq
 rw [digestBytes,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
 apply congrArg (fun n=>n % 2^512)
 have hr : r.toNat < 2^128:=Nat.lt_trans r.isLt (by decide)
 have hs : 3 + r.toNat*2^64 < 2^192:=by omega
 rw [BitVec.toNat_append,BitVec.toNat_append,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hr]
 change 3 + r.toNat * 2^64 + m.toNat * 2^192=m.toNat <<< 192 ||| ((r.toNat <<< 64) ||| 3)
 rw [←Nat.shiftLeft_add_eq_or_of_lt (by decide : 3 < 2^64),Nat.shiftLeft_eq r.toNat 64,
    Nat.add_comm (r.toNat*2^64) 3,←Nat.shiftLeft_add_eq_or_of_lt hs,Nat.shiftLeft_eq,Nat.add_comm]
theorem unpack_digest (r : BitVec 97) (m : ShrincsGolf.Message) (k : Nat) (hk : k < 8) :
   (digestBytes r m).extractLsb' (64*k) 64 = digestWord r m k := by
 rw [digest_as_append,BitVec.extractLsb'_setWidth_of_le (by omega)]
 interval_cases k
 · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_add_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide),
     BitVec.extractLsb'_setWidth_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide),
     BitVec.extractLsb'_setWidth_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
   rfl
 · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
   change m.extractLsb' 256 64 = 0
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_of_ge m _ (by omega)]
   simp
structure SaltWords (s : MachineState) (r : BitVec 97) : Prop where
 lo : s.getMem (word 0xfcc450) = r.extractLsb' 0 64
 hi : s.getMem (word 0xfcc458) = r.extractLsb' 64 64
theorem digest_cells {s : MachineState} {r : BitVec 97} {m : ShrincsGolf.Message}
    (salt : SaltWords s r) (msg : Data.Stored s 48 m) (k : Nat) (hk : k < 8) :
    (digestState s).getMem (word 0xfcc410 + BitVec.ofNat 64 (8*k)) =
      (digestBytes r m).extractLsb' (64*k) 64 := by
  rw [unpack_digest r m k hk]
  have msg4 (j : Nat) (hj : j < 4) :
      (digestState s).getMem (word (0xfcc428+8*j)) = m.extractLsb' (64*j) 64 :=
    (packed_writes s j hj).trans ((msg j (by omega)).trans (Data.raw_eq m j))
  interval_cases k
  · rfl
  · exact salt.lo
  · exact salt.hi
  · exact msg4 0 (by decide)
  · exact msg4 1 (by decide)
  · exact msg4 2 (by decide)
  · exact msg4 3 (by decide)
  · rfl
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Ring
variable {s : MachineState}
theorem branch21e0 (pc : s.pc=0x21e0) {c : Prop} [Decidable c]
    (test : s.getReg .x31 ≠ s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x216c else 0x21e4)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x31 .x0 8076)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x31 .x0 0xffffffffffffff8c#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch2218 (pc : s.pc=0x2218) {c : Prop} [Decidable c]
    (test : (!BitVec.ult (s.getReg .x10) (s.getReg .x25))=true ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x22b0 else 0x221c)):=by
  have hf : fetch verifyImage s=some (.base (.BGEU .x10 .x25 152)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .geu .x10 .x25 0x98#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,test]
  rfl
theorem branch22ac (pc : s.pc=0x22ac) {c : Prop} [Decidable c]
    (test : s.getReg .x10 ≠ s.getReg .x25 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2234 else 0x22b0)):=by
  have hf : fetch verifyImage s=some (.base (.BNE .x10 .x25 8072)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .ne .x10 .x25 0xffffffffffffff88#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,bne_iff_ne,test]
  rfl
theorem branch22b4 (pc : s.pc=0x22b4) {c : Prop} [Decidable c]
    (test : s.getReg .x10=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x22c8 else 0x22b8)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x10 .x0 20)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x10 .x0 0x14#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch22c4 (pc : s.pc=0x22c4) :
  Steps verifyImage s 1 1 (s.setPC 0x22e0):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 28)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0x1c#64) rfl,Micro.exec,pc]
 rfl
theorem branch22e8 (pc : s.pc=0x22e8) {c : Prop} [Decidable c]
    (test : s.getReg .x6=s.getReg .x0 ↔ c) :
    Steps verifyImage s 1 1 (s.setPC (if c then 0x2388 else 0x22ec)):=by
  have hf : fetch verifyImage s=some (.base (.BEQ .x6 .x0 160)):=by
    unfold fetch;rw [pc];rfl
  refine Steps.step hf ?_ (Steps.refl _)
  rw [classify_sound (m:= .branch .eq .x6 .x0 0xa0#64) rfl]
  simp only [Micro.exec,CmpOp.eval,pc,beq_iff_eq,test]
  rfl
theorem branch2384 (pc : s.pc=0x2384) :
  Steps verifyImage s 1 1 (s.setPC 0x213c):=by
 have hf : fetch verifyImage s=some (.base (.JAL .x0 2096568)):=by
  unfold fetch;rw [pc];rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [classify_sound (m:= .jal .x0 0xfffffffffffffdb8#64) rfl,Micro.exec,pc]
 rfl
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block digitPtrCode:=pathRun {} verifyImage 0x21f0 4 0x21e4 ptrInit
def digitPtr (s : MachineState):=digitPtrCode.res.toState s
theorem digitPtr_steps (pc : s.pc=0x21e4) (f : Pointers s) :
  Steps verifyImage s 3 6 (digitPtr s) :=
 ptr_steps digitPtrCode pc f (by change Oblig.all s [];trivial)
shrincs_block readyBCode:=pathRun {} verifyImage 0x2218 7 0x2200 ptrInit
def readyB (s : MachineState):=readyBCode.res.toState s
theorem readyB_steps (pc : s.pc=0x2200) (f : Pointers s) :
  Steps verifyImage s 6 6 (readyB s) :=
 ptr_steps readyBCode pc f (by change Oblig.all s [];trivial)
theorem readyB_safe (s : MachineState) : Safe s (readyB s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [readyBCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block fillBCode:=pathRun {} verifyImage 0x2234 7 0x221c ptrInit
def fillB (s : MachineState):=fillBCode.res.toState s
theorem fillB_steps (pc : s.pc=0x221c) (f : Pointers s) :
  Steps verifyImage s 6 6 (fillB s) :=
 ptr_steps fillBCode pc f (by change Oblig.all s [];trivial)
theorem fillB_safe (s : MachineState) : Safe s (fillB s):=fun _ _=>rfl
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe countdown ne_word msw_ok header header_mask count_sub indexSite site_index lower minus)
open A156.Trace
open A156.VerifyWalk.Ring
variable {s : MachineState} {k j : Nat} {y : Node}
def digIn (s : MachineState) (j : Nat) (_y : Node) :=
 take (digitPtr s) .x11 (word j) 0x21f4
theorem digIn_step (a : (digitPtr s).getReg .x11=word 0xfcc310 + word k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (digitPtr s) 1 1 (digIn s j y):=by
 let u:=digitPtr s
 have ptr : u.getReg .x11 + (88#12).signExtend 64=digitAddress k:=by
  change (digitPtr s).getReg .x11 + (88#12).signExtend 64=_
  rw [a]
  exact digit_address k
 exact fetch_bu (pc:=0x21f0) (d:=.x11) rfl
  (show fetch verifyImage u=some (.base (.LBU .x11 .x11 88)) by
   unfold fetch;rw [show u.pc=0x21f0 by rfl];rfl)
  ptr (digit_valid hk) row.dig
def cLo (s : MachineState) (j : Nat) (y : Node) :=
 take (digIn s j y) .x12 (y.extractLsb' 0 64) 0x21f8
theorem cLo_step (a : (digitPtr s).getReg .x10=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (digIn s j y) 1 1 (cLo s j y):=by
 let u:=digIn s j y
 have ptr : u.getReg .x10 + (16#12).signExtend 64=entryAddr k 16:=by
  change (digitPtr s).getReg .x10 + (16#12).signExtend 64=_
  rw [a]
  exact entry_address k 16 (by decide)
 exact fetch_d (pc:=0x21f4) (d:=.x12) rfl
  (show fetch verifyImage u=some (.base (.LD .x12 .x10 16)) by
   unfold fetch;rw [show u.pc=0x21f4 by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.lo
def cMid (s : MachineState) (j : Nat) (y : Node) :=
 take (cLo s j y) .x5 (y.extractLsb' 64 64) 0x21fc
theorem cMid_step (a : (digitPtr s).getReg .x10=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (cLo s j y) 1 1 (cMid s j y):=by
 let u:=cLo s j y
 have ptr : u.getReg .x10 + (24#12).signExtend 64=entryAddr k 24:=by
  change (digitPtr s).getReg .x10 + (24#12).signExtend 64=_
  rw [a]
  exact entry_address k 24 (by decide)
 exact fetch_d (pc:=0x21f8) (d:=.x5) rfl
  (show fetch verifyImage u=some (.base (.LD .x5 .x10 24)) by
   unfold fetch;rw [show u.pc=0x21f8 by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.mid
def cHi (s : MachineState) (j : Nat) (y : Node) :=
 take (cMid s j y) .x29 (highNode y) 0x2200
theorem cHi_step (a : (digitPtr s).getReg .x10=chainBase k)
  (hk : k < 46) (row : ChainRow s k j y) :
  Steps verifyImage (cMid s j y) 1 1 (cHi s j y):=by
 let u:=cMid s j y
 have ptr : u.getReg .x10 + (32#12).signExtend 64=entryAddr k 32:=by
  change (digitPtr s).getReg .x10 + (32#12).signExtend 64=_
  rw [a]
  exact entry_address k 32 (by decide)
 exact fetch_d (pc:=0x21fc) (d:=.x29) rfl
  (show fetch verifyImage u=some (.base (.LD .x29 .x10 32)) by
   unfold fetch;rw [show u.pc=0x21fc by rfl];rfl)
  ptr (entry_valid hk (by decide)) row.hi
def bState (s : MachineState) (j : Nat) (y : Node):=readyB (cHi s j y)
theorem loadedB (pc : s.pc=0x21e4) (f : Pointers s) (b : s.getReg .x15=word 0xfcc310)
  (idx : s.getReg .x6=word k) (w : s.getReg .x26=word 0xfcc450)
  (size : s.getReg .x22=24#64) (hk : k<46) (row : ChainRow s k j y) :
  Steps verifyImage s 13 16 (bState s j y):=by
 have a : (digitPtr s).getReg .x11=word 0xfcc310 + word k:=by
  change s.getReg .x15 + s.getReg .x6=_
  rw [idx,b]
 have c : (digitPtr s).getReg .x10=chainBase k:=by
  change s.getReg .x26 + s.getReg .x6 * s.getReg .x22=_
  rw [idx,w,size,BitVec.add_comm];exact chain_base k
 have p:=(digitPtr_steps pc f).trans (digIn_step a hk row)
 have q:=(p.trans (cLo_step c hk row)).trans (cMid_step c hk row)
 exact (q.trans (cHi_step c hk row)).trans (readyB_steps rfl ⟨rfl,rfl⟩)
theorem bState_safe (s : MachineState) (j : Nat) (y : Node) : Safe s (bState s j y) :=
 fun addr b=>readyB_safe (cHi s j y) addr b
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block sendACode:=pathRun {} verifyImage 0 15 0x216c ptrInit
def sendA (s : MachineState):=sendACode.res.toState s
theorem sendA_steps (pc : s.pc=0x216c) (f : Pointers s) :
   Steps verifyImage s 14 14 (sendA s)∧fetch verifyImage (sendA s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendACode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendA_safe (s : MachineState) : Safe s (sendA s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendACode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getACode:=pathRun {} verifyImage 0x21e0 15 0x21a8 ptrInit
def getA (s : MachineState):=getACode.res.toState s
theorem getA_steps (pc : s.pc=0x21a8) (f : Pointers s) :
  Steps verifyImage s 14 20 (getA s) :=
 ptr_steps getACode pc f (by change Oblig.all s [];trivial)
theorem getA_safe (s : MachineState) : Safe s (getA s):=fun _ _=>rfl
shrincs_block sendBCode:=pathRun {} verifyImage 0 15 0x2234 ptrInit
def sendB (s : MachineState):=sendBCode.res.toState s
theorem sendB_steps (pc : s.pc=0x2234) (f : Pointers s) :
   Steps verifyImage s 14 14 (sendB s)∧fetch verifyImage (sendB s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendBCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendB_safe (s : MachineState) : Safe s (sendB s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendBCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getBCode:=pathRun {} verifyImage 0x22ac 16 0x2270 ptrInit
def getB (s : MachineState):=getBCode.res.toState s
theorem getB_steps (pc : s.pc=0x2270) (f : Pointers s) :
  Steps verifyImage s 15 21 (getB s) :=
 ptr_steps getBCode pc f (by change Oblig.all s [];trivial)
theorem getB_safe (s : MachineState) : Safe s (getB s):=fun _ _=>rfl
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block sideCode:=pathRun {} verifyImage 0x22b4 2 0x22b0 ptrInit
def side (s : MachineState):=sideCode.res.toState s
theorem side_steps (pc : s.pc=0x22b0) (f : Pointers s) :
  Steps verifyImage s 1 1 (side s) :=
 ptr_steps sideCode pc f (by change Oblig.all s [];trivial)
shrincs_block flipPairCode:=pathRun {} verifyImage 0x22c4 4 0x22b8 ptrInit
def flipPair (s : MachineState):=flipPairCode.res.toState s
theorem flipPair_steps (pc : s.pc=0x22b8) (f : Pointers s) :
  Steps verifyImage s 3 3 (flipPair s) :=
 ptr_steps flipPairCode pc f (by change Oblig.all s [];trivial)
shrincs_block holdPairCode:=pathRun {} verifyImage 0x22e0 7 0x22c8 ptrInit
def holdPair (s : MachineState):=holdPairCode.res.toState s
theorem holdPair_steps (pc : s.pc=0x22c8) (f : Pointers s) :
  Steps verifyImage s 6 6 (holdPair s) :=
 ptr_steps holdPairCode pc f (by change Oblig.all s [];trivial)
shrincs_block tipsCode:=pathRun {} verifyImage 0x22e8 3 0x22e0 ptrInit
def tips (s : MachineState):=tipsCode.res.toState s
theorem tips_steps (pc : s.pc=0x22e0) (f : Pointers s) :
  Steps verifyImage s 2 2 (tips s) :=
 ptr_steps tipsCode pc f (by change Oblig.all s [];trivial)
shrincs_block sendMCode:=pathRun {} verifyImage 0 25 0x22ec ptrInit
def sendM (s : MachineState):=sendMCode.res.toState s
theorem sendM_steps (pc : s.pc=0x22ec) (f : Pointers s) :
   Steps verifyImage s 24 24 (sendM s)∧fetch verifyImage (sendM s)=some (.base .ECALL):=by
 have a:=pathRun_sound {} verifyImage 0 s _ _ _ _ sendMCode
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [ptr_initial f pc] at a
 exact ⟨a.1,a.2.2 rfl⟩
theorem sendM_safe (s : MachineState) : Safe s (sendM s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [sendMCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
shrincs_block getMCode:=pathRun {} verifyImage 0x2384 14 0x2350 ptrInit
def getM (s : MachineState):=getMCode.res.toState s
theorem getM_steps (pc : s.pc=0x2350) (f : Pointers s) :
  Steps verifyImage s 13 19 (getM s) :=
 ptr_steps getMCode pc f (by change Oblig.all s [];trivial)
theorem getM_safe (s : MachineState) : Safe s (getM s):=fun _ _=>rfl
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Sub
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
open A156.VerifyWalk.Ring (Safe)
open A156.Trace
variable {s : MachineState}
shrincs_block initialCode:=pathRun {} verifyImage 0x213c 18 0x20f8 ptrInit
def initial (s : MachineState):=initialCode.res.toState s
theorem initial_steps (pc : s.pc=0x20f8) (f : Pointers s) :
  Steps verifyImage s 17 17 (initial s) :=
 ptr_steps initialCode pc f (by change Oblig.all s [];trivial)
theorem initial_preserve (s : MachineState) (a : Word) (h : a ≠ word 0xfcc2c0) :
  (initial s).getMem a=s.getMem a:=by
 apply memEval_frame
 intro p hp
 simp only [initialCode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl
 exact h
shrincs_block fillHead:=pathRun {} verifyImage 0x214c 5 0x213c ptrInit
def beforeDepth (s : MachineState):=fillHead.res.toState s
def depthAddr (s : MachineState):=(beforeDepth s).getReg .x25 + (-8#64)
def afterDepth (s : MachineState):=
 ((beforeDepth s).setReg .x25 ((s.getByte (depthAddr s)).zeroExtend 64)).setPC 0x2150
shrincs_block fillACode:=pathRun {} verifyImage 0x216c 8 0x2150 ptrInit
def fillA (s : MachineState):=fillACode.res.toState (afterDepth s)
theorem fillA_steps (pc : s.pc=0x213c) (f : Pointers s) (hv : accessValid (depthAddr s) 1=true) :
  Steps verifyImage s 12 12 (fillA s) :=by
 have a : Steps verifyImage s 4 4 (beforeDepth s):=
   ptr_steps fillHead pc f (by change Oblig.all s [];trivial)
 have b : Steps verifyImage (beforeDepth s) 1 1 (afterDepth s):=by
   refine A156.LinkedDecode.step_word (pc:=0x214c) (w:=0xff8ccc83) (m:=.load .bu .x25 .x25 (-8#64))
      rfl (by decide) (by decide) rfl rfl ?_
   change (if accessValid (depthAddr s) 1 then some (afterDepth s) else none)=_
   rw [hv];rfl
 have c : Steps verifyImage (afterDepth s) 7 7 (fillA s):=
   ptr_steps fillACode rfl ⟨rfl,rfl⟩ (by change Oblig.all s [];trivial)
 exact (a.trans b).trans c
theorem fillA_safe (s : MachineState) : Safe s (fillA s):=by
 intro a out
 apply memEval_frame
 intro p hp
 simp only [fillACode.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;> rw [eq] at out <;> revert out <;> decide
end A156.VerifyWalk.Sub
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def foldDigits : List Nat→ Nat
 | []=>0
 | x::xs=>x + 16 * foldDigits xs
def sampler (n : Nat) : Nat→ Nat→ List (List Nat)→ List (List Nat)
 | 0,_,_=>[]
 | k+1,i,xs=>xs.headD [] :: sampler n k (i+1) (xs.drop ((i+1)*n/8112 - i*n/8112))
def consume (get : Word→ Nat→ Nat) (width : Nat) :
  Nat→ List Nat→ List (BitVec 8)→ Bool
 | _,[],_=>true
 | j,r::rs,bs =>
  ((get (bytesToWordLE (bs.take 8)) j == r) &&
   consume get width ((j+1)%width) rs (bs.drop (8*((j+1)/width))))
def halfRead (w : Word) (j : Nat):=(extractHalfword w j).toNat
def fullRead (w : Word) (j : Nat):=(extractWord32 w j).toNat
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
def pairs : List (Nat × Nat) :=
 (List.range 6).flatMap fun i=>(List.range (min 7 (17-i)+1)).map fun j=>(i,j)
def emitPair (g : Nat) (p : Nat × Nat) : List (List Nat) :=
 (rootSuff 2 4 (17-p.1-p.2) ((g+p.2)%2)).map (fun w=>p.1 :: p.2 :: w)
def countFast (n q : Nat) :=
 let counts := [(1,0),(2,2),(6,4),(10,10),(19,16),(28,28),(44,40),(60,60),(85,80),
   (109,109),(141,136),(170,169),(203,198),(231,229),(259,254),(280,277),
   (297,292),(305,301)]
 dpCell counts n q
def lengthPair (g : Nat) (p : Nat × Nat) :=
 countFast (17-p.1-p.2) ((g+p.2)%2)
def firstRows (g j : Nat):=((pairs.take j).map (lengthPair g)).sum
def rowsFrom (g j : Nat):=(pairs.drop j).flatMap (emitPair g)
def sizeRoot (g : Nat):=if g%2=0 then 8126 else 8117
def shift (g start : Nat):=640+4*(8112*g+start)
def jumpBytes (off : Nat):=(fields 8 (verifyImageData.drop (off/512))).drop (off%512)
def page (g j start len : Nat) : Bool :=
 let n:=sizeRoot g
 let off:=firstRows g j
 let k:=start*n/8112
 (decide (off ≤ k) &&
  consume fullRead 2 1
   ((sampler n len start ((rowsFrom g j).drop (k-off))).map foldDigits)
   (jumpBytes (shift g start)))
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
private theorem guardSuff_cons_eq (pos j par : Nat) (ws : List Nat) :
   (guardSuff pos (j :: ws) == par % 2) =
   (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2):=by
 have hlt : guardSuff (pos + 1) ws < 2:=by
   cases ws with
   | nil=>simp [guardSuff]
   | cons _ _=>simp only [guardSuff]; exact Nat.mod_lt _ (by decide)
 simp only [guardSuff]
 cases hb : (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2)
 · simp only [beq_eq_false_iff_ne] at hb ⊢
   omega
 · simp only [beq_iff_eq] at hb ⊢
   omega
private theorem rootSuff_succ (pos rem s par : Nat) :
   rootSuff pos (rem + 1) s par =
     (List.range (min (rootMax pos) s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·):=by
 unfold rootSuff
 simp only [rootCaps,lexWords,List.filter_flatMap,List.filter_map]
 congr 1
 funext j
 congr 1
 apply List.filter_congr
 intro ws _
 simpa [Function.comp] using guardSuff_cons_eq pos j par ws
theorem grouped (g : Nat) : rootFullList g=pairs.flatMap (emitPair g):=by
 rw [rootFullList_eq_rootSuff,rootSuff_succ]
 unfold pairs
 rw [List.flatMap_assoc]
 change (List.range 6).flatMap _=_
 congr 1
 funext i
 rw [rootSuff_succ,List.map_flatMap,List.flatMap_map]
 change (List.range (min 7 (17-i)+1)).flatMap _=_
 congr 1
 funext j
 have hm : ((g + if 0%2=1 then i else 0)%2 + if (0+1)%2=1 then j else 0)%2=(g+j)%2:=by
  rw [if_neg (by decide),if_pos (by decide)];omega
 rw [hm,List.map_map]
 rfl
theorem count_two : ∀ n : Fin 18,∀ q : Fin 2,countFast n q=rootCount 2 4 n q:=by
 decide +kernel
theorem length_pair (g : Nat) (p : Nat × Nat) : (emitPair g p).length=lengthPair g p:=by
 rw [emitPair,List.length_map,rootSuff_length_eq_count _ _ _ _ (by omega)]
 exact (count_two ⟨17-p.1-p.2,by omega⟩ ⟨(g+p.2)%2,by omega⟩).symm
theorem full_size (g : Nat) : (rootFullList g).length=sizeRoot g:=by
 rw [rootFullList_length,sizeRoot]
 rcases (show g % 2=0∨g%2=1 by omega) with e|e
 · rw [if_pos e,e];exact root_class_sizes.1
 · rw [if_neg (by omega),e];exact root_class_sizes.2
theorem rows_tail (g j : Nat) :
  rowsFrom g j=(rootFullList g).drop (firstRows g j):=by
 have h : ((pairs.take j).flatMap (emitPair g)).length=firstRows g j:=by
  rw [List.length_flatMap,firstRows]
  exact congrArg List.sum (List.map_congr_left (fun p _=>length_pair g p))
 have split : rootFullList g =
   ((pairs.take j).flatMap (emitPair g)) ++ rowsFrom g j:=by
  unfold rowsFrom
  rw [← List.flatMap_append,List.take_append_drop,grouped]
 rw [split,← h,List.drop_left]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
theorem shift_getD {α : Type} (xs : List α) (n i : Nat) (v : α) :
    (xs.drop n).getD i v=xs.getD (n+i) v:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
theorem index_mono (n : Nat) {a b : Nat} (h : a ≤ b) : a*n/8112 ≤ b*n/8112 :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n h)
theorem sample_len (n k step : Nat) (xs : List (List Nat)) :
  (sampler n k step xs).length=k:=by
 induction k generalizing step xs with
 | zero=>rfl
 | succ k ih=>rw [sampler,List.length_cons,ih]
theorem sample_at (n k step r : Nat) (xs : List (List Nat)) (h : r<k) :
   (sampler n k step xs).getD r []=xs.getD ((step+r)*n/8112-step*n/8112) []:=by
 induction k generalizing step r xs with
 | zero=>omega
 | succ k ih =>
   cases r with
   | zero =>
     rw [sampler,List.getD_cons_zero,List.headD_eq_getD,Nat.add_zero,Nat.sub_self]
   | succ r =>
     rw [sampler,List.getD_cons_succ,ih _ _ _ (by omega),shift_getD]
     have mid:=index_mono n (a:=step) (b:=step+1) (by omega)
     have far:=index_mono n (a:=step+1) (b:=step+1+r) (by omega)
     rw [show step + (r+1) = step+1+r by omega,
         show (step+1)*n/8112-step*n/8112+((step+1+r)*n/8112-(step+1)*n/8112) =
            (step+1+r)*n/8112-step*n/8112 by omega]
theorem packed_at (xs : List (List Nat)) (i : Nat) :
  (xs.map foldDigits).getD i 0=foldDigits (xs.getD i []):=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 cases xs[i]? <;> rfl
theorem consume_at (get : Word→ Nat→ Nat) (width : Nat) (hw : width=2∨width=4)
  (rs : List Nat) (bs : List (BitVec 8)) (j i : Nat)
  (hj : j<width) (hi : i<rs.length) (ok : consume get width j rs bs=true) :
  get (bytesToWordLE ((bs.drop (8*((j+i)/width))).take 8)) ((j+i)%width)=rs.getD i 0:=by
 induction rs generalizing bs j i with
 | nil=>simp at hi
 | cons r rs ih =>
  rw [consume,Bool.and_eq_true,beq_iff_eq] at ok
  cases i with
  | zero =>
   rw [Nat.add_zero,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.mul_zero,List.drop_zero,
     List.getD_cons_zero]
   exact ok.1
  | succ i =>
   have small : (j+1)%width < width:=Nat.mod_lt _ (by omega)
   have st:=ih _ _ i small (by simp only [List.length_cons] at hi;omega) ok.2
   rw [List.drop_drop] at st
   have z : 8*((j+1)/width)+8*(((j+1)%width+i)/width)=8*((j+(i+1))/width) ∧
     ((j+1)%width+i)%width=(j+(i+1))%width:=by
    rcases hw with rfl|rfl <;> omega
   rw [z.1,z.2] at st
   exact st
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal
theorem field_prefix : ∀ i : Fin 130,((verifyImageData.take i).map Chunk.count).sum=512*i.val:=by
 decide +kernel
theorem within_bytes (n : Nat) (small : n < 130) :
  fields 8 (verifyImageData.drop n)=verifyImage.data.drop (512*n):=by
 have same : verifyImage.data=fields 8 (verifyImageData.take n) ++
   fields 8 (verifyImageData.drop n):=by
  unfold verifyImage unpack A156.Images.fields
  rw [← List.flatMap_append,List.take_append_drop]
 have len : (fields 8 (verifyImageData.take n)).length=512*n:=by
  rw [fields_length]
  exact field_prefix ⟨n,small⟩
 rw [same,← len,List.drop_left]
theorem jump_exact {off : Nat} (h : off < 66560) :
    jumpBytes off=verifyImage.data.drop off:=by
  rw [jumpBytes,within_bytes _ (by omega),List.drop_drop,Nat.div_add_mod]
def ExactRow (g : Nat) (i : Fin 8112) :=
 fullRead (bytesToWordLE ((verifyImage.data.drop
  (640 + 4*8112*g + 8*((1+i.val)/2))).take 8)) ((1+i.val)%2) =
  foldDigits (rootWord g i.val)
theorem page_at {g j start n : Nat} (hp : page g j start n=true)
    (hg : g < 2) (he : start%2=0) (i : Fin 8112) (low : start ≤ i.val)
    (high : i.val < start + n) : ExactRow g i:=by
  unfold page at hp
  dsimp only at hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at hp
  have step := consume_at fullRead 2 (.inl rfl) _ _ _ (i.val-start) (by decide)
    (by rw [List.length_map,sample_len];omega) hp.2
  have next:=index_mono (sizeRoot g) low
  rw [jump_exact (by unfold shift;omega),List.drop_drop,packed_at,
      sample_at _ _ _ _ _ (by omega),rows_tail,shift_getD,shift_getD,
      show start+(i.val-start)=i.val by omega] at step
  have addr : shift g start + 8*((1+(i.val-start))/2) =
      640 + 4*8112*g + 8*((1+i.val)/2):=by unfold shift;omega
  have row : firstRows g j +
      (start*sizeRoot g/8112-firstRows g j+(i.val*sizeRoot g/8112-start*sizeRoot g/8112)) =
      i.val*sizeRoot g/8112:=by omega
  rw [addr,row,show (1+(i.val-start))%2=(1+i.val)%2 by omega] at step
  rw [ExactRow,rootWord_eq_getD,full_size]
  exact step
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_0_0 : page 0 0 0 512=true:=by
 decide +kernel
theorem guard_0_512 : page 0 1 512 512=true:=by
 decide +kernel
theorem guard_0_1024 : page 0 3 1024 512=true:=by
 decide +kernel
theorem guard_0_1536 : page 0 5 1536 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_0_2048 : page 0 8 2048 512=true:=by
 decide +kernel
theorem guard_0_2560 : page 0 10 2560 512=true:=by
 decide +kernel
theorem guard_0_3072 : page 0 12 3072 512=true:=by
 decide +kernel
theorem guard_0_3584 : page 0 16 3584 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_0_4096 : page 0 18 4096 512=true:=by
 decide +kernel
theorem guard_0_4608 : page 0 20 4608 512=true:=by
 decide +kernel
theorem guard_0_5120 : page 0 24 5120 512=true:=by
 decide +kernel
theorem guard_0_5632 : page 0 26 5632 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_0_6144 : page 0 30 6144 512=true:=by
 decide +kernel
theorem guard_0_6656 : page 0 33 6656 512=true:=by
 decide +kernel
theorem guard_0_7168 : page 0 37 7168 512=true:=by
 decide +kernel
theorem guard_0_7680 : page 0 42 7680 432=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
theorem guard_1_0 : page 1 0 0 512=true:=by
 decide +kernel
theorem guard_1_512 : page 1 1 512 512=true:=by
 decide +kernel
theorem guard_1_1024 : page 1 3 1024 512=true:=by
 decide +kernel
theorem guard_1_1536 : page 1 5 1536 512=true:=by
 decide +kernel
end A156.VerifyWalk.Ranks
end
