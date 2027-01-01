-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
section
namespace A156.Clock.Local.Unrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem seed_only (b : Bool) (pc : Word) (eq : mark b pc = .seed) : pc=word (seed b):=by
 have ex : pc.toNat=seed b:=by
  by_contra hn
  simp [mark,tag,ite_eq_iff,hn] at eq
 rw [← ex]
 simp [word]
def slab (b : Bool) : Slice (plan b) where
 outside := .outside
 enter := .enter
 need q l s:=q = .seed→ s.getReg (if b then .x17 else .x18)=word (roots b l) ∧
   s.getReg (widthReg b)=word (width l)
 at_entry pc:=by simp [plan,mark,tag,ite_eq_iff]
 at_branch:=by cases b <;> decide +kernel
 reads s l h:=by
   intro e
   have ptr:=seed_only b s.pc e
   cases b
   · exact h.first ptr
   exact h.second ptr
def target (deep : Bool):=if deep then Tag.inner else Tag.outer
def location (side deep : Bool):=seed side + (if deep then 0x5c else 0x80)
def unit (deep : Bool) (l : Nat):=if deep then width l - 1 else 1
def base (deep : Bool) (l n : Nat):=n * unit deep l
def fee (side deep : Bool) (l : Nat):=base deep l (roots side l)
def left (deep : Bool) (l n j : Nat):=base deep l n + if deep then width l - 1 - j else 1
def finalCost (deep : Bool) (l n : Nat):=base deep l n + hit (target deep) .outer
def contract (b d : Bool):=(slab b).policy (target d) (fee b d)
theorem widths (l) : 43 ≤ width l∧width l ≤ 56:=by
 unfold width
 split_ifs <;> decide
theorem lengths (b l) : ∃ m,m < 11∧roots b l=m+1:=by
 have h : roots b l=10∨roots b l=11:=by
   simp only [roots,right,digits]
   split_ifs <;> decide
 rcases h with h|h
 · exact ⟨9,by decide,h⟩
 exact ⟨10,by decide,h⟩
theorem arith : ∀ i : Fin 57,
  (word i.val).toNat=i.val∧word i.val + 1=word (i.val+1) ∧
  BinOp.eval (.w .add) (word (i.val+1)) (-1)=word i.val ∧
  CmpOp.ne.eval (word i.val) 0=decide (i.val ≠ 0):=by decide +kernel
theorem cmp {l j : Nat} (hj : j < width l) :
    CmpOp.geu.eval (word (j+1)) (word (width l))=decide (width l ≤ j+1):=by
  have hu:=(widths l).2
  have a : (word (j+1)).toNat=j+1:=(arith ⟨j+1,by omega⟩).1
  have b : (word (width l)).toNat=width l:=(arith ⟨width l,by omega⟩).1
  simp [CmpOp.eval,BitVec.ult,a,b]
  by_cases he : j+1 < width l
  · simp [he,not_le.mpr he]
  simp [he,not_lt.mp he]
theorem launch (d l n) : left d l n 0=base d l (n+1):=by
 cases d <;> simp [left,base,unit,Nat.succ_mul]
theorem slack (d l n j) : finalCost d l n ≤ left d l n j:=by
 cases d <;> simp [left,finalCost,hit,target]
theorem tight (d : Bool) {l j : Nat} (n : Nat) (hj : j+1 < width l) :
    hit (target d) .inner + left d l n (j+1)=left d l n j:=by
  cases d <;> simp [left,hit,target]; omega
def Row (b : Bool) (l : Nat) (s : MachineState) (n : Nat) :=
 s.getReg (remReg b)=word n∧s.getReg (widthReg b)=word (width l)
def Digit (b : Bool) (s : MachineState) (j : Nat):=s.getReg (digitReg b)=word j
def inv (b d : Bool) (q : Tag) (l : Nat) (s : MachineState) (k : Nat) : Prop :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=fee b d l
 | .dec => ∃ n,n < 11∧Row b l s (n+1)∧k=base d l (n+1)
 | .start | .zeroD => ∃ n,n < 11∧Row b l s n∧k=base d l (n+1)
 | .walk | .inc => ∃ n j,n < 11∧j < width l∧Row b l s n∧Digit b s j∧k=left d l n j
 | .probe | .cmp => ∃ n j,n < 11∧j < width l∧Row b l s n∧Digit b s (j+1)∧k=left d l n j
 | .pass | .inner => ∃ n j,n < 11∧j+1 < width l∧Row b l s n∧Digit b s (j+1)∧k=left d l n j
 | .tail | .outer => ∃ n,n < 11∧Row b l s n∧k=finalCost d l n
variable {b d : Bool} {s t : MachineState} {l n k j : Nat} {q : Tag}
theorem paid (h : inv b d q l s k) (_ : (contract b d).require q l s) :
   (contract b d).debit q l ≤ k + (contract b d).refill q l:=by
 apply Nat.le_add_right_of_le
 change hit (target d) q ≤ k
 by_cases deep : q = .inner
 · subst q
   obtain ⟨m,i,_,hi,_,_,rfl⟩:=h
   rw [← tight d m hi]
   exact Nat.le_add_right _ _
 by_cases last : q = .outer
 · subst q
   obtain ⟨m,_,_,rfl⟩:=h
   exact Nat.le_add_left _ _
 cases d <;> simp [target,hit,deep,last]
theorem Row.retain (x : Row b l s n) (ra : t.getReg (remReg b)=s.getReg (remReg b))
  (rb : t.getReg (widthReg b)=s.getReg (widthReg b)) : Row b l t n :=
 ⟨ra.trans x.1,rb.trans x.2⟩
theorem rw_ne (b : Bool) : remReg b ≠ widthReg b:=by cases b <;> decide
theorem dr_ne (b : Bool) : digitReg b ≠ remReg b:=by cases b <;> decide
theorem dw_ne (b : Bool) : digitReg b ≠ widthReg b:=by cases b <;> decide
@[simp] theorem skip_outside (d : Bool) : hit (target d) .outside=0:=by cases d <;> decide
@[simp] theorem skip_enter (d : Bool) : hit (target d) .enter=0:=by cases d <;> decide
@[simp] theorem skip_front (d : Bool) : hit (target d) .front=0:=by cases d <;> decide
@[simp] theorem skip_seed (d : Bool) : hit (target d) .seed=0:=by cases d <;> decide
@[simp] theorem skip_dec (d : Bool) : hit (target d) .dec=0:=by cases d <;> decide
@[simp] theorem skip_start (d : Bool) : hit (target d) .start=0:=by cases d <;> decide
@[simp] theorem skip_zeroD (d : Bool) : hit (target d) .zeroD=0:=by cases d <;> decide
@[simp] theorem skip_walk (d : Bool) : hit (target d) .walk=0:=by cases d <;> decide
@[simp] theorem skip_inc (d : Bool) : hit (target d) .inc=0:=by cases d <;> decide
@[simp] theorem skip_probe (d : Bool) : hit (target d) .probe=0:=by cases d <;> decide
@[simp] theorem skip_cmp (d : Bool) : hit (target d) .cmp=0:=by cases d <;> decide
@[simp] theorem skip_pass (d : Bool) : hit (target d) .pass=0:=by cases d <;> decide
@[simp] theorem skip_tail (d : Bool) : hit (target d) .tail=0:=by cases d <;> decide
end A156.Clock.Local.Unrank
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def q39 (f : Word):=rv64_mulhu f 0xd20d20d20d20d21#64 >>> (1:Nat)
def q135 (a : Word):=rv64_mulhu a 0x1e573ac901e573b#64
theorem q39_ok (f : Word) (small : f.toNat < 2^60) : (q39 f).toNat=f.toNat / 39:=by
 have eq:=reciprocal_of_lt f (m:=39) (a:=0) (b:=1) (C:=0xd20d20d20d20d21) (d:=7)
  (by decide) (by decide) (by decide) (by simp only [Nat.pow_zero,Nat.div_one]; omega)
 simpa only [q39,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using eq
theorem q135_ok (x : Word) (small : x.toNat < 2^60/39+1) :
  (q135 x).toNat=x.toNat / 135:=by
 have eq:=reciprocal_of_lt x (m:=135) (a:=0) (b:=0) (C:=0x1e573ac901e573b) (d:=29)
  (by decide) (by decide) (by decide) (by simp only [Nat.pow_zero,Nat.div_one]; omega)
 simpa only [q135,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using eq
def subtract32 (x y : Word):=(wordResult .sub (x.truncate 32) (y.truncate 32)).signExtend 64
def shl32 (x : Word) (n : Nat):=(x.setWidth 32 <<< n).signExtend 64
def shr32 (x : Word) (n : Nat):=(x.setWidth 32 >>> n).signExtend 64
theorem rem_ok (x q : Word) (n : Nat) (pos : 0 < n) (small : n ≤ 156)
   (correct : q.toNat=x.toNat/n) :
   (subtract32 x (q*word n)).toNat=x.toNat%n:=by
 have mul : (q*word n).toNat=x.toNat/n*n:=by
   rw [BitVec.toNat_mul,correct,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
       Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self x.toNat n) x.isLt)]
 have mod : (x-q*word n).toNat=x.toNat%n:=by
   rw [BitVec.toNat_sub,mul,@Nat.mod_eq_sub_div_mul x.toNat n]
   have hx:=x.isLt
   have le:=Nat.div_mul_le_self x.toNat n
   omega
 rw [subtract32,sub_word,sign_small,mod]
 rw [mod]
 exact Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) small
theorem sext32 (x : BitVec 32) (small : x.toNat < 2^31) :
  (x.signExtend 64).toNat=x.toNat:=by
 rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,
   decide_eq_false (by omega : ¬ 2^(32-1) ≤ x.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 exact Nat.mod_eq_of_lt (by omega)
theorem lsl_small (x : Word) (k : Nat) (small : x.toNat * 2^k < 2^31) :
  (shl32 x k).toNat=x.toNat * 2^k:=by
 have le:=Nat.le_mul_of_pos_right x.toNat (show 0 < 2^k by exact Nat.pow_pos (by decide))
 have eq : (x.setWidth 32 <<< k).toNat=x.toNat * 2^k:=by
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2^32),Nat.mod_eq_of_lt (by omega)]
 rw [shl32,sext32 _ (eq ▸ small),eq]
theorem lsr_small (x : Word) (k : Nat) (small : x.toNat < 2^31) :
  (shr32 x k).toNat=x.toNat / 2^k:=by
 have eq : (x.setWidth 32 >>> k).toNat=x.toNat / 2^k:=by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
 rw [shr32,sext32,eq]
 rw [eq]
 exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
theorem glue {a b : Nat} (k : Nat) (ha : a < 2^k) :
    a ||| (b * 2^k)=a + 2^k*b:=by
  rw [Nat.or_comm,Nat.mul_comm b,← Nat.two_pow_add_eq_or_of_lt ha,Nat.add_comm]
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
abbrev rOf (z : BitVec 256) := z.extractLsb' 0 64
abbrev hOf (z : BitVec 256) := z.extractLsb' 64 64
abbrev fOf (z : BitVec 256):=hOf z >>> (4:Nat)
abbrev splitOf (z : BitVec 256):=A156.Sampling.fields z.toNat
def slotX (r f : Word) :=
 (((r <<< (39:Nat)) >>> (57:Nat)) ||| shl32 (subtract32 f (q39 f * 39#64)) 7)
def slotY (r f : Word) :=
 (((r <<< (35:Nat)) >>> (60:Nat)) |||
  shl32 (subtract32 (q39 f) (q135 (q39 f) * 135#64)) 4)
theorem rOf_eq (z : BitVec 256) : (rOf z).toNat=(splitOf z).r % 2^64:=by
 rw [rOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
 dsimp only [splitOf,A156.Sampling.fields]
 rw [show (2:Nat)^68 = 2^64*16 by decide,Nat.mul_assoc,
     Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ (by decide)]
theorem fOf_eq (z : BitVec 256) : (fOf z).toNat=(splitOf z).v.f₁ := by
 rw [fOf,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 exact limb1 z
theorem fOf_small (z : BitVec 256) : (fOf z).toNat < 2^60:=by
 rw [fOf_eq]
 exact (field_bounds z).2.1
theorem slotXL (r : Word) :
  (((r <<< (39:Nat)) >>> (57:Nat))).toNat=r.toNat / 262144 % 128:=by
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 omega
theorem slotYL (r : Word) :
  (((r <<< (35:Nat)) >>> (60:Nat))).toNat=r.toNat / 33554432 % 16:=by
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 omega
theorem slotX_ok (z : BitVec 256) :
   (slotX (rOf z) (fOf z)).toNat=v1 (splitOf z):=by
 have a:=q39_ok (fOf z) (fOf_small z)
 have b:=rem_ok _ _ 39 (by decide) (by decide) a
 change (subtract32 (fOf z) (q39 (fOf z) * 39#64)).toNat=_ at b
 rw [slotX,BitVec.toNat_or,slotXL,lsl_small _ 7 (by rw [b];omega),b,rOf_eq,fOf_eq,
     glue 7 (by omega),v1]
 omega
theorem slotY_ok (z : BitVec 256) :
   (slotY (rOf z) (fOf z)).toNat=v3 (splitOf z):=by
 have bound:=fOf_small z
 have a:=q39_ok (fOf z) bound
 have b:=q135_ok (q39 (fOf z)) (by rw [a];omega)
 have c:=rem_ok _ _ 135 (by decide) (by decide) b
 change (subtract32 (q39 (fOf z)) (q135 (q39 (fOf z)) * 135#64)).toNat=_ at c
 rw [slotY,BitVec.toNat_or,slotYL,lsl_small _ 4 (by rw [c];omega),c,a,rOf_eq,fOf_eq,
     glue 4 (by omega),v3]
 omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def small5 (n : Word):=rv64_mulhu (n <<< (48:Nat)) 3435986944#64 >>> (18:Nat)
def small6 (n : Word):=rv64_mulhu (n <<< (48:Nat)) 2863333376#64 >>> (18:Nat)
def rem6 (n : Word):=n - small6 n * 6#64
theorem scale16 (n : Word) :
  (n <<< (48:Nat)).toNat=(n.toNat%65536) * 2^48:=by
 rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 change n.toNat * 2^48 % (65536 * 2^48)=_
 exact Nat.mul_mod_mul_right _ _ _
theorem small5_ok (n : Word) (small : n.toNat < 4800) : (small5 n).toNat=n.toNat / 5:=by
 rw [small5,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,scale16,
   show (3435986944#64).toNat=3435986944 by rfl,Nat.div_div_eq_div_mul]
 omega
theorem small6_ok (n : Word) (small : n.toNat%65536 < 600) :
  (small6 n).toNat=n.toNat%65536 / 6:=by
 rw [small6,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,scale16,
   show (2863333376#64).toNat=2863333376 by rfl,Nat.div_div_eq_div_mul]
 omega
theorem rem6_ok (n : Word) (small : n.toNat%65536 < 600) :
  (rem6 n).toNat%65536=n.toNat%65536%6:=by
 rw [rem6,BitVec.toNat_sub,BitVec.toNat_mul,small6_ok _ small,show (6#64).toNat=6 by rfl]
 omega
def nX (x : Word):=x + 60736#64
def nY (y : Word):=y + 0xfffffffffffff9e8#64
theorem nx_eq (x : Word) (lo : 4800 ≤ x.toNat) (hi : x.toNat < 4992) :
  (nX x).toNat % 65536=x.toNat - 4800:=by
 rw [nX,BitVec.toNat_add,show (60736#64).toNat=60736 by rfl]
 omega
theorem ny_eq (y : Word) (lo : 1560 ≤ y.toNat) (hi : y.toNat < 2160) :
  (nY y).toNat % 65536=y.toNat - 1560:=by
 rw [nY,BitVec.toNat_add,show (0xfffffffffffff9e8#64).toNat=0xfffffffffffff9e8 by rfl]
 omega
def bit3 (n : Word) : Word:=(if n.ult 3 then 1 else 0) ^^^ 1
theorem bit3_ok (n : Word) (small : n.toNat < 6) : (bit3 n).toNat=n.toNat/3:=by
 unfold bit3
 split
 · next h =>
   rw [BitVec.ult_iff_toNat_lt,show (3:Word).toNat=3 by rfl] at h
   rw [show ((1:Word) ^^^ 1).toNat=0 by decide]
   omega
 · next h =>
   rw [BitVec.ult_iff_toNat_lt,show (3:Word).toNat=3 by rfl] at h
   rw [show ((0:Word) ^^^ 1).toNat=1 by decide]
   omega
def residueX (x : Word):=rem6 (nX x) &&& 65535#64
def residueY (y : Word):=(rem6 (nY y) <<< (48:Nat)) >>> (48:Nat)
theorem residueX_ok (x : Word) (lo : 4800 ≤ x.toNat) (hi : x.toNat < 4992) :
   (residueX x).toNat=(x.toNat - 4800)%6:=by
 have a:=nx_eq _ lo hi
 rw [residueX,BitVec.toNat_and,show (65535#64).toNat = 2^16-1 by decide,
     Nat.and_two_pow_sub_one_eq_mod]
 exact (rem6_ok _ (by rw [a]; omega : (nX x).toNat%65536 < 600)).trans
   (congrArg (· % 6) a)
theorem residueY_ok (y : Word) (lo : 1560 ≤ y.toNat) (hi : y.toNat < 2160) :
  (residueY y).toNat=(y.toNat - 1560)%6:=by
 have a:=ny_eq _ lo hi
 rw [residueY,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,scale16,
  Nat.mul_div_cancel _ (by decide),rem6_ok _ (by rw [a];omega),a]
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def digestInit : SymState :=
 { SymState.init with regs:=SymState.init.regs.set .x2 (.c (word 0xfcd250)) }
shrincs_block put_digest:=pathRun {} verifyImage 0 104 0x10b4 digestInit
def digestState (s : MachineState):=put_digest.res.toState s
theorem digest_body (s : MachineState) (pc : s.pc=0x10b4) (sp : s.getReg .x2=word 0xfcd250) :
   Steps verifyImage s 103 103 (digestState s) ∧
   fetch verifyImage (digestState s)=some (.base .ECALL):=by
 have proof:=pathRun_sound {} verifyImage 0 s _ _ _ _ put_digest
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have eq : digestInit.toState s 0x10b4=s:=by
   unfold digestInit
   rw [← pc,← SymState.toState_setReg,SymState.init_toState]
   rw [setReg_of_ne _ _ (by decide)]
   apply MachineState.ext' <;> try rfl
   funext i
   change (if i = .x2 then word 0xfcd250 else s.regs i)=s.regs i
   split
   · subst i; exact sp.symm
   · rfl
 rw [eq] at proof
 exact ⟨proof.1,proof.2.2 rfl⟩
theorem digest_regs (s : MachineState) :
  (digestState s).pc=0x1250∧(digestState s).getReg .x2=word 0xfcd250 ∧
  (digestState s).getReg .x8=s.getReg .x8∧(digestState s).getReg .x5=0 ∧
  (digestState s).getReg .x10=word 0xfcd410∧(digestState s).getReg .x11=64 ∧
  (digestState s).getReg .x12=word 0xfcd3f0 :=
 ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem digest_admissible (s : MachineState) :
  hashArgumentsValid (digestState s)=true:=by
 obtain ⟨_,_,_,_,a,b,c⟩:=digest_regs s
 unfold hashArgumentsValid
 rw [a,b,c]
 decide +kernel
private theorem on_nil (P : Addr × E→ Prop) : (∀ x ∈ ([] : List (Addr × E)),P x) ↔ True:=by
 simp
theorem digest_protect (s : MachineState) :
  Entry.Outside 0xfcd410 0xfcd450 s (digestState s):=by
 apply Entry.framed put_digest.res
 simp only [put_digest.res,List.forall_mem_cons,on_nil,Addr.eval]
 decide +kernel
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem stack_init {pc : Word} {s : MachineState} (start : s.pc=pc)
    (sp : s.getReg .x2=word 0xfcd250) : digestInit.toState s pc=s:=by
  unfold digestInit
  rw [← start,← SymState.toState_setReg,SymState.init_toState]
  rw [setReg_of_ne _ _ (by decide)]
  apply MachineState.ext' <;> try rfl
  funext i
  change (if i = .x2 then word 0xfcd250 else s.regs i)=s.regs i
  split
  · subst i; exact sp.symm
  · rfl
theorem stack_path {stop pc : Word} {n : Nat} {r : Result}
    (path : pathRun {} verifyImage stop n pc digestInit=some r)
    {s : MachineState} (start : s.pc=pc) (sp : s.getReg .x2=word 0xfcd250)
    (valid : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(pathRun_sound {} verifyImage stop s _ _ _ _ path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [stack_init start sp] at proof
shrincs_block picks:=pathRun {} verifyImage 0x13b4 33 0x1334 digestInit
def atPicks (s : MachineState):=picks.res.toState s
theorem picks_steps {s : MachineState} (pc : s.pc=0x1334) (sp : s.getReg .x2=word 0xfcd250) :
    Steps verifyImage s 32 44 (atPicks s) :=
  stack_path picks pc sp (by change Oblig.all s [];trivial)
theorem nil_addr (P : Addr × E→ Prop) : (∀ x ∈ ([] : List (Addr × E)),P x) ↔ True:=by
 simp
theorem picks_mem (s : MachineState) :
  Entry.Outside 0xfcd2d8 0xfcd318 s (atPicks s):=by
 apply Entry.framed picks.res
 simp only [picks.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem picks_saved (s : MachineState) :
  (atPicks s).getMem (word 0xfcd2d8)=s.getReg .x6 ∧
  (atPicks s).getMem (word 0xfcd2e0)=s.getReg .x17 ∧
  (atPicks s).getMem (word 0xfcd2e8)=s.getReg .x16 ∧
  (atPicks s).getMem (word 0xfcd310) =
   StoreKind.w.merge (s.getMem (word 0xfcd310)) 0 ((s.getMem (word 0xfcd3f0)) &&& 511#64) :=
 ⟨rfl,rfl,rfl,rfl⟩
theorem coeff_bytes :
  bytesToWordLE ((verifyImage.data.drop (8*8)).take 8)=0xd20d20d20d20d21#64 ∧
  bytesToWordLE ((verifyImage.data.drop (8*22)).take 8)=0x1e573ac901e573b#64:=by
 decide +kernel
end A156.VerifyWalk.Paths
end
section
namespace A156.LinkedDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Data
open A156.Clock.Local.Entry A156.CodecMachine
theorem Outside.refl (lo hi : Nat) (s : MachineState) : Outside lo hi s s :=
 fun _ _=>rfl
theorem Outside.trans {lo hi : Nat} {s t u : MachineState}
    (h1 : Outside lo hi s t) (h2 : Outside lo hi t u) : Outside lo hi s u :=
  fun a ha=>(h2 a ha).trans (h1 a ha)
theorem Outside.mono {lo₁ hi₁ lo₂ hi₂ : Nat} {s t : MachineState}
    (h : Outside lo₁ hi₁ s t) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) : Outside lo₂ hi₂ s t :=
  fun a ha=>h a (by omega)
theorem Outside.setPC {lo hi : Nat} {s t : MachineState} (h : Outside lo hi s t) (pc : Word) :
    Outside lo hi s (t.setPC pc):=h
theorem Outside.setReg {lo hi : Nat} {s t : MachineState} (h : Outside lo hi s t) (r : Reg) (v : Word) :
    Outside lo hi s (t.setReg r v):=by
  intro a ha
  unfold MachineState.setReg
  split <;> exact h a ha
theorem Outside.setMem_self {lo hi : Nat} (s : MachineState) {a : Word}
    (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (v : Word) :
    Outside lo hi s (s.setMem a v):=by
  intro a' ha'
  have hne : a' ≠ a := by
    intro he; subst he; omega
  exact MachineState.getMem_setMem_ne hne
theorem alignToDword_bounds {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) :
    lo ≤ (alignToDword a).toNat∧(alignToDword a).toNat < hi:=by
  rw [alignToDword_toNat]
  omega
theorem alignToDword_outside {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {a : Word} (hout : a.toNat < lo∨hi ≤ a.toNat) :
    (alignToDword a).toNat < lo∨hi ≤ (alignToDword a).toNat:=by
  rw [alignToDword_toNat]
  omega
theorem Outside.setWord32_self {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    (s : MachineState) {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (v : BitVec 32) :
    Outside lo hi s (s.setWord32 a v):=by
  have hb:=alignToDword_bounds hlo8 hhi8 hlo hhi
  exact Outside.setMem_self s hb.1 hb.2 _
theorem Outside.setByte_self {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    (s : MachineState) {a : Word} (hlo : lo ≤ a.toNat) (hhi : a.toNat < hi) (b : BitVec 8) :
    Outside lo hi s (s.setByte a b):=by
  have hb:=alignToDword_bounds hlo8 hhi8 hlo hhi
  exact Outside.setMem_self s hb.1 hb.2 _
theorem Outside.getWord32 {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {s t : MachineState} (h : Outside lo hi s t) {a : Word}
    (hout : a.toNat < lo∨hi ≤ a.toNat) :
    t.getWord32 a=s.getWord32 a:=by
  simp only [MachineState.getWord32]
  rw [h (alignToDword a) (alignToDword_outside hlo8 hhi8 hout)]
theorem Outside.getByte {lo hi : Nat} (hlo8 : lo % 8=0) (hhi8 : hi % 8=0)
    {s t : MachineState} (h : Outside lo hi s t) {a : Word}
    (hout : a.toNat < lo∨hi ≤ a.toNat) :
    t.getByte a=s.getByte a:=by
  simp only [MachineState.getByte]
  rw [h (alignToDword a) (alignToDword_outside hlo8 hhi8 hout)]
private theorem mask32_getLsbD (k : Nat) (hk : k < 64) :
  (0xffffffff#64 : BitVec 64).getLsbD k=decide (k < 32):=by
 revert k; decide
private theorem mask8_getLsbD (k : Nat) (hk : k < 64) :
  (0xff#64 : BitVec 64).getLsbD k=decide (k < 8):=by
 revert k; decide
private theorem extractWord32_replaceWord32_eq (w : Word) (pos : Nat) (hpos : pos < 2) (v : BitVec 32) :
  extractWord32 (replaceWord32 w pos v) pos=v:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 32 + i < 64:=by omega
 have hsub : pos * 32 + i - pos * 32=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask32_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
private theorem extractWord32_replaceWord32_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 2) (hp2 : p2 < 2)
   (hne : p1 ≠ p2) (v : BitVec 32) :
   extractWord32 (replaceWord32 w p1 v) p2=extractWord32 w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 32 + i < 64:=by omega
 by_cases hle : p1 * 32 ≤ p2 * 32 + i
 · have hbig : 32 ≤ p2 * 32 + i - p1 * 32 := by omega
   have hv : v.getLsbD (p2 * 32 + i - p1 * 32)=false:=BitVec.getLsbD_of_ge v _ hbig
   have hm:=mask32_getLsbD (p2 * 32 + i - p1 * 32) (by omega)
   simp [hlt,show ¬ (p2 * 32 + i < p1 * 32) by omega,show ¬ (p2 * 32 + i - p1 * 32 < 32) by omega,hm,hv]
 · simp [hlt,show p2 * 32 + i < p1 * 32 by omega]
private theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (hpos : pos < 8) (b : BitVec 8) :
  extractByte (replaceByte w pos b) pos=b:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 8 + i < 64:=by omega
 have hsub : pos * 8 + i - pos * 8=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask8_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
private theorem extractByte_replaceByte_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 8) (hp2 : p2 < 8)
   (hne : p1 ≠ p2) (b : BitVec 8) :
   extractByte (replaceByte w p1 b) p2=extractByte w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractByte,replaceByte,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 8 + i < 64:=by omega
 by_cases hle : p1 * 8 ≤ p2 * 8 + i
 · have hbig : 8 ≤ p2 * 8 + i - p1 * 8 := by omega
   have hb : b.getLsbD (p2 * 8 + i - p1 * 8)=false:=BitVec.getLsbD_of_ge b _ hbig
   have hm:=mask8_getLsbD (p2 * 8 + i - p1 * 8) (by omega)
   simp [hlt,show ¬ (p2 * 8 + i < p1 * 8) by omega,show ¬ (p2 * 8 + i - p1 * 8 < 8) by omega,hm,hb]
 · simp [hlt,show p2 * 8 + i < p1 * 8 by omega]
private theorem extractWord32_replaceByte_disjoint (w : Word) (bp wp : Nat)
   (hbp : bp < 8) (hwp : wp < 2) (hdisj : bp / 4 ≠ wp) (b : BitVec 8) :
   extractWord32 (replaceByte w bp b) wp=extractWord32 w wp:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractWord32,replaceByte,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : wp * 32 + i < 64:=by omega
 by_cases hle : bp * 8 ≤ wp * 32 + i
 · have hbig : 8 ≤ wp * 32 + i - bp * 8 := by omega
   have hb : b.getLsbD (wp * 32 + i - bp * 8)=false:=BitVec.getLsbD_of_ge b _ hbig
   have hm:=mask8_getLsbD (wp * 32 + i - bp * 8) (by omega)
   simp [hlt,show ¬ (wp * 32 + i < bp * 8) by omega,show ¬ (wp * 32 + i - bp * 8 < 8) by omega,hm,hb]
 · simp [hlt,show wp * 32 + i < bp * 8 by omega]
theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
  (s.setWord32 a v).getWord32 a=v:=by
 simp only [MachineState.getWord32,MachineState.setWord32,MachineState.getMem_setMem_eq]
 apply extractWord32_replaceWord32_eq
 rw [byteOffset_eq]; omega
theorem getWord32_setWord32_ne (s : MachineState) {a a' : Word}
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (hne : a ≠ a') (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  simp only [MachineState.getWord32,MachineState.setWord32]
  by_cases hwa : alignToDword a' = alignToDword a
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractWord32_replaceWord32_ne
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · intro hpos
      apply hne
      apply BitVec.eq_of_toNat_eq
      have hal : (alignToDword a').toNat=(alignToDword a).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq] at hpos
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem getByte_setByte_eq (s : MachineState) (a : Word) (b : BitVec 8) :
  (s.setByte a b).getByte a=b:=by
 simp only [MachineState.getByte,MachineState.setByte,MachineState.getMem_setMem_eq]
 apply extractByte_replaceByte_eq
 rw [byteOffset_eq]; omega
theorem getByte_setByte_ne (s : MachineState) {a a' : Word} (hne : a ≠ a') (b : BitVec 8) :
    (s.setByte a b).getByte a' = s.getByte a' := by
  simp only [MachineState.getByte,MachineState.setByte]
  by_cases hwa : alignToDword a' = alignToDword a
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractByte_replaceByte_ne
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · intro hpos
      apply hne
      apply BitVec.eq_of_toNat_eq
      have hal : (alignToDword a').toNat=(alignToDword a).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq] at hpos
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem getWord32_setByte_disjoint (s : MachineState) {a b : Word}
    (ha : a.toNat % 4=0) (hdisj : b.toNat < a.toNat∨a.toNat + 4 ≤ b.toNat) (x : BitVec 8) :
    (s.setByte b x).getWord32 a=s.getWord32 a:=by
  simp only [MachineState.getWord32,MachineState.setByte]
  by_cases hwa : alignToDword a=alignToDword b
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractWord32_replaceByte_disjoint
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · have hal : (alignToDword a).toNat=(alignToDword b).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq]
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem data_at_before_read (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2747) (k : Nat) (hk : 8 * k < 203136) :
  (before_read key sign m pk sig).getMem (word (0xfce680 + 8 * k)) =
   bytesToWordLE ((verifyImage.data.drop (8 * k)).take 8):=by
 let s:=start key sign m pk sig
 have hpc : s.pc=4096:=entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 have hsp : s.getReg .x2=word 0xfce680:=stack key sign m pk sig
 have hp:=prologue s hpc hsp
 have hcall:=call_regs s hsp
 have hd:=decoder (call s) hcall.pc hcall.sp
 have hge : 0xfce680 ≤ (word (0xfce680 + 8 * k)).toNat:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
 have h1 : (before_read key sign m pk sig).getMem (word (0xfce680 + 8 * k)) =
   (call s).getMem (word (0xfce680 + 8 * k)) :=
  hd.2 _ (Or.inr (by omega))
 have h2 : (call s).getMem (word (0xfce680 + 8 * k))=s.getMem (word (0xfce680 + 8 * k)) :=
  hp.2 _ (Or.inr hge)
 rw [h1,h2]
 exact at_start key sign m pk sig k hk
def decodeDataWord (k : Nat) : Word :=
 match k with
 | 1=>0x1555555555555556#64
 | 3=>0x0084289a7bffffff#64
 | 4=>0x4bda12f684bda130#64
 | 7=>0x2000000000000000#64
 | 9=>0x2641ceccbd89cc2e#64
 | 10=>0xe38e38e38e38e38f#64
 | 11=>0x0924924924924925#64
 | 12=>0xe58ad8cc713ac911#64
 | 13=>0x0147ae147ae147af#64
 | 14=>0x4000000000000000#64
 | 15=>0x1c71c71c71c71c72#64
 | 18=>0xddebbc99a7785564#64
 | 21=>0xe810e2e88ed592b5#64
 | 25=>0xad602b580ad602b6#64
 | 28=>0x93f27dbbc4fae398#64
 | _=>0#64
def decodeDataIndices : List Nat:=[1,3,4,7,9,10,11,12,13,14,15,18,21,25,28]
theorem decodeDataWord_eq :
  ∀ k ∈ decodeDataIndices,
   bytesToWordLE ((verifyImage.data.drop (8 * k)).take 8)=decodeDataWord k:=by
 decide +kernel
def DecodeConsts (s : MachineState) : Prop :=
 ∀ k ∈ decodeDataIndices,s.getMem (word (0xfce680 + 8 * k))=decodeDataWord k
theorem decodeConsts_at_before_read (key sign : Image) (m : ShrincsGolf.Message)
  (pk : PublicKey) (sig : Bytes 2747) :
  DecodeConsts (before_read key sign m pk sig):=by
 intro k hk
 have hlt : 8 * k < 203136:=by
  simp only [decodeDataIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
  omega
 rw [data_at_before_read key sign m pk sig k hlt]
 exact decodeDataWord_eq k hk
theorem DecodeConsts.keep {s t : MachineState} (h : DecodeConsts s)
    {lo hi : Nat} (out : Outside lo hi s t) (hhi : hi ≤ 0xfce680) : DecodeConsts t:=by
  intro k hk
  have hlt : 8 * k < 203136:=by
    simp only [decodeDataIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
    omega
  rw [out _ (Or.inr (by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega))]
  exact h k hk
structure SavedCallee (s : MachineState) (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word) : Prop where
 s0 : s.getMem (word 0xfcd248)=s0v
 s1 : s.getMem (word 0xfcd240)=s1v
 s2 : s.getMem (word 0xfcd238)=s2v
 s3 : s.getMem (word 0xfcd230)=s3v
 s4 : s.getMem (word 0xfcd228)=s4v
 s5 : s.getMem (word 0xfcd220)=s5v
 s6 : s.getMem (word 0xfcd218)=s6v
 s7 : s.getMem (word 0xfcd210)=s7v
 s8 : s.getMem (word 0xfcd208)=s8v
 s9 : s.getMem (word 0xfcd200)=s9v
theorem SavedCallee.keep {s t : MachineState} {s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v : Word}
    (h : SavedCallee s s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v)
    {lo hi : Nat} (out : Outside lo hi s t) (hdisj : hi ≤ 0xfcd200∨0xfcd250 ≤ lo) :
    SavedCallee t s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v:=by
  have hk : ∀ a : Nat,0xfcd200 ≤ a→ a < 0xfcd250→ t.getMem (word a)=s.getMem (word a):=by
    intro a ha1 ha2
    apply out
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨(hk 0xfcd248 (by omega) (by omega)).trans h.s0,
         (hk 0xfcd240 (by omega) (by omega)).trans h.s1,
         (hk 0xfcd238 (by omega) (by omega)).trans h.s2,
         (hk 0xfcd230 (by omega) (by omega)).trans h.s3,
         (hk 0xfcd228 (by omega) (by omega)).trans h.s4,
         (hk 0xfcd220 (by omega) (by omega)).trans h.s5,
         (hk 0xfcd218 (by omega) (by omega)).trans h.s6,
         (hk 0xfcd210 (by omega) (by omega)).trans h.s7,
         (hk 0xfcd208 (by omega) (by omega)).trans h.s8,
         (hk 0xfcd200 (by omega) (by omega)).trans h.s9⟩
private theorem memEval_to_read_eq (c : MachineState) (hsp : c.getReg .x2=word 0xfcd250) :
  (prep c).getMem (word 0xfcd248)=c.getReg .x8 ∧
  (prep c).getMem (word 0xfcd240)=c.getReg .x9 ∧
  (prep c).getMem (word 0xfcd238)=c.getReg .x18 ∧
  (prep c).getMem (word 0xfcd230)=c.getReg .x19 ∧
  (prep c).getMem (word 0xfcd228)=c.getReg .x20 ∧
  (prep c).getMem (word 0xfcd220)=c.getReg .x21 ∧
  (prep c).getMem (word 0xfcd218)=c.getReg .x22 ∧
  (prep c).getMem (word 0xfcd210)=c.getReg .x23 ∧
  (prep c).getMem (word 0xfcd208)=c.getReg .x24 ∧
  (prep c).getMem (word 0xfcd200)=c.getReg .x25:=by
 have step (a : Word) : (prep c).getMem a =
  if a=word 0xfcd200 then c.getReg .x25
  else if a=word 0xfcd208 then c.getReg .x24
  else if a=word 0xfcd210 then c.getReg .x23
  else if a=word 0xfcd218 then c.getReg .x22
  else if a=word 0xfcd220 then c.getReg .x21
  else if a=word 0xfcd228 then c.getReg .x20
  else if a=word 0xfcd230 then c.getReg .x19
  else if a=word 0xfcd238 then c.getReg .x18
  else if a=word 0xfcd240 then c.getReg .x9
  else if a=word 0xfcd248 then c.getReg .x8
  else c.getMem a:=by
  change memEval c to_read.res.st.mem a=_
  simp only [to_read.res,memEval,Addr.eval,E.eval,hsp,word]
  rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals (rw [step]; simp only [word]; rfl)
private theorem savedCallee_prep (c : MachineState) (hsp : c.getReg .x2=word 0xfcd250)
   (hs0 : c.getReg .x8=word 0xfcd450) :
   SavedCallee (prep c)
     (word 0xfcd450) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
     (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25):=by
 have hm:=memEval_to_read_eq c hsp
 exact ⟨hm.1.trans hs0,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,
        hm.2.2.2.2.2.1,hm.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.1,hm.2.2.2.2.2.2.2.2.2⟩
theorem savedCallee_at_before_read (key sign : Image) (m : ShrincsGolf.Message)
  (pk : PublicKey) (sig : Bytes 2747) :
  let c:=call (start key sign m pk sig)
  SavedCallee (before_read key sign m pk sig)
   (word 0xfcd450) (c.getReg .x9) (c.getReg .x18) (c.getReg .x19) (c.getReg .x20)
   (c.getReg .x21) (c.getReg .x22) (c.getReg .x23) (c.getReg .x24) (c.getReg .x25):=by
 have hc:=call_regs (start key sign m pk sig) (stack key sign m pk sig)
 exact savedCallee_prep _ hc.sp hc.s0
structure MemWire (s : MachineState) (w : WireABI) : Prop where
 salt0 : s.getMem (word 0xfcd450)=w.salt0.toBitVec
 salt1 : s.getMem (word 0xfcd458)=w.salt1.toBitVec
 chainLo : ∀ k : Fin 132,s.getMem (word (0xfcd460 + 24 * k.val))=(w.chain k).lo.toBitVec
 chainHi : ∀ k : Fin 132,s.getMem (word (0xfcd468 + 24 * k.val))=(w.chain k).hi.toBitVec
 chainTop : ∀ k : Fin 132,s.getMem (word (0xfcd470 + 24 * k.val))=(w.chain k).top.toBitVec
 stream : ∀ i : Fin 66,s.getMem (word (0xfce0c0 + 8 * i.val))=(w.stream i).toBitVec
 matched : ∀ i : Fin 36,s.getByte (word (0xfce2d0 + i.val))=(w.matched i).toBitVec
 nonce : ∀ i : Fin 5,s.getByte (word (0xfce2f4 + i.val))=(w.nonce i).toBitVec
 quotLo : ∀ j : Fin 5,s.getMem (word (0xfce300 + 16 * j.val))=(w.quotLo j).toBitVec
 quotHi : ∀ j : Fin 5,s.getMem (word (0xfce308 + 16 * j.val))=(w.quotHi j).toBitVec
theorem Steps.trans_eq {s t u : MachineState} {n₁ c₁ n₂ c₂ n c : Nat}
    (h1 : Steps verifyImage s n₁ c₁ t) (h2 : Steps verifyImage t n₂ c₂ u)
    (hn : n₁ + n₂ = n) (hc : c₁ + c₂ = c) :
    Steps verifyImage s n c u :=
  Steps.of_eq (h1.trans h2) hn hc
theorem stored_sig_word (s : MachineState) (sig : Bytes 2747) (h : Stored s 80 sig)
  (i : Nat) (hi : i < 687) :
  accessValid (word (80 + 4 * i)) 4=true ∧
  (s.getWord32 (word (80 + 4 * i))).toNat=srcWord (Codec.emit sig) i:=by
 have hl:=h.limb (by decide) (by decide) i (by omega)
 have hlen : (Codec.emit sig).length=2747:=Codec.octets_length _ _
 have he:=Codec.load_value (Codec.emit sig) hlen
 rw [Codec.load_emit] at he
 refine ⟨hl.1,?_⟩
 rw [hl.2,he,srcWord_eq_limb (Codec.emit sig) i]
theorem word_toNat {n : Nat} (h : n < 2 ^ 64) : (word n).toNat=n:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
theorem word_add_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a + b < 2 ^ 64) :
    word a + word b=word (a + b):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,word_toNat ha,word_toNat hb,word_toNat hab,Nat.mod_eq_of_lt hab]
theorem word_ne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    word a ≠ word b:=by
  intro he
  have:=congrArg BitVec.toNat he
  rw [word_toNat ha,word_toNat hb] at this
  exact hne this
theorem truncate_signExtend_32 (w : BitVec 32) :
  BitVec.truncate 32 (BitVec.signExtend 64 w)=w:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,
  hi,decide_true,Bool.true_and,show i < 64 by omega,↓reduceIte]
theorem getReg_setPC (s : MachineState) (pc : Word) (r : Reg) :
  (s.setPC pc).getReg r=s.getReg r:=rfl
theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
  (s.setMem a v).getReg r=s.getReg r:=rfl
theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
  (s.setWord32 a v).getReg r=s.getReg r:=rfl
theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
  (s.setByte a b).getReg r=s.getReg r:=rfl
theorem getReg_setReg_self (s : MachineState) {r : Reg} (hr : r ≠ .x0) (v : Word) :
    (s.setReg r v).getReg r=v:=by
  unfold MachineState.setReg MachineState.getReg
  split
  · exact absurd rfl hr
  · simp
theorem getReg_setReg_ne (s : MachineState) {r r' : Reg} (hne : r ≠ r') (v : Word) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  unfold MachineState.setReg MachineState.getReg
  split
  · rfl
  · split
    · rfl
    · simp [hne.symm]
theorem step_word {s t : MachineState} {pc : Word} {w : BitVec 32} {m : Micro} {c : Nat}
    (hpc : s.pc=pc)
    (hlo : 0x1000 ≤ pc.toNat) (hal : pc.toNat % 4=0)
    (hcode : verifyImage.code[(pc.toNat - 0x1000) / 4]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  cases hd : decodeInstruction w with
  | none=>rw [hd] at hdec; cases hdec
  | some i =>
    rw [hd] at hdec
    cases hc : classify i with
    | none=>simp [hc] at hdec
    | some m' =>
      simp only [Option.bind_some,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hdec
      obtain ⟨rfl,rfl⟩:=hdec
      have hf : fetch verifyImage s=some i:=by
        unfold fetch
        rw [hpc,if_pos ⟨hlo,hal⟩,hcode]
        exact hd
      have hos : ordinaryStep s i=some t:=(classify_sound hc s).trans hm
      exact Steps.of_eq (Steps.step hf hos (Steps.refl t)) rfl (Nat.add_zero _)
theorem accessValid_word {a w : Nat} (ha : a + w ≤ MEMORY_BYTES) (hal : a % w=0) :
    accessValid (word a) w=true:=by
  have hlt : a < 2 ^ 64:=by unfold MEMORY_BYTES at ha; omega
  simp only [accessValid,rangeValid,word_toNat hlt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ha,hal⟩
end A156.LinkedDecode
end
section
namespace A156.LinkedDecode.Fetch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Data A156.Clock.Local.Entry A156.LinkedDecode
theorem _root_.A156.LinkedDecode.getReg_setReg_ite (s : MachineState) (r r' : Reg) (v : Word) :
   (s.setReg r v).getReg r' = if r' = .x0 then 0 else if r' = r then v else s.getReg r' := by
 by_cases h0 : r' = .x0
 · subst h0; simp [MachineState.getReg]
 · by_cases he : r' = r
   · subst he; rw [if_neg h0,if_pos rfl,getReg_setReg_self s h0 v]
   · rw [if_neg h0,if_neg he,getReg_setReg_ne s (Ne.symm he) v]
def decodeSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x0192d29b#32,0x00731313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x0e076803#32,0x00000613#32,0x01985813#32,0x15012623#32,0x0a810813#32,0x000038b7#32,0x9178889b#32,
 0x00fce2b7#32,0x7282b283#32,0x234ce337#32,0x10030313#32,0xac599e37#32,0xa85e0e13#32,0x020e1e13#32,0x00006eb7#32,
 0xf10e8e93#32,0x00001f37#32,0xd21f0f1b#32,0x09c00f93#32,0x00410413#32,0x46b524b7#32,0x52348493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01dada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x032c5c13#32,0x03ec0c33#32,
 0x011c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x032ad993#32,
 0x03e989b3#32,0x0119d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1788893#32,0xf5261ee3#32,0x0b412803#32,0x00100613#32,0x46081063#32,0x0ac16803#32,0x0b012883#32,
 0x00fce2b7#32,0x6982b283#32,0x02089893#32,0x0108e833#32,0x4502e263#32,0x00fce637#32,0x6f063603#32,0x02c83633#32,
 0x00165613#32,0x00800893#32,0x00fce2b7#32,0x6b82b283#32,0x03160333#32,0x4068033b#32,0x22668a23#32,0x02563333#32,
 0x00fcee37#32,0x6f8e3e03#32,0x03130333#32,0x4066063b#32,0x22c68aa3#32,0x00685613#32,0x40c60333#32,0x00135313#32,
 0x00c30633#32,0x00900893#32,0x03c632b3#32,0x031288b3#32,0x4116063b#32,0x00fce8b7#32,0x6d08b883#32,0x00fce2b7#32,
 0x6882b283#32,0x22c68b23#32,0x03183633#32,0x00965613#32,0x025638b3#32,0x00c00293#32,0x025882b3#32,0x4056063b#32,
 0x00fce8b7#32,0x6a08b883#32,0x00fce2b7#32,0x6d82b283#32,0x22c68ba3#32,0x03183633#32,0x00b65613#32,0x025638b3#32,
 0x01c00293#32,0x025888b3#32,0x4116063b#32,0x00fce8b7#32,0x7488b883#32,0x00fce2b7#32,0x7102b283#32,0x22c68c23#32,
 0x03183633#32,0x01165613#32,0x025838b3#32,0x0198d893#32,0x02089293#32,0xaaaab337#32,0xaab30313#32,0x02031313#32,
 0x0262b2b3#32,0x0272d293#32,0x00fce337#32,0x76033e03#32,0x0c000e93#32,0x03d282b3#32,0x4058833b#32,0x03c838b3#32,
 0x0208d893#32,0x634c02b7#32,0x6352829b#32,0x025882b3#32,0x0262d293#32,0x00fcee37#32,0x6e0e3e03#32,0x0a500f13#32,
 0x03e282b3#32,0x405882bb#32,0x03c838b3#32,0x0288d893#32,0x03089e13#32,0x0aaabf37#32,0x03ee3e33#32,0x013e5e13#32,
 0x03de0e33#32,0x41c888b3#32,0x00010e37#32,0xfffe0e13#32,0x01c8f8b3#32,0x21068e13#32,0x08810e93#32,0x6a538393#32,
 0x000ecf03#32,0x01ee0023#32,0x001e0e13#32,0x001e8e93#32,0xfe7e18e3#32,0x00fce3b7#32,0x6e83b383#32,0x027633b3#32,
 0x0c800e13#32,0x00452e83#32,0x03c383b3#32,0x00056e03#32,0x407603b3#32,0x020e9e93#32,0x00c52603#32,0x01ceee33#32,
 0x00856e83#32,0x01c5b023#32,0x03f61613#32,0x01f65613#32,0x01d66633#32,0x00c5b423#32,0x02058593#32,0x00410613#32,
 0x0a100e13#32,0x08810e93#32,0x02000f13#32,0x0380006f#32,0x00064403#32,0x00749493#32,0x0074d493#32,0xfff5b823#32,
 0x03941f93#32,0x009fefb3#32,0xfff5bc23#32,0x00745413#32,0x0085b023#32,0x00160613#32,0x01858593#32,0x079e0e13#32,
 0x07d60e63#32,0xfc0e0413#32,0x00545f9b#32,0x002f9f93#32,0x01f50933#32,0x00096f83#32,0x00496983#32,0x01f47413#32,
 0x008fdfb3#32,0x408f04b3#32,0x009999b3#32,0x01f9efb3#32,0x00040a63#32,0x00896903#32,0x408009bb#32,0x01391933#32,
 0x01f96fb3#32,0x005e591b#32,0x00291913#32,0x01250933#32,0x00096983#32,0x00496a03#32,0x0089d9b3#32,0x009a14b3#32,
 0x0134e4b3#32,0xf60406e3#32,0x00896903#32,0x4080043b#32,0x00891433#32,0x009464b3#32,0xf59ff06f#32,0x7e050513#32,
 0x1e178593#32,0x00068613#32,0x00052783#32,0xffc56e03#32,0xff856e83#32,0x03b79793#32,0x01be1e13#32,0x005ede93#32,
 0x01de6e33#32,0x01c7e7b3#32,0x00f63023#32,0x00850513#32,0x00860613#32,0xfcb51ae3#32,0x00000613#32,0x00fce537#32,
 0x6c853503#32,0x00076583#32,0x00476783#32,0x00585813#32,0x02a83533#32,0x0055d593#32,0x03b79813#32,0x02085813#32,
 0x00b865b3#32,0x20b6b023#32,0x00876583#32,0x2006b423#32,0x00c76803#32,0x0057d793#32,0x01b59593#32,0x00f5e5b3#32,
 0x03b81793#32,0x00b7e5b3#32,0x24b6b023#32,0x01076583#32,0x02781793#32,0x02c7d793#32,0x01439393#32,0x0077e7b3#32,
 0x01476383#32,0x24f6b423#32,0x01985793#32,0x00759593#32,0x00f5e5b3#32,0x02739793#32,0x00b7e5b3#32,0x01876783#32,
 0x24b6b823#32,0x01c76583#32,0x0193d813#32,0x00779793#32,0x0107e7b3#32,0x03f59813#32,0x01885813#32,0x00f867b3#32,
 0x02831313#32,0x0067e7b3#32,0x02076803#32,0x24f6bc23#32,0x02476783#32,0x0015d593#32,0x01f81813#32,0x00b865b3#32,
 0x03f79813#32,0x02876303#32,0x00b865b3#32,0x26b6b023#32,0x0017d793#32,0x03731593#32,0x0185d593#32,0x02829293#32,
 0x0057e7b3#32,0x00f5e5b3#32,0x02c76783#32,0x26b6b423#32,0x03076583#32,0x00935813#32,0x01779793#32,0x0107e7b3#32,
 0x03759813#32,0x03476283#32,0x00f867b3#32,0x26f6b823#32,0x0095d593#32,0x02f29793#32,0x0187d793#32,0x02889893#32,
 0x0115e5b3#32,0x00b7e5b3#32,0x03876783#32,0x26b6bc23#32,0x03c76583#32,0x0112d813#32,0x00f79793#32,0x0107e7b3#32,
 0x02f59813#32,0x04072703#32,0x00f867b3#32,0x28f6b023#32,0x0115d593#32,0x02771713#32,0x01875713#32,0x00b765b3#32,
 0x07fff737#32,0x01c71713#32,0x00e57533#32,0x00a5e533#32,0x28a6b423#32,0x00060513#32,0x19813403#32,0x19013483#32,
 0x18813903#32,0x18013983#32,0x17813a03#32,0x17013a83#32,0x16813b03#32,0x16013b83#32,0x15813c03#32,0x15013c83#32,
 0x1a010113#32,0xd5cfd06f#32
]
theorem decodeSlice_length : decodeSlice.length=370:=rfl
theorem verifyImage_decodeSlice : (verifyImage.code.drop 2385).take 370=decodeSlice:=by
 decide +kernel
attribute [local irreducible] verifyImage
theorem codeAt_decodeSlice : CodeAt verifyImage 0x3544#64 decodeSlice:=by
 refine ⟨by decide,by decide,by rw [decodeSlice_length]; decide,?_⟩
 change decodeSlice <+: verifyImage.code.drop 2385
 rw [← verifyImage_decodeSlice]
 exact List.take_prefix 370 (verifyImage.code.drop 2385)
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 370) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((decodeSlice.drop off).take len):=by
 have hlen : ((decodeSlice.drop off).take len).length=len:=by
  simp [decodeSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : decodeSlice <+: verifyImage.code.drop 2385:=codeAt_decodeSlice.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=decodeSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [decodeSlice_length]; omega)]
 rw [hdrop]
 have htake : (decodeSlice.drop off).take len <+: decodeSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
theorem verifyImage_code_at (off : Nat) (hoff : off < 370) :
  verifyImage.code[2385 + off]? = decodeSlice[off]? := by
 have hpref : decodeSlice <+: verifyImage.code.drop 2385:=codeAt_decodeSlice.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [decodeSlice_length]; omega)]
theorem step_decode {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 370)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : decodeSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at off hoff,hw]
def slice_stage2_setup : List (BitVec 32):=(decodeSlice.drop 13).take 20
theorem codeAt_stage2_setup : CodeAt verifyImage 0x3578#64 slice_stage2_setup:=codeAt_sub 13 20 (by decide)
shrincs_block blk_stage2_setup:=symRun {} slice_stage2_setup 0x3578#64 20
def slice_stage4a : List (BitVec 32):=(decodeSlice.drop 85).take 29
shrincs_block blk_stage4a:=symRun { noAlias:=true } slice_stage4a 0x3698#64 29
def slice_stage4b : List (BitVec 32):=(decodeSlice.drop 114).take 33
shrincs_block blk_stage4b:=symRun { noAlias:=true } slice_stage4b 0x370c#64 33
def slice_stage4c : List (BitVec 32):=(decodeSlice.drop 147).take 26
shrincs_block blk_stage4c:=symRun {} slice_stage4c 0x3790#64 26
def slice_stage6_pre : List (BitVec 32):=(decodeSlice.drop 181).take 23
shrincs_block blk_stage6_pre:=symRun { noAlias:=true } slice_stage6_pre 0x3818#64 23
def slice_stage8a : List (BitVec 32):=(decodeSlice.drop 262).take 35
shrincs_block blk_stage8a:=symRun { noAlias:=true } slice_stage8a 0x395c#64 35
def slice_stage8b : List (BitVec 32):=(decodeSlice.drop 297).take 31
shrincs_block blk_stage8b:=symRun { noAlias:=true } slice_stage8b 0x39e8#64 31
def slice_stage8c : List (BitVec 32):=(decodeSlice.drop 328).take 29
shrincs_block blk_stage8c:=symRun { noAlias:=true } slice_stage8c 0x3a64#64 29
def slice_epilogue : List (BitVec 32):=(decodeSlice.drop 357).take 13
theorem codeAt_epilogue : CodeAt verifyImage 0x3ad8#64 slice_epilogue:=codeAt_sub 357 13 (by decide)
shrincs_block blk_epilogue:=symRun {} slice_epilogue 0x3ad8#64 13
end A156.LinkedDecode.Fetch
end
section
namespace A156.LinkedDecode.Stage1
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Clock.Local.Data
open A156.Clock.Local.Entry A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch
attribute [local irreducible] verifyImage
private theorem combine_limb_toNat (w0 w1 : BitVec 32) :
   let t0 : Word:=(wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 25#64)).signExtend 64
   let t1 : Word:=(w1.signExtend 64) <<< 7
   ((t1 ||| t0).truncate 32).toNat=w0.toNat / 2 ^ 25 + 128 * (w1.toNat % 2 ^ 25):=by
 have ht0 : wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 25#64)=w0 >>> 25:=by
   rw [truncate_signExtend_32]
   rfl
 dsimp only
 rw [ht0]
 have hw0 : (w0 >>> 25).toNat=w0.toNat / 2 ^ 25:=by
   rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have hw0_lt : w0.toNat / 2 ^ 25 < 2 ^ 7:=by
   have:=w0.isLt; omega
 have h2 : (((w1.signExtend 64) <<< 7) ||| (w0 >>> 25).signExtend 64).truncate 32 =
     (w1 <<< 7) ||| (w0 >>> 25):=by
   apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_or,
     BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,
     hi,decide_true,Bool.true_and,show i < 64 by omega,↓reduceIte]
   by_cases h3 : i < 7
   · simp [h3]
   · simp [h3,show i - 7 < 32 by omega,show i - 7 < 64 by omega]
 rw [h2,BitVec.toNat_or]
 have hsh : (w1 <<< 7).toNat=(w1.toNat % 2 ^ 25) * 128:=by
   rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
   have:=w1.isLt
   omega
 rw [hsh,hw0,Nat.or_comm]
 have hdisj : (w0.toNat / 2 ^ 25) ||| ((w1.toNat % 2 ^ 25) * 2 ^ 7) =
     w0.toNat / 2 ^ 25 + (w1.toNat % 2 ^ 25) * 2 ^ 7 :=
   nat_or_mul_two_pow hw0_lt
 change (w0.toNat / 2 ^ 25) ||| ((w1.toNat % 2 ^ 25) * 2 ^ 7)=_
 rw [hdisj,show (2 : Nat) ^ 7=128 from rfl,Nat.mul_comm 128 (w1.toNat % 2 ^ 25)]
private theorem initLimbs_getD_lt40 (src : Nat→ Nat) {i : Nat} (hi : i < 40) :
    (initLimbs src).getD i 0=src (646 + i) / 2 ^ 25 + 128 * (src (647 + i) % 2 ^ 25):=by
  unfold initLimbs
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp; omega)]
  simp [hi]
private theorem initLimbs_getD_40 (src : Nat→ Nat) :
  (initLimbs src).getD 40 0=src 686 / 2 ^ 25:=by
 unfold initLimbs
 rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
 simp
structure LoopInv (s0 : MachineState) (sig : Bytes 2747) (k : Nat) (s : MachineState) : Prop where
 pc : s.pc=if k < 40 then 0x3544#64 else 0x3568#64
 sp : s.getReg .x2=word 0xfcd0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfcdc4f
 s0r : s.getReg .x8=word 0xfcd450
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfcd450
 a2 : s.getReg .x12=word (2668 + 4 * k)
 a3 : s.getReg .x13=word 0xfce0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word 2828
 a7 : s.getReg .x17=word (0xfcd15c + 4 * k)
 out : Outside 0xfcd158 0xfcd200 s0 s
 vals : ∀ i < k,(s.getWord32 (word (0xfcd15c + 4 * i))).toNat =
          (initLimbs (srcWord (Codec.emit sig))).getD i 0
private theorem loop_step {s0 s : MachineState} {sig : Bytes 2747}
    (hsig : Stored s0 80 sig) {k : Nat} (hk : k < 40) (inv : LoopInv s0 sig k s) :
    ∃ t,Steps verifyImage s 9 9 t∧LoopInv s0 sig (k + 1) t:=by
  have hpc0 : s.pc=word (0x3544 + 4 * 0):=by rw [inv.pc,if_pos hk]; rfl
  have hs_sig : Stored s 80 sig :=
    hsig.keep (fun j hj=>inv.out _ (Or.inl (by rw [word_toNat (by omega)]; omega)))
  have hneg4 : (-4#64 : Word).toNat=2 ^ 64 - 4:=rfl
  have hw0_eq : s.getReg .x12 + (-4#64)=word (80 + 4 * (646 + k)):=by
    rw [inv.a2]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,word_toNat (by omega),hneg4,word_toNat (by omega)]
    omega
  have hw1_eq : s.getReg .x12 + 0#64=word (80 + 4 * (647 + k)):=by
    rw [inv.a2,BitVec.add_zero]; congr 1; omega
  have hdst_eq : s.getReg .x17 + 0#64=word (0xfcd15c + 4 * k):=by
    rw [inv.a7,BitVec.add_zero]
  have hsig0:=stored_sig_word s sig hs_sig (646 + k) (by omega)
  have hsig1:=stored_sig_word s sig hs_sig (647 + k) (by omega)
  have hvd : accessValid (word (0xfcd15c + 4 * k)) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let w0 : BitVec 32:=s.getWord32 (word (80 + 4 * (646 + k)))
  let w1 : BitVec 32:=s.getWord32 (word (80 + 4 * (647 + k)))
  let s1:=(s.setReg .x5 (w0.signExtend 64)).setPC 0x3548#64
  have st1 : Steps verifyImage s 1 1 s1:=by
    refine step_decode (off:=0) (m := .load .w .x5 .x12 (-4#64)) (c:=1) (by decide) hpc0 rfl rfl ?_
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hw0_eq,hsig0.1,↓reduceIte,hpc0]
    rfl
  let s2:=(s1.setReg .x6 (w1.signExtend 64)).setPC 0x354c#64
  have st2 : Steps verifyImage s1 1 1 s2:=by
    refine step_decode (off:=1) (m := .load .w .x6 .x12 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s1.getReg .x12=s.getReg .x12:=by
      simp only [s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hmem1 : s1.getWord32 (word (80 + 4 * (647 + k)))=w1:=rfl
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr12,hw1_eq,hsig1.1,↓reduceIte,hmem1]
    rfl
  let v5 : Word:=(wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 25#64)).signExtend 64
  let s3:=(s2.setReg .x5 v5).setPC 0x3550#64
  have st3 : Steps verifyImage s2 1 1 s3:=by
    refine step_decode (off:=2) (m := .alu .x5 (.w .srl) (.reg .x5) (.imm 25#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr5 : s2.getReg .x5=w0.signExtend 64:=by
      simp only [s2,s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr5]
    rfl
  let v6 : Word:=(w1.signExtend 64) <<< 7
  let s4:=(s3.setReg .x6 v6).setPC 0x3554#64
  have st4 : Steps verifyImage s3 1 1 s4:=by
    refine step_decode (off:=3) (m := .alu .x6 .sll (.reg .x6) (.imm 7#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr6 : s3.getReg .x6=w1.signExtend 64:=by
      simp only [s3,s2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr6]
    rfl
  let v5' : Word := v6 ||| v5
  let s5:=(s4.setReg .x5 v5').setPC 0x3558#64
  have st5 : Steps verifyImage s4 1 1 s5:=by
    refine step_decode (off:=4) (m := .alu .x5 .or (.reg .x6) (.reg .x5)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr6 : s4.getReg .x6=v6:=by
      simp only [s4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr5 : s4.getReg .x5=v5:=by
      simp only [s4,s3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr6,hr5]
    rfl
  let s6:=(s5.setWord32 (word (0xfcd15c + 4 * k)) (v5'.truncate 32)).setPC 0x355c#64
  have st6 : Steps verifyImage s5 1 1 s6:=by
    refine step_decode (off:=5) (m := .store .w .x17 .x5 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : s5.getReg .x17=s.getReg .x17:=by
      simp only [s5,s4,s3,s2,s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr5 : s5.getReg .x5 = v5' := by
      simp only [s5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr17,hdst_eq,hvd,↓reduceIte,hr5]
    rfl
  let s7:=(s6.setReg .x12 (word (2668 + 4 * (k + 1)))).setPC 0x3560#64
  have st7 : Steps verifyImage s6 1 1 s7:=by
    refine step_decode (off:=6) (m := .alu .x12 .add (.reg .x12) (.imm 4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s6.getReg .x12=word (2668 + 4 * k):=by
      simp only [s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a2]
    have hadd : word (2668 + 4 * k) + 4#64=word (2668 + 4 * (k + 1)):=by
      change word (2668 + 4 * k) + word 4=word (2668 + 4 * (k + 1))
      rw [word_add_eq (by omega) (by omega) (by omega)]
      exact congrArg word (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hadd]
    rfl
  let s8:=(s7.setReg .x17 (word (0xfcd15c + 4 * (k + 1)))).setPC 0x3564#64
  have st8 : Steps verifyImage s7 1 1 s8:=by
    refine step_decode (off:=7) (m := .alu .x17 .add (.reg .x17) (.imm 4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : s7.getReg .x17=word (0xfcd15c + 4 * k):=by
      simp only [s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a7]
    have hadd : word (0xfcd15c + 4 * k) + 4#64=word (0xfcd15c + 4 * (k + 1)):=by
      change word (0xfcd15c + 4 * k) + word 4=word (0xfcd15c + 4 * (k + 1))
      rw [word_add_eq (by omega) (by omega) (by omega)]
      exact congrArg word (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr17,hadd]
    rfl
  let nextPc : Word:=if k + 1 < 40 then 0x3544#64 else 0x3568#64
  let s9:=s8.setPC nextPc
  have st9 : Steps verifyImage s8 1 1 s9:=by
    refine step_decode (off:=8) (m := .branch .ne .x12 .x16 (-32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s8.getReg .x12=word (2668 + 4 * (k + 1)):=by
      simp only [s8,s7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr16 : s8.getReg .x16=word 2828:=by
      simp only [s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a6]
    have hcmp : (word (2668 + 4 * (k + 1)) != word 2828)=decide (k + 1 < 40):=by
      by_cases hlt : k + 1 < 40
      · have hne := word_ne_of_ne (by omega) (by omega) (show 2668 + 4 * (k + 1) ≠ 2828 by omega)
        simp [hlt,hne]
      · have heq : 2668 + 4 * (k + 1) = 2828 := by omega
        rw [heq]; simp [hlt]
    have hpc8 : s8.pc=0x3564#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr12,hr16,hcmp,hpc8]
    by_cases hlt : k + 1 < 40
    · simp only [hlt,decide_true,↓reduceIte,nextPc,s9]; rfl
    · simp only [hlt,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,s9]; rfl
  have hsteps : Steps verifyImage s 9 9 s9 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans
      (st6.trans (st7.trans (st8.trans st9)))))))) rfl rfl
  have hout_step : Outside 0xfcd158 0xfcd200 s s9:=by
    have ha_lo : 0xfcd158 ≤ (word (0xfcd15c + 4 * k)).toNat:=by rw [word_toNat (by omega)]; omega
    have ha_hi : (word (0xfcd15c + 4 * k)).toNat < 0xfcd200:=by rw [word_toNat (by omega)]; omega
    have h56 : Outside 0xfcd158 0xfcd200 s5 (s5.setWord32 (word (0xfcd15c + 4 * k)) (v5'.truncate 32)) :=
      Outside.setWord32_self (by decide) (by decide) s5 ha_lo ha_hi _
    intro a ha
    exact h56 a ha
  refine ⟨s9,hsteps,{
    pc:=rfl
    sp:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.sp]
    ra:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.ra]
    t2:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.t2]
    s0r:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.s0r]
    a0:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a0]
    a1:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a1]
    a2:=by simp only [s9,s8,s7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    a3:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a3]
    a4:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a4]
    a5:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a5]
    a6:=by simp only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a6]
    a7:=by simp only [s9,s8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    out:=Outside.trans inv.out hout_step
    vals := ?_
  }⟩
  intro i hi
  have hmem9 : s9.getWord32 (word (0xfcd15c + 4 * i)) =
      (s5.setWord32 (word (0xfcd15c + 4 * k)) (v5'.truncate 32)).getWord32 (word (0xfcd15c + 4 * i)):=rfl
  rw [hmem9]
  by_cases hik : i=k
  · subst hik
    rw [getWord32_setWord32_eq]
    have hc:=combine_limb_toNat w0 w1
    dsimp only at hc
    rw [show v5' = (w1.signExtend 64 <<< 7) |||
          (wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 25#64)).signExtend 64 from rfl]
    rw [hc,hsig0.2,hsig1.2,initLimbs_getD_lt40 _ hk]
  · have hne := word_ne_of_ne (by omega) (by omega) (show 0xfcd15c + 4 * k ≠ 0xfcd15c + 4 * i by omega)
    have ha4 : (word (0xfcd15c + 4 * k)).toNat % 4=0:=by rw [word_toNat (by omega)]; omega
    have ha4' : (word (0xfcd15c + 4 * i)).toNat % 4 = 0 := by rw [word_toNat (by omega)]; omega
    rw [getWord32_setWord32_ne s5 ha4 ha4' hne]
    exact inv.vals i (by omega)
private theorem loop_run {s0 : MachineState} {sig : Bytes 2747}
    (hsig : Stored s0 80 sig) (inv0 : LoopInv s0 sig 0 s0) :
    ∀ k ≤ 40,∃ t,Steps verifyImage s0 (9 * k) (9 * k) t∧LoopInv s0 sig k t:=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨s0,Steps.refl s0,inv0⟩
  | succ k ih =>
    intro hk
    obtain ⟨t1,h1,inv1⟩:=ih (by omega)
    obtain ⟨t2,h2,inv2⟩:=loop_step hsig (by omega) inv1
    exact ⟨t2,Steps.of_eq (h1.trans h2) (by omega) (by omega),inv2⟩
structure Post1 (s0 : MachineState) (sig : Bytes 2747) (s : MachineState) : Prop where
 pc : s.pc=0x3578#64
 sp : s.getReg .x2=word 0xfcd0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfcdc4f
 s0r : s.getReg .x8=word 0xfcd450
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfcd450
 a2 : s.getReg .x12=word 0
 a3 : s.getReg .x13=word 0xfce0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 out : Outside 0xfcd158 0xfcd200 s0 s
 vals : ∀ i < 41,(s.getWord32 (word (0xfcd15c + 4 * i))).toNat =
          (initLimbs (srcWord (Codec.emit sig))).getD i 0
theorem stage1_run {s0 : MachineState} {sig : Bytes 2747}
    (hload : Loaded s0) (hsig : Stored s0 80 sig) :
    ∃ s1,Steps verifyImage s0 364 364 s1∧Post1 s0 sig s1:=by
  have inv0 : LoopInv s0 sig 0 s0:={
    pc:=by simpa using hload.pc
    sp:=hload.sp
    ra:=hload.ra
    t2:=hload.t2
    s0r:=hload.s0
    a0:=hload.src
    a1:=hload.dst
    a2:=hload.hi
    a3:=hload.aux
    a4:=hload.last
    a5:=hload.tmp
    a6:=hload.stop
    a7:=hload.buf
    out:=Outside.refl _ _ s0
    vals:=fun i hi=>absurd hi (Nat.not_lt_zero i)
  }
  obtain ⟨t,ht,inv40⟩:=loop_run hsig inv0 40 le_rfl
  have hpc_t : t.pc=word (0x3544 + 4 * 9):=by rw [inv40.pc]; rfl
  have ht_sig : Stored t 80 sig :=
    hsig.keep (fun j hj=>inv40.out _ (Or.inl (by rw [word_toNat (by omega)]; omega)))
  have hsig40:=stored_sig_word t sig ht_sig 686 (by decide)
  have haddr40 : t.getReg .x14 + 224#64=word (80 + 4 * 686):=by
    rw [inv40.a4]; decide
  let w40 : BitVec 32:=t.getWord32 (word (80 + 4 * 686))
  let u1:=(t.setReg .x16 (w40.zeroExtend 64)).setPC 0x356c#64
  have su1 : Steps verifyImage t 1 1 u1:=by
    refine step_decode (off:=9) (m := .load .wu .x16 .x14 224#64) (c:=1) (by decide) hpc_t rfl rfl ?_
    simp only [Micro.exec,LoadKind.width,LoadKind.read,haddr40,hsig40.1,↓reduceIte,hpc_t]
    rfl
  let u2:=(u1.setReg .x12 0#64).setPC 0x3570#64
  have su2 : Steps verifyImage u1 1 1 u2:=by
    refine step_decode (off:=10) (m := .alu .x12 .add (.reg .x0) (.imm 0#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hx0 : u1.getReg .x0=0#64:=rfl
    simp only [Micro.exec,BinOp.eval,Src.eval,hx0]
    rfl
  let u3:=(u2.setReg .x16 ((w40.zeroExtend 64) >>> 25)).setPC 0x3574#64
  have su3 : Steps verifyImage u2 1 1 u3:=by
    refine step_decode (off:=11) (m := .alu .x16 .srl (.reg .x16) (.imm 25#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr16 : u2.getReg .x16=w40.zeroExtend 64:=by
      simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr16]
    rfl
  have hdst40 : u3.getReg .x2 + 332#64=word (0xfcd15c + 4 * 40):=by
    have hsp3 : u3.getReg .x2=word 0xfcd0b0:=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.sp]
    rw [hsp3]; decide
  have hvd40 : accessValid (word (0xfcd15c + 4 * 40)) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; decide) (by decide)
  let u4:=(u3.setWord32 (word (0xfcd15c + 4 * 40)) (((w40.zeroExtend 64) >>> 25).truncate 32)).setPC 0x3578#64
  have su4 : Steps verifyImage u3 1 1 u4:=by
    refine step_decode (off:=12) (m := .store .w .x2 .x16 332#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr16 : u3.getReg .x16=(w40.zeroExtend 64) >>> 25:=by
      simp only [u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hdst40,hvd40,↓reduceIte,hr16]
    rfl
  have hsteps : Steps verifyImage s0 364 364 u4 :=
    Steps.of_eq (ht.trans (su1.trans (su2.trans (su3.trans su4)))) rfl rfl
  have hout_tail : Outside 0xfcd158 0xfcd200 t u4:=by
    have h34 : Outside 0xfcd158 0xfcd200 u3
        (u3.setWord32 (word (0xfcd15c + 4 * 40)) (((w40.zeroExtend 64) >>> 25).truncate 32)) :=
      Outside.setWord32_self (by decide) (by decide) u3 (by decide) (by decide) _
    intro a ha
    exact h34 a ha
  refine ⟨u4,hsteps,{
    pc:=rfl
    sp:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.sp]
    ra:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.ra]
    t2:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.t2]
    s0r:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.s0r]
    a0:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.a0]
    a1:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.a1]
    a2:=by simp only [u4,u3,u2,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl
    a3:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.a3]
    a4:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.a4]
    a5:=by simp only [u4,u3,u2,u1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv40.a5]
    out:=Outside.trans inv40.out hout_tail
    vals := ?_
  }⟩
  intro i hi
  by_cases hi40 : i=40
  · subst hi40
    change ((u3.setWord32 (word (0xfcd15c + 4 * 40)) _).getWord32 (word (0xfcd15c + 4 * 40))).toNat=_
    rw [getWord32_setWord32_eq,initLimbs_getD_40,← hsig40.2]
    dsimp only [w40]
    simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have:=(t.getWord32 (word (80 + 4 * 686))).isLt
    omega
  · have hne := word_ne_of_ne (by decide) (by omega) (show 0xfcd15c + 4 * 40 ≠ 0xfcd15c + 4 * i by omega)
    have ha4' : (word (0xfcd15c + 4 * i)).toNat % 4 = 0 := by rw [word_toNat (by omega)]; omega
    change ((u3.setWord32 (word (0xfcd15c + 4 * 40)) _).getWord32 (word (0xfcd15c + 4 * i))).toNat=_
    rw [getWord32_setWord32_ne u3 (by decide) ha4' hne]
    exact inv40.vals i (by omega)
end A156.LinkedDecode.Stage1
end
