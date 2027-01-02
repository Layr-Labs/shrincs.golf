-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvChecked
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalRows
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def q39 (f : Word):=rv64_divu f 39#64 >>> (0:Nat)
def q135 (a : Word):=rv64_mulhu a 0x1e573ac901e573b#64
theorem q39_ok (f : Word) (_small : f.toNat < 2^60) : (q39 f).toNat=f.toNat / 39:=by
 rw [q39,BitVec.ushiftRight_zero,rv64_divu,if_neg (by decide),BitVec.toNat_udiv]
 rfl
theorem q135_ok (x : Word) (small : x.toNat < 2^60/39+1) :
  (q135 x).toNat=x.toNat / 135:=by
 have eq:=reciprocal_of_lt x (m:=135) (a:=0) (b:=0) (C:=0x1e573ac901e573b) (d:=29)
  (by decide) (by decide) (by decide) (by simp only [Nat.pow_zero,Nat.div_one]; omega)
 simpa only [q135,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using eq
def subtract32 (x y : Word):=(wordResult .sub (x.truncate 32) (y.truncate 32)).signExtend 64
def shl32 (x : Word) (n : Nat):=(x.setWidth 32 <<< n).signExtend 64
def shr32 (x : Word) (n : Nat):=(x.setWidth 32 >>> n).signExtend 64
theorem rem_ok (x q : Word) (n : Nat) (pos : 0 < n) (small : n ≤ 167)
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
 { SymState.init with regs:=SymState.init.regs.set .x2 (.c (word 0xfbc250)) }
shrincs_block put_digest:=pathRun {} verifyImage 0 104 0x10b4 digestInit
def digestState (s : MachineState):=put_digest.res.toState s
theorem digest_body (s : MachineState) (pc : s.pc=0x10b4) (sp : s.getReg .x2=word 0xfbc250) :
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
   change (if i = .x2 then word 0xfbc250 else s.regs i)=s.regs i
   split
   · subst i; exact sp.symm
   · rfl
 rw [eq] at proof
 exact ⟨proof.1,proof.2.2 rfl⟩
theorem digest_regs (s : MachineState) :
  (digestState s).pc=0x1250∧(digestState s).getReg .x2=word 0xfbc250 ∧
  (digestState s).getReg .x8=s.getReg .x8∧(digestState s).getReg .x5=0 ∧
  (digestState s).getReg .x10=word 0xfbc410∧(digestState s).getReg .x11=64 ∧
  (digestState s).getReg .x12=word 0xfbc3f0 :=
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
  Entry.Outside 0xfbc410 0xfbc450 s (digestState s):=by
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
    (sp : s.getReg .x2=word 0xfbc250) : digestInit.toState s pc=s:=by
  unfold digestInit
  rw [← start,← SymState.toState_setReg,SymState.init_toState]
  rw [setReg_of_ne _ _ (by decide)]
  apply MachineState.ext' <;> try rfl
  funext i
  change (if i = .x2 then word 0xfbc250 else s.regs i)=s.regs i
  split
  · subst i; exact sp.symm
  · rfl
theorem stack_path {stop pc : Word} {n : Nat} {r : Result}
    (path : pathRun {} verifyImage stop n pc digestInit=some r)
    {s : MachineState} (start : s.pc=pc) (sp : s.getReg .x2=word 0xfbc250)
    (valid : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(pathRun_sound {} verifyImage stop s _ _ _ _ path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [stack_init start sp] at proof
shrincs_block picks:=pathRun {} verifyImage 0x13b4 33 0x1334 digestInit
def atPicks (s : MachineState):=picks.res.toState s
theorem picks_steps {s : MachineState} (pc : s.pc=0x1334) (sp : s.getReg .x2=word 0xfbc250) :
    Steps verifyImage s 32 44 (atPicks s) :=
  stack_path picks pc sp (by change Oblig.all s [];trivial)
theorem nil_addr (P : Addr × E→ Prop) : (∀ x ∈ ([] : List (Addr × E)),P x) ↔ True:=by
 simp
theorem picks_mem (s : MachineState) :
  Entry.Outside 0xfbc2d8 0xfbc318 s (atPicks s):=by
 apply Entry.framed picks.res
 simp only [picks.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem picks_saved (s : MachineState) :
  (atPicks s).getMem (word 0xfbc2d8)=s.getReg .x6 ∧
  (atPicks s).getMem (word 0xfbc2e0)=s.getReg .x17 ∧
  (atPicks s).getMem (word 0xfbc2e8)=s.getReg .x16 ∧
  (atPicks s).getMem (word 0xfbc310) =
   StoreKind.w.merge (s.getMem (word 0xfbc310)) 0 ((s.getMem (word 0xfbc3f0)) &&& 511#64) :=
 ⟨rfl,rfl,rfl,rfl⟩
theorem coeff_bytes :
  bytesToWordLE ((verifyImage.data.drop (8*8)).take 8)=0x621b97c2aec12653#64 ∧
  bytesToWordLE ((verifyImage.data.drop (8*22)).take 8)=0x1e573ac901e573b#64:=by
 decide +kernel
end A156.VerifyWalk.Paths
end
