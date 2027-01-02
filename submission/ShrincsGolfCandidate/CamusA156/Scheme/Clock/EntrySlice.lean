-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.Projection
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryScan
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
structure CheckAt (s t : MachineState) (P : Prop) : Prop where
 pass : P→ ∃ n c,Steps verifyImage s n c t
 fail : ¬P→ ∃ u n c,Steps verifyImage s n c u∧u.pc=0x1070 ∧
  u.getReg .x2=word 0xfc9250∧u.getReg .x10 ≠ 0
variable {s t u : MachineState} {P Q : Prop}
theorem CheckAt.iff (a : CheckAt s t P) (e : P ↔ Q) : CheckAt s t Q :=
 ⟨fun q=>a.pass (e.mpr q),fun nq=>a.fail (fun p=>nq (e.mp p))⟩
theorem CheckAt.seq (a : CheckAt s t P) (b : P→ CheckAt t u Q) :
   CheckAt s u (P∧Q):=by
 constructor
 · rintro ⟨hp,hq⟩
   obtain ⟨_,_,x⟩:=a.pass hp
   obtain ⟨_,_,y⟩:=(b hp).pass hq
   exact ⟨_,_,x.trans y⟩
 intro bad
 by_cases hp : P
 · obtain ⟨_,_,x⟩:=a.pass hp
   obtain ⟨st,_,_,y,r⟩:=(b hp).fail (fun hq=>bad ⟨hp,hq⟩)
   exact ⟨st,_,_,x.trans y,r⟩
 exact a.fail hp
theorem CheckAt.ult {n c : Nat} {i : Instruction} {a b : Reg} {off : Word}
    (path : Steps verifyImage s n c t) (hf : fetch verifyImage t=some i)
    (hc : classify i=some (.branch .ltu a b off)) (target : t.pc + off=0x1070)
    (sp : t.getReg .x2=word 0xfc9250) (status : t.getReg .x10 ≠ 0) :
    CheckAt s (t.setPC (t.pc+4)) ((t.getReg b).toNat ≤ (t.getReg a).toNat):=by
  have taken (h : (t.getReg a).toNat < (t.getReg b).toNat) :
      ordinaryStep t i=some (t.setPC 0x1070):=by
    rw [classify_sound hc,Micro.exec,CmpOp.eval,
        if_pos (BitVec.ult_iff_toNat_lt.mpr h),target]
  constructor
  · intro le
    have step : ordinaryStep t i=some (t.setPC (t.pc+4)):=by
      rw [classify_sound hc,Micro.exec,CmpOp.eval,
          if_neg (fun h=>not_lt_of_ge le (BitVec.ult_iff_toNat_lt.mp h))]
    exact ⟨_,_,path.trans (Steps.step hf step (.refl _))⟩
  intro bad
  exact ⟨_,_,_,path.trans (Steps.step hf (taken (Nat.lt_of_not_ge bad)) (.refl _)),rfl,sp,status⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
shrincs_block guard1:=pathRun {} verifyImage 0x126c 7 0x1254 SymState.init
def test1 (s : MachineState):=guard1.res.toState s
def next1 (s : MachineState):=(test1 s).setPC 0x1270
def compare1 (s : MachineState) :=
 ((test1 s).getReg .x14).toNat ≤ ((test1 s).getReg .x11).toNat
theorem guard1_steps (s : MachineState) (pc : s.pc=0x1254)
  (sp : s.getReg .x2=word 0xfc9250) :
  CheckAt s (next1 s) (compare1 s):=by
 have path : Steps verifyImage s 6 6 (test1 s):=by
  apply Steps.of_eq (Entry.setup guard1 pc ?_) rfl rfl
  simp only [Result.obligs,guard1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test1 s).pc=0x126c:=rfl
 have hf : fetch verifyImage (test1 s)=some (.base (.BLTU .x11 .x14 0x1e04)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x11) (b:=.x14) (off:=0xfffffffffffffe04)
  path hf rfl (by rw [addr]; decide +kernel) sp (by change (11:Word) ≠ 0; decide)
shrincs_block guard2:=pathRun {} verifyImage 0x1284 6 0x1270 SymState.init
def test2 (s : MachineState):=guard2.res.toState s
def next2 (s : MachineState):=(test2 s).setPC 0x1288
def compare2 (s : MachineState) :=
 ((test2 s).getReg .x11).toNat ≤ ((test2 s).getReg .x12).toNat
theorem guard2_steps (s : MachineState) (pc : s.pc=0x1270)
  (sp : s.getReg .x2=word 0xfc9250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next2 s) (compare2 s):=by
 have path : Steps verifyImage s 5 5 (test2 s):=by
  apply Steps.of_eq (Entry.setup guard2 pc ?_) rfl rfl
  simp only [Result.obligs,guard2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test2 s).pc=0x1284:=rfl
 have hf : fetch verifyImage (test2 s)=some (.base (.BLTU .x12 .x11 0x1dec)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x12) (b:=.x11) (off:=0xfffffffffffffdec)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard3:=pathRun {} verifyImage 0x1298 5 0x1288 SymState.init
def test3 (s : MachineState):=guard3.res.toState s
def next3 (s : MachineState):=(test3 s).setPC 0x129c
def compare3 (s : MachineState) :=
 ((test3 s).getReg .x15).toNat ≤ ((test3 s).getReg .x12).toNat
theorem guard3_steps (s : MachineState) (pc : s.pc=0x1288)
  (sp : s.getReg .x2=word 0xfc9250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next3 s) (compare3 s):=by
 have path : Steps verifyImage s 4 4 (test3 s):=by
  apply Steps.of_eq (Entry.setup guard3 pc ?_) rfl rfl
  simp only [Result.obligs,guard3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test3 s).pc=0x1298:=rfl
 have hf : fetch verifyImage (test3 s)=some (.base (.BLTU .x12 .x15 0x1dd8)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x12) (b:=.x15) (off:=0xfffffffffffffdd8)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard4:=pathRun {} verifyImage 0x12d4 15 0x129c SymState.init
def test4 (s : MachineState):=guard4.res.toState s
def next4 (s : MachineState):=(test4 s).setPC 0x12d8
def compare4 (s : MachineState) :=
 ((test4 s).getReg .x12).toNat ≤ ((test4 s).getReg .x13).toNat
theorem guard4_steps (s : MachineState) (pc : s.pc=0x129c)
  (sp : s.getReg .x2=word 0xfc9250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next4 s) (compare4 s):=by
 have path : Steps verifyImage s 14 23 (test4 s):=by
  apply Steps.of_eq (Entry.setup guard4 pc ?_) rfl rfl
  exact True.intro
 have addr : (test4 s).pc=0x12d4:=rfl
 have hf : fetch verifyImage (test4 s)=some (.base (.BLTU .x13 .x12 0x1d9c)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x13) (b:=.x12) (off:=0xfffffffffffffd9c)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard5:=pathRun {} verifyImage 0x1330 23 0x12d8 SymState.init
def test5 (s : MachineState):=guard5.res.toState s
def next5 (s : MachineState):=(test5 s).setPC 0x1334
def compare5 (s : MachineState) :=
 ((test5 s).getReg .x12).toNat ≤ ((test5 s).getReg .x13).toNat
theorem guard5_steps (s : MachineState) (pc : s.pc=0x12d8)
  (sp : s.getReg .x2=word 0xfc9250) (base : s.getReg .x8=word 0xfc9450) :
  CheckAt s (next5 s) (compare5 s):=by
 have path : Steps verifyImage s 22 37 (test5 s):=by
  apply Steps.of_eq (Entry.setup guard5 pc ?_) rfl rfl
  simp only [Result.obligs,guard5.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
  decide +kernel
 have addr : (test5 s).pc=0x1330:=rfl
 have hf : fetch verifyImage (test5 s)=some (.base (.BLTU .x13 .x12 0x1d40)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x13) (b:=.x12) (off:=0xfffffffffffffd40)
  path hf rfl (by rw [addr]; decide +kernel) sp (by change (12:Word) ≠ 0; decide)
theorem kept5 (s : MachineState) :
  (next5 s).pc=0x1334∧(next5 s).getReg .x2=s.getReg .x2 ∧
  (next5 s).getReg .x8=s.getReg .x8∧(next5 s).getMem=s.getMem :=
 ⟨rfl,rfl,rfl,rfl⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
def limbs (z : BitVec 256) : Limbs:=(A156.Sampling.fields z.toNat).v
theorem limb1 (z : BitVec 256) :
  (z.extractLsb' 64 64).toNat / 16 = (limbs z).f₁ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 change z.toNat/2^64 % (16*2^60)/16=z.toNat/2^68 % 2^60
 rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]
 rfl
theorem limb2 (z : BitVec 256) :
  (z.extractLsb' 128 64).toNat / 32 = (limbs z).f₂ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 change z.toNat/2^128 % (32*2^59)/32=z.toNat/2^68/2^60/32 % 2^59
 rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul z.toNat (2^68) (2^60)]
 rfl
theorem limb3 (z : BitVec 256) :
  (z.extractLsb' 192 64).toNat / 16 = (limbs z).f₃ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 have h : z.toNat/2^192 < 2^64:=(Nat.div_lt_iff_lt_mul (by decide : 0<2^192)).mpr z.isLt
 rw [Nat.mod_eq_of_lt h]
 change z.toNat/2^192/16=z.toNat/2^68/2^60/32/2^59/16
 simp only [Nat.div_div_eq_div_mul]
 rfl
def cuts (v : Limbs):=v.f₁ < Q₁*B₁ ∧ v.f₂ < Q₂*B₂ ∧ v.f₃ < Q₃*B₃
def limbState (s : MachineState):=next3 (next2 (next1 s))
theorem first_three {s : MachineState} {z : BitVec 256}
    (pc : s.pc=0x1254) (sp : s.getReg .x2=word 0xfc9250)
    (a : s.getMem (word 0xfc93f8) = z.extractLsb' 64 64)
    (b : s.getMem (word 0xfc9400) = z.extractLsb' 128 64)
    (c : s.getMem (word 0xfc9408) = z.extractLsb' 192 64) :
    CheckAt s (limbState s) (cuts (limbs z)) ∧
    (limbState s).getReg .x14 = z.extractLsb' 64 64 ∧
    (limbState s).getReg .x11 = z.extractLsb' 128 64 ∧
    (limbState s).getReg .x15 = z.extractLsb' 192 64 := by
  have a' : (limbState s).getReg .x14 = z.extractLsb' 64 64 := by
    change s.getMem (s.getReg .x2 + 424)=_
    rw [sp]
    exact a
  have b' : (limbState s).getReg .x11 = z.extractLsb' 128 64 := by
    change s.getMem (s.getReg .x2 + 432)=_
    rw [sp]
    exact b
  have c' : (limbState s).getReg .x15 = z.extractLsb' 192 64 := by
    change s.getMem (s.getReg .x2 + 440)=_
    rw [sp]
    exact c
  refine ⟨?_,a',b',c'⟩
  have h1:=guard1_steps s pc sp
  have h2:=guard2_steps (next1 s) rfl sp (by change (11:Word) ≠ 0; decide)
  have h3:=guard3_steps (next2 (next1 s)) rfl sp (by change (11:Word) ≠ 0; decide)
  apply (h1.seq (fun _=>h2.seq (fun _=>h3))).iff
  change ((limbState s).getReg .x14).toNat ≤ 0xffffffbe00a85bff ∧
      ((limbState s).getReg .x11).toNat ≤ 0xffffffa96bf5ffff ∧
      ((limbState s).getReg .x15).toNat ≤ 0xfffffffe6768ffff ↔ _
  rw [a',b',c',cuts,←limb1,←limb2,←limb3]
  simp only [Q₁,Q₂,Q₃,B₁,B₂,B₃]
  omega
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
open A156.KG.Chain
structure Factors (s : MachineState) : Prop where
 c1 : s.getMem (word 0xfca680)=0x6396e099aca468d1#64
 limit : s.getMem (word 0xfca690)=0xbb806529e3a699#64
 ct : s.getMem (word 0xfca6b0)=0xfbdfcd05c45146#64
 c3 : s.getMem (word 0xfca700)=0x3c3f75fc6028ad79#64
def quotient1 (x : Word) : Word :=
 rv64_mulhu x 0x6396e099aca468d1#64 >>> (38 : Nat)
def quotient3 (x : Word) : Word :=
 rv64_mulhu x 0x3c3f75fc6028ad79#64 >>> (31 : Nat)
def quotientT (x : Word) : Word :=
 rv64_mulhu x 0xfbdfcd05c45146#64 >>> (9 : Nat)
theorem quotient1_ok (x : Word) :
  (quotient1 x).toNat=x.toNat / 16 / B₁ := by
 rw [Nat.div_div_eq_div_mul]
 have d:=reciprocal x (m:=16*B₁) (C:=0x6396e099aca468d1) (a:=0) (b:=38)
  (d:=75013623296) (by decide) (by decide) (by decide) (by decide)
 simpa only [quotient1,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem quotient3_ok (x : Word) :
  (quotient3 x).toNat=x.toNat / 16 / B₃ := by
 rw [Nat.div_div_eq_div_mul]
 have d:=reciprocal x (m:=16*B₃) (C:=0x3c3f75fc6028ad79) (a:=0) (b:=31)
  (d:=1671159808) (by decide) (by decide) (by decide) (by decide)
 simpa only [quotient3,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem quotientT_ok (x : Word) (hx : x.toNat < K*T) :
  (quotientT x).toNat=x.toNat / T:=by
 have small : x.toNat / 2^0 * 106002 < 2^(64+9):=by
  simp only [K,T] at hx
  omega
 have d:=reciprocal_of_lt x (m:=T) (C:=0xfbdfcd05c45146) (a:=0) (b:=9)
  (d:=106002) (by decide) (by decide) (by decide) small
 simpa only [quotientT,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem gate_word {z : BitVec 256} (pass : cuts (limbs z)) :
    (quotient3 (z.extractLsb' 192 64) + quotient1 (z.extractLsb' 64 64) * 2021583864#64).toNat =
      gate (limbs z):=by
  have bound : (limbs z).f₁ / B₁ * Q₃ + (limbs z).f₃ / B₃ < 2^64:=by
    obtain ⟨f,_,g⟩:=pass
    simp only [Q₁,B₁,Q₃,B₃] at f g ⊢
    omega
  rw [BitVec.toNat_add,BitVec.toNat_mul,quotient3_ok,quotient1_ok,limb3,limb1]
  change ((limbs z).f₃ / B₃ + ((limbs z).f₁ / B₁ * Q₃) % 2^64) % 2^64=_
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound),
      Nat.add_comm,Nat.mod_eq_of_lt bound]
  rfl
theorem fourth {s : MachineState} {z : BitVec 256}
    (c : Factors s) (x : s.getReg .x14 = z.extractLsb' 64 64)
    (y : s.getReg .x15 = z.extractLsb' 192 64) (pass : cuts (limbs z)) :
    ((next4 s).getReg .x12).toNat=gate (limbs z):=by
  change ((rv64_mulhu (s.getReg .x15) (s.getMem (word 0xfca700)) >>> (31:Nat)) +
      (rv64_mulhu (s.getReg .x14) (s.getMem (word 0xfca680)) >>> (38:Nat)) * 2021583864#64).toNat=_
  rw [c.c1,c.c3,x,y]
  exact gate_word pass
def cutState (s : MachineState):=next4 (limbState s)
theorem top_cuts {s : MachineState} {z : BitVec 256}
    (pc : s.pc=0x1254) (sp : s.getReg .x2=word 0xfc9250)
    (a : s.getMem (word 0xfc93f8) = z.extractLsb' 64 64)
    (b : s.getMem (word 0xfc9400) = z.extractLsb' 128 64)
    (c : s.getMem (word 0xfc9408) = z.extractLsb' 192 64)
    (d : Factors s) :
    CheckAt s (cutState s) (Flow.cutOK z) ∧
    (Flow.cutOK z→ ((cutState s).getReg .x12).toNat=gate (limbs z)) ∧
    (cutState s).getReg .x14 = z.extractLsb' 64 64 ∧
    (cutState s).getReg .x11 = z.extractLsb' 128 64 ∧
    (cutState s).getReg .x15 = z.extractLsb' 192 64 := by
  obtain ⟨h123,x,y,w⟩:=first_three pc sp a b c
  have fact : Factors (limbState s):=⟨d.c1,d.limit,d.ct,d.c3⟩
  have eq:=fourth fact x w
  have h4:=guard4_steps (limbState s) rfl sp (by change (11:Word) ≠ 0; decide)
  refine ⟨?_,?_,x,y,w⟩
  · have ok (pass : cuts (limbs z)) :
        CheckAt (limbState s) (cutState s) (gate (limbs z) < K*T):=by
      apply h4.iff
      change ((cutState s).getReg .x12).toNat ≤ (s.getMem (word 0xfca690)).toNat ↔ _
      rw [d.limit]
      unfold cutState
      rw [eq pass]
      exact (Nat.lt_succ_iff).symm
    apply (h123.seq ok).iff
    simp only [cuts,limbs,Flow.cutOK,and_assoc]
  intro p
  exact eq ⟨p.1,p.2.1,p.2.2.1⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
open A156.KG.Chain
def joinedLo (x g : Word) : Word:=x*133219#64 + g - quotientT g*133219#64
def overflow (lo p : Word) : Word:=if lo.ult p then 1 else 0
def joinedHi (x y g : Word) : Word :=
 rv64_mulhu x 133219#64 + y*133219#64 + overflow (joinedLo x g) (x*133219#64)
theorem lower_add (x g : Word) (valid : g.toNat < K*T) :
   joinedLo x g=x*133219#64 + word (g.toNat%T):=by
 have eq : g=word (g.toNat%T) + quotientT g*133219#64:=by
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_add,BitVec.toNat_mul,quotientT_ok g valid,word,BitVec.toNat_ofNat]
   change g.toNat=(g.toNat%T%2^64 + g.toNat/T*T%2^64)%2^64
   have a:=g.isLt
   have b:=Nat.mod_add_div g.toNat T
   have c : g.toNat % T < 2^64:=lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
   have d : g.toNat/T*T < 2^64:=Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) a
   rw [Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mul_comm,b,Nat.mod_eq_of_lt a]
 rw [joinedLo,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc]
 exact congrArg (x*133219#64 + ·) eq
theorem carry_bit (p q : Word) :
   (p+q).toNat + 2^64*(overflow (p+q) p).toNat=p.toNat + q.toNat:=by
 have a:=p.isLt
 have b:=q.isLt
 unfold overflow
 split
 · next h =>
   rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add] at h
   rw [BitVec.toNat_add,show (1:Word).toNat=1 by rfl]
   omega
 next h =>
   rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add] at h
   rw [BitVec.toNat_add,show (0:Word).toNat=0 by rfl]
   omega
theorem upper_add (x y g : Word) (bound : y.toNat < 2^28) :
   (joinedHi x y g).toNat =
     (x.toNat*T)/2^64 + y.toNat*T + (overflow (joinedLo x g) (x*133219#64)).toNat:=by
 have bits : (overflow (joinedLo x g) (x*133219#64)).toNat ≤ 1:=by
   unfold overflow;split <;> decide
 have fact : x.toNat*T/2^64 < T:=by
   exact (Nat.div_lt_iff_lt_mul (by decide : 0<2^64)).mpr
     ((Nat.mul_lt_mul_of_pos_right x.isLt (by decide : 0<T)).trans_eq (Nat.mul_comm _ _))
 rw [joinedHi,BitVec.toNat_add,BitVec.toNat_add,mulhu_toNat,BitVec.toNat_mul,
     show (133219#64).toNat=T by rfl]
 generalize (overflow (joinedLo x g) (x*133219#64)).toNat=c at bits ⊢
 generalize x.toNat*T/2^64=q at fact ⊢
 simp only [T] at fact ⊢
 omega
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
theorem joined_value (x y g : Word) (bound : y.toNat < 2^28) (valid : g.toNat < K*T) :
   (joinedLo x g).toNat + 2^64*(joinedHi x y g).toNat =
     (x.toNat + 2^64*y.toNat)*T + g.toNat%T:=by
 rw [upper_add _ _ _ bound,lower_add _ _ valid]
 have one:=carry_bit (x*133219#64) (word (g.toNat%T))
 generalize (overflow (x*133219#64 + word (g.toNat%T)) (x*133219#64)).toNat=c at one ⊢
 generalize (x*133219#64 + word (g.toNat%T)).toNat=lo at one ⊢
 have small : g.toNat%T < 2^64:=lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
 rw [BitVec.toNat_mul,show (133219#64).toNat = T by rfl,word,BitVec.toNat_ofNat,
     Nat.mod_eq_of_lt small] at one
 have two:=Nat.mod_add_div (x.toNat*T) (2^64)
 simp only [T] at one two ⊢
 omega
theorem shift_gate (a b : Word) :
  (b >>> (39:Nat)).toNat ≤ 43 ↔ a.toNat + 2^64*b.toNat < 176*2^101:=by
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have:=a.isLt
 omega
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
def lowWord (s : MachineState):=s.getMem (word 0xfca300)
def highWord (s : MachineState):=s.getMem (word 0xfca308)
def rawLo (x g C : Word) :=
 x*133219#64 + g - (rv64_mulhu g C >>> (9:Nat))*133219#64
def rawHi (x y g C : Word) :=
 rv64_mulhu x 133219#64 + y*133219#64 + overflow (rawLo x g C) (x*133219#64)
theorem fifth_pair {s : MachineState} (base : s.getReg .x8=word 0xfc9450)
    (d : Factors s) :
    (next5 s).getReg .x16=joinedLo (lowWord s) (s.getReg .x12) ∧
    (next5 s).getReg .x17=joinedHi (lowWord s) (highWord s) (s.getReg .x12):=by
  change rawLo (s.getMem (s.getReg .x8 + 3760#64)) (s.getReg .x12) (s.getMem (word 0xfca6b0))=_
    ∧ rawHi (s.getMem (s.getReg .x8 + 3760#64)) (s.getMem (s.getReg .x8 + 3768#64))
        (s.getReg .x12) (s.getMem (word 0xfca6b0))=_
  rw [base,d.ct]
  exact ⟨rfl,rfl⟩
def pairValue (s : MachineState) :=
 (s.getReg .x16).toNat + 2^64*(s.getReg .x17).toNat
theorem fifth_value {s : MachineState} (base : s.getReg .x8=word 0xfc9450)
    (d : Factors s) (bound : (highWord s).toNat < 2^28)
    (valid : (s.getReg .x12).toNat < K*T) :
    pairValue (next5 s) =
        ((lowWord s).toNat + 2^64*(highWord s).toNat)*T + (s.getReg .x12).toNat%T:=by
  obtain ⟨a,b⟩:=fifth_pair base d
  rw [pairValue,a,b]
  exact joined_value _ _ _ bound valid
theorem fifth_iff (s : MachineState) :
  compare5 s ↔ pairValue (next5 s) < 176*2^101:=by
 exact shift_gate ((next5 s).getReg .x16) ((next5 s).getReg .x17)
end A156.VerifyWalk
end
