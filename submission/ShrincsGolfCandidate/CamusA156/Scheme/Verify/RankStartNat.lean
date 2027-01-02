-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankCalc
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u0_nat : (u0 s).toNat=w*0x6f3a14e59dd4f17d/0x10000000000000000:=by
 have hw:=p.wBound
 rw [u0,mulhu_toNat,p.wReg,const27 p.data]
 omega
theorem u1_nat : (u1 s).toNat=g/19770609664:=by
 have hg:=p.gBound
 have hw:=p.wBound
 have joined:=p.joined
 have floor : w*0x6f3a14e59dd4f17d/2^102=w/632659509248 :=
  scaled_floor (d:=262574571520) (by decide) (by decide) (by omega)
 rw [u1,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u0_nat p]
 omega
theorem u2_nat : (u2 s).toNat=(g/19770609664)*1431655766:=by
 have hg:=p.gBound
 rw [u2,BitVec.toNat_mul,u1_nat p,show (1431655766#64).toNat=1431655766 from rfl]
 omega
theorem u3_nat : (u3 s).toNat=(g/19770609664)/3:=by
 have hg:=p.gBound
 have floor : (g/19770609664)*1431655766/2^32=(g/19770609664)/3 :=
  scaled_floor (d:=2) (by decide) (by decide) (by omega)
 rw [u3,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u2_nat p]
 omega
theorem u4_nat : (u4 s).toNat=((g/19770609664)/3)*2:=by
 have hg:=p.gBound
 rw [u4,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u3_nat p]
 omega
theorem u5_nat : (u5 s).toNat=(g/19770609664)-((g/19770609664)/3):=by
 have hg:=p.gBound
 rw [u5,sub32] <;> rw [u1_nat p,u3_nat p]
 all_goals omega
theorem u6_nat : (u6 s).toNat=(g/19770609664)%3:=by
 have hg:=p.gBound
 rw [u6,sub32] <;> rw [u5_nat p,u4_nat p]
 all_goals omega
theorem u7_nat : (u7 s).toNat=f*0x6396e099aca468d1/0x10000000000000000:=by
 have hf:=p.fBound
 rw [u7,mulhu_toNat,p.fReg,const0 p.data]
 omega
theorem u8_nat : (u8 s).toNat=f/44161809120:=by
 have hf:=p.fBound
 have floor : f*0x6396e099aca468d1/2^98=f/44161809120 :=
  scaled_floor (d:=4688351456) (by decide) (by decide) (by omega)
 rw [u8,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u7_nat p]
 omega
theorem u9_nat : (u9 s).toNat=(f/44161809120)*44161809120:=by
 have hf:=p.fBound
 rw [u9,BitVec.toNat_mul,u8_nat p,show (44161809120#64).toNat=44161809120 from rfl]
 omega
theorem u10_nat : (u10 s).toNat=f%44161809120:=by
 have hf:=p.fBound
 rw [u10,BitVec.toNat_sub,p.fReg,u9_nat p]
 omega
theorem u11_nat : (u11 s).toNat=g*0xde7429cb3ba9e3/0x10000000000000000:=by
 have hg:=p.gBound
 rw [u11,mulhu_toNat,p.gReg,const26 p.data]
 omega
theorem u12_nat : (u12 s).toNat=g/19770609664:=by
 have hg:=p.gBound
 have floor : g*0xde7429cb3ba9e3/2^90=g/19770609664 :=
  scaled_floor (d:=527478784) (by decide) (by decide) (by omega)
 rw [u12,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u11_nat p]
 omega
theorem u13_nat : (u13 s).toNat=(f%44161809120)/5265:=by
 have hf:=p.fBound
 have floor : (f%44161809120)*0xc728e45561c7f/2^64=(f%44161809120)/5265 :=
  scaled_floor (d:=4079) (by decide) (by decide) (by omega)
 rw [u13,mulhu_toNat,u10_nat p,const19 p.data]
 omega
theorem u24_nat : (u24 s).toNat=((f%44161809120)/5265)%3102:=by
 rw [u24,rv64_remu,if_neg (by decide : ¬ (3102#64 == 0#64) = true),BitVec.toNat_umod,
     u13_nat p,show (3102#64).toNat=3102 from rfl]
theorem u25_nat : (u25 s).toNat=(((f%44161809120)/5265)%3102)*2:=by
 have hf:=p.fBound
 rw [u25,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u24_nat p]
 omega
theorem u26_nat : (u26 s).toNat=(((f%44161809120)/5265)%3102)+((g/19770609664)%3):=by
 have hf:=p.fBound
 have hg:=p.gBound
 rw [u26,BitVec.toNat_add,u24_nat p,u6_nat p]
 omega
theorem u27_nat : (u27 s).toNat=((((f%44161809120)/5265)%3102)*2)+((((f%44161809120)/5265)%3102)+((g/19770609664)%3)):=by
 have hf:=p.fBound
 have hg:=p.gBound
 rw [u27,BitVec.toNat_add,u25_nat p,u26_nat p]
 omega
theorem u28_nat : (u28 s).toNat=a*9306:=by
 have ha:=p.aBound
 rw [u28,BitVec.toNat_mul,p.aReg,show (9306#64).toNat=9306 from rfl]
 omega
theorem u29_nat : (u29 s).toNat=(a*9306)+(((((f%44161809120)/5265)%3102)*2)+((((f%44161809120)/5265)%3102)+((g/19770609664)%3))):=by
 have hf:=p.fBound
 have hg:=p.gBound
 have ha:=p.aBound
 rw [u29,add32] <;> rw [u28_nat p,u27_nat p]
 all_goals omega
theorem u30_nat : (u30 s).toNat=((a*9306)+(((((f%44161809120)/5265)%3102)*2)+((((f%44161809120)/5265)%3102)+((g/19770609664)%3))))*4:=by
 have hf:=p.fBound
 have hg:=p.gBound
 have ha:=p.aBound
 rw [u30,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u29_nat p]
 omega
theorem u31_nat : (u31 s).toNat=16505092 + 4*(9306*a+whichRoot (f%44161809120) (g/19770609664%3)):=by
 have hf:=p.fBound
 have hg:=p.gBound
 have hh:=p.hBound
 have ha:=p.aBound
 have hw:=p.wBound
 rw [u31,BitVec.toNat_add,u30_nat p,show (16505092#64).toNat=16505092 from rfl]
 unfold whichRoot
 omega
theorem u32_nat : (u32 s).toNat=(g/19770609664)*19770609664:=by
 have hg:=p.gBound
 rw [u32,BitVec.toNat_mul,u12_nat p,show (19770609664#64).toNat=19770609664 from rfl]
 omega
theorem u33_nat : (u33 s).toNat=g%19770609664:=by
 have hg:=p.gBound
 rw [u33,BitVec.toNat_sub,p.gReg,u32_nat p]
 omega
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
variable {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
include p
theorem u43_nat : (u43 s).toNat=(f%44161809120)/16332030:=by
 have hf:=p.fBound
 have floor : (f%44161809120)*1129482622412/2^64=(f%44161809120)/16332030 :=
  scaled_floor (d:=1904744) (by decide) (by decide) (by omega)
 rw [u43,mulhu_toNat,u10_nat p,show (1129482622412#64).toNat=1129482622412 from rfl]
 omega
theorem u44_nat : (u44 s).toNat=((f%44161809120)/16332030)*10083:=by
 have hf:=p.fBound
 rw [u44,BitVec.toNat_mul,u43_nat p,show (10083#64).toNat=10083 from rfl]
 omega
theorem u45_nat : (u45 s).toNat=((f%44161809120)/16332030)/52:=by
 have hf:=p.fBound
 have floor : ((f%44161809120)/16332030)*10083/2^19=((f%44161809120)/16332030)/52 :=
  scaled_floor (d:=28) (by decide) (by decide) (by omega)
 rw [u45,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u44_nat p]
 omega
theorem u46_nat : (u46 s).toNat=(((f%44161809120)/16332030)/52)*52:=by
 have hf:=p.fBound
 rw [u46,BitVec.toNat_mul,u45_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u47_nat : (u47 s).toNat=((f%44161809120)/16332030)%52:=by
 have hf:=p.fBound
 rw [u47,BitVec.toNat_sub,u43_nat p,u46_nat p]
 omega
theorem u48_nat : (u48 s).toNat=((f%44161809120)/16332030)%52:=by
 have hf:=p.fBound
 rw [u48,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u47_nat p]
 omega
theorem u49_nat : (u49 s).toNat=(((f%44161809120)/16332030)%52)*2:=by
 have hf:=p.fBound
 rw [u49,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u48_nat p]
 omega
theorem u50_nat : (u50 s).toNat=16582632+2*((f%44161809120)/16332030%52):=by
 have hf:=p.fBound
 rw [u50,BitVec.toNat_add,u49_nat p,show (16582632#64).toNat=16582632 from rfl]
 omega
theorem u56_nat : (u56 s).toNat=(f%44161809120)/849265560:=by
 have hf:=p.fBound
 have floor : (f%44161809120)*21720819662/2^64=(f%44161809120)/849265560 :=
  scaled_floor (d:=197889104) (by decide) (by decide) (by omega)
 rw [u56,mulhu_toNat,u10_nat p,show (21720819662#64).toNat=21720819662 from rfl]
 omega
theorem u57_nat : (u57 s).toNat=((f%44161809120)/849265560)*2:=by
 have hf:=p.fBound
 rw [u57,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u56_nat p]
 omega
theorem u58_nat : (u58 s).toNat=16582632+2*((f%44161809120)/849265560%52):=by
 have hf:=p.fBound
 rw [u58,BitVec.toNat_add,show (16582632#64).toNat=16582632 from rfl,u57_nat p]
 omega
theorem u64_nat : (u64 s).toNat=(g%19770609664)*0x4ec4ec4ec4ec4ec5/0x10000000000000000:=by
 have hg:=p.gBound
 rw [u64,mulhu_toNat,u33_nat p,const23 p.data]
 omega
theorem u65_nat : (u65 s).toNat=(g%19770609664)/52:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*0x4ec4ec4ec4ec4ec5/2^68=(g%19770609664)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u65,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u64_nat p]
 omega
theorem u66_nat : (u66 s).toNat=((g%19770609664)/52)*52:=by
 have hg:=p.gBound
 rw [u66,BitVec.toNat_mul,u65_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u67_nat : (u67 s).toNat=(g%19770609664)%52:=by
 have hg:=p.gBound
 rw [u67,BitVec.toNat_sub,u33_nat p,u66_nat p]
 omega
theorem u68_nat : (u68 s).toNat=((g%19770609664)%52)*2:=by
 have hg:=p.gBound
 rw [u68,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u67_nat p]
 omega
theorem u69_nat : (u69 s).toNat=16582632+2*((g%19770609664)/1%52):=by
 have hg:=p.gBound
 rw [u69,BitVec.toNat_add,show (16582632#64).toNat=16582632 from rfl,u68_nat p]
 omega
theorem u75_nat : (u75 s).toNat=((g%19770609664)*0x4ec4ec4ec4ec4ec5/0x10000000000000000)*268435456:=by
 have hg:=p.gBound
 rw [u75,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u64_nat p]
 omega
theorem u76_nat : (u76 s).toNat=(g%19770609664)/52:=by
 have hg:=p.gBound
 rw [u76,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u75_nat p]
 omega
theorem u77_nat : (u77 s).toNat=((g%19770609664)/52)*1321528399:=by
 have hg:=p.gBound
 rw [u77,BitVec.toNat_mul,u76_nat p,show (1321528399#64).toNat=1321528399 from rfl]
 omega
theorem u78_nat : (u78 s).toNat=((g%19770609664)/52)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/52)*1321528399/2^36=((g%19770609664)/52)/52 :=
  scaled_floor (d:=12) (by decide) (by decide) (by omega)
 rw [u78,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u77_nat p]
 omega
theorem u79_nat : (u79 s).toNat=(((g%19770609664)/52)/52)*52:=by
 have hg:=p.gBound
 rw [u79,BitVec.toNat_mul,u78_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u80_nat : (u80 s).toNat=((g%19770609664)/52)%52:=by
 have hg:=p.gBound
 rw [u80,sub32] <;> rw [u65_nat p,u79_nat p]
 all_goals omega
theorem u81_nat : (u81 s).toNat=(((g%19770609664)/52)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u81,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u80_nat p]
 omega
theorem u82_nat : (u82 s).toNat=(((g%19770609664)/52)%52)*2:=by
 have hg:=p.gBound
 rw [u82,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u81_nat p]
 omega
theorem u83_nat : (u83 s).toNat=16582632+2*((g%19770609664)/52%52):=by
 have hg:=p.gBound
 rw [u83,BitVec.toNat_add,show (16582632#64).toNat=16582632 from rfl,u82_nat p]
 omega
end A156.VerifyWalk.Ranks
end
