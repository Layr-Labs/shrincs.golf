-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankStartNat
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
theorem u89_nat : (u89 s).toNat=(g%19770609664)/2704:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*6822020737318622/2^64=(g%19770609664)/2704 :=
  scaled_floor (d:=2272) (by decide) (by decide) (by omega)
 rw [u89,mulhu_toNat,u33_nat p,const20 p.data]
 omega
theorem u90_nat : (u90 s).toNat=((g%19770609664)/2704)*82595525:=by
 have hg:=p.gBound
 rw [u90,BitVec.toNat_mul,u89_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u91_nat : (u91 s).toNat=((g%19770609664)/2704)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/2704)*82595525/2^32=((g%19770609664)/2704)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u91,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u90_nat p]
 omega
theorem u92_nat : (u92 s).toNat=(((g%19770609664)/2704)/52)*52:=by
 have hg:=p.gBound
 rw [u92,BitVec.toNat_mul,u91_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u93_nat : (u93 s).toNat=((g%19770609664)/2704)%52:=by
 have hg:=p.gBound
 rw [u93,sub32] <;> rw [u89_nat p,u92_nat p]
 all_goals omega
theorem u94_nat : (u94 s).toNat=(((g%19770609664)/2704)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u94,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u93_nat p]
 omega
theorem u95_nat : (u95 s).toNat=(((g%19770609664)/2704)%52)*2:=by
 have hg:=p.gBound
 rw [u95,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u94_nat p]
 omega
theorem u96_nat : (u96 s).toNat=16712400+2*((g%19770609664)/2704%52):=by
 have hg:=p.gBound
 rw [u96,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u95_nat p]
 omega
theorem u102_nat : (u102 s).toNat=(g%19770609664)/140608:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*0x7751aeaad271/2^64=(g%19770609664)/140608 :=
  scaled_floor (d:=61760) (by decide) (by decide) (by omega)
 rw [u102,mulhu_toNat,u33_nat p,const24 p.data]
 omega
theorem u103_nat : (u103 s).toNat=((g%19770609664)/140608)*82595525:=by
 have hg:=p.gBound
 rw [u103,BitVec.toNat_mul,u102_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u104_nat : (u104 s).toNat=((g%19770609664)/140608)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/140608)*82595525/2^32=((g%19770609664)/140608)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u104,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u103_nat p]
 omega
theorem u105_nat : (u105 s).toNat=(((g%19770609664)/140608)/52)*52:=by
 have hg:=p.gBound
 rw [u105,BitVec.toNat_mul,u104_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u106_nat : (u106 s).toNat=((g%19770609664)/140608)%52:=by
 have hg:=p.gBound
 rw [u106,sub32] <;> rw [u102_nat p,u105_nat p]
 all_goals omega
theorem u107_nat : (u107 s).toNat=(((g%19770609664)/140608)%52)*4294967296:=by
 have hg:=p.gBound
 rw [u107,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u106_nat p]
 omega
theorem u108_nat : (u108 s).toNat=(((g%19770609664)/140608)%52)*2:=by
 have hg:=p.gBound
 rw [u108,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u107_nat p]
 omega
theorem u109_nat : (u109 s).toNat=16712400+2*((g%19770609664)/140608%52):=by
 have hg:=p.gBound
 rw [u109,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u108_nat p]
 omega
theorem u115_nat : (u115 s).toNat=(g%19770609664)/7311616:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*2522936663210/2^64=(g%19770609664)/7311616 :=
  scaled_floor (d:=3295744) (by decide) (by decide) (by omega)
 rw [u115,mulhu_toNat,u33_nat p,show (2522936663210#64).toNat=2522936663210 from rfl]
 omega
theorem u116_nat : (u116 s).toNat=((g%19770609664)/7311616)*10083:=by
 have hg:=p.gBound
 rw [u116,BitVec.toNat_mul,u115_nat p,show (10083#64).toNat=10083 from rfl]
 omega
theorem u117_nat : (u117 s).toNat=((g%19770609664)/7311616)/52:=by
 have hg:=p.gBound
 have floor : ((g%19770609664)/7311616)*10083/2^19=((g%19770609664)/7311616)/52 :=
  scaled_floor (d:=28) (by decide) (by decide) (by omega)
 rw [u117,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u116_nat p]
 omega
theorem u118_nat : (u118 s).toNat=(((g%19770609664)/7311616)/52)*52:=by
 have hg:=p.gBound
 rw [u118,BitVec.toNat_mul,u117_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u119_nat : (u119 s).toNat=((g%19770609664)/7311616)%52:=by
 have hg:=p.gBound
 rw [u119,BitVec.toNat_sub,u115_nat p,u118_nat p]
 omega
theorem u120_nat : (u120 s).toNat=((g%19770609664)/7311616)%52:=by
 have hg:=p.gBound
 rw [u120,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u119_nat p]
 omega
theorem u121_nat : (u121 s).toNat=(((g%19770609664)/7311616)%52)*2:=by
 have hg:=p.gBound
 rw [u121,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u120_nat p]
 omega
theorem u122_nat : (u122 s).toNat=16712400+2*((g%19770609664)/7311616%52):=by
 have hg:=p.gBound
 rw [u122,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u121_nat p]
 omega
theorem u128_nat : (u128 s).toNat=(g%19770609664)/380204032:=by
 have hg:=p.gBound
 have floor : (g%19770609664)*48518012755/2^64=(g%19770609664)/380204032 :=
  scaled_floor (d:=368876544) (by decide) (by decide) (by omega)
 rw [u128,mulhu_toNat,u33_nat p,show (48518012755#64).toNat=48518012755 from rfl]
 omega
theorem u129_nat : (u129 s).toNat=((g%19770609664)/380204032)*2:=by
 have hg:=p.gBound
 rw [u129,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u128_nat p]
 omega
theorem u130_nat : (u130 s).toNat=16712400+2*((g%19770609664)/380204032%52):=by
 have hg:=p.gBound
 rw [u130,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u129_nat p]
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
theorem u136_nat : (u136 s).toNat=h*0x3c3f75fc6028ad79/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u136,mulhu_toNat,p.hReg,const17 p.data]
 omega
theorem u137_nat : (u137 s).toNat=h/570306048:=by
 have hh:=p.hBound
 have floor : h*0x3c3f75fc6028ad79/2^91=h/570306048 :=
  scaled_floor (d:=104447488) (by decide) (by decide) (by omega)
 rw [u137,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u136_nat p]
 omega
theorem u138_nat : (u138 s).toNat=(h/570306048)*570306048:=by
 have hh:=p.hBound
 rw [u138,BitVec.toNat_mul,u137_nat p,show (570306048#64).toNat=570306048 from rfl]
 omega
theorem u139_nat : (u139 s).toNat=h%570306048:=by
 have hh:=p.hBound
 rw [u139,BitVec.toNat_sub,p.hReg,u138_nat p]
 omega
theorem u140_nat : (u140 s).toNat=(h%570306048)/256:=by
 have hh:=p.hBound
 rw [u140,shr32] <;> rw [u139_nat p]
 all_goals omega
theorem u141_nat : (u141 s).toNat=((h%570306048)/256)*601515:=by
 have hh:=p.hBound
 rw [u141,BitVec.toNat_mul,u140_nat p,show (601515#64).toNat=601515 from rfl]
 omega
theorem u142_nat : (u142 s).toNat=(h%570306048)/7311616:=by
 have hh:=p.hBound
 have floor : ((h%570306048)/256)*601515/2^34=((h%570306048)/256)/28561 :=
  scaled_floor (d:=731) (by decide) (by decide) (by omega)
 rw [u142,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u141_nat p]
 omega
theorem u143_nat : (u143 s).toNat=((h%570306048)/7311616)*7311616:=by
 have hh:=p.hBound
 rw [u143,BitVec.toNat_mul,u142_nat p,show (7311616#64).toNat=7311616 from rfl]
 omega
theorem u144_nat : (u144 s).toNat=(h%570306048)%7311616:=by
 have hh:=p.hBound
 rw [u144,sub32] <;> rw [u139_nat p,u143_nat p]
 all_goals omega
theorem u145_nat : (u145 s).toNat=((h%570306048)%7311616)*4294967296:=by
 have hh:=p.hBound
 rw [u145,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u144_nat p]
 omega
theorem u146_nat : (u146 s).toNat=(h%570306048)%7311616:=by
 have hh:=p.hBound
 rw [u146,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u145_nat p]
 omega
theorem u147_nat : (u147 s).toNat=((h%570306048)%7311616)*1321528399:=by
 have hh:=p.hBound
 rw [u147,BitVec.toNat_mul,u146_nat p,show (1321528399#64).toNat=1321528399 from rfl]
 omega
theorem u148_nat : (u148 s).toNat=((h%570306048)%7311616)/52:=by
 have hh:=p.hBound
 have floor : ((h%570306048)%7311616)*1321528399/2^36=((h%570306048)%7311616)/52 :=
  scaled_floor (d:=12) (by decide) (by decide) (by omega)
 rw [u148,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u147_nat p]
 omega
theorem u149_nat : (u149 s).toNat=(((h%570306048)%7311616)/52)*52:=by
 have hh:=p.hBound
 rw [u149,BitVec.toNat_mul,u148_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u150_nat : (u150 s).toNat=((h%570306048)%7311616)%52:=by
 have hh:=p.hBound
 rw [u150,sub32] <;> rw [u144_nat p,u149_nat p]
 all_goals omega
theorem u151_nat : (u151 s).toNat=(((h%570306048)%7311616)%52)*2:=by
 have hh:=p.hBound
 rw [u151,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u150_nat p]
 omega
theorem u152_nat : (u152 s).toNat=16712400+2*(((h%570306048)%7311616)/1%52):=by
 have hh:=p.hBound
 rw [u152,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u151_nat p]
 omega
theorem u158_nat : (u158 s).toNat=(((h%570306048)%7311616)/52)*82595525:=by
 have hh:=p.hBound
 rw [u158,BitVec.toNat_mul,u148_nat p,show (82595525#64).toNat=82595525 from rfl]
 omega
theorem u159_nat : (u159 s).toNat=(((h%570306048)%7311616)/52)/52:=by
 have hh:=p.hBound
 have floor : (((h%570306048)%7311616)/52)*82595525/2^32=(((h%570306048)%7311616)/52)/52 :=
  scaled_floor (d:=4) (by decide) (by decide) (by omega)
 rw [u159,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u158_nat p]
 omega
theorem u160_nat : (u160 s).toNat=((((h%570306048)%7311616)/52)/52)*52:=by
 have hh:=p.hBound
 rw [u160,BitVec.toNat_mul,u159_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u161_nat : (u161 s).toNat=(((h%570306048)%7311616)/52)%52:=by
 have hh:=p.hBound
 rw [u161,sub32] <;> rw [u148_nat p,u160_nat p]
 all_goals omega
theorem u162_nat : (u162 s).toNat=((((h%570306048)%7311616)/52)%52)*4294967296:=by
 have hh:=p.hBound
 rw [u162,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u161_nat p]
 omega
theorem u163_nat : (u163 s).toNat=((((h%570306048)%7311616)/52)%52)*2:=by
 have hh:=p.hBound
 rw [u163,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u162_nat p]
 omega
theorem u164_nat : (u164 s).toNat=16712400+2*(((h%570306048)%7311616)/52%52):=by
 have hh:=p.hBound
 rw [u164,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u163_nat p]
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
theorem u170_nat : (u170 s).toNat=(((h%570306048)%7311616)*4294967296)*0x60f25deb00000000/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u170,mulhu_toNat,u145_nat p,show (0x60f25deb00000000#64).toNat=0x60f25deb00000000 from rfl]
 omega
theorem u171_nat : (u171 s).toNat=((h%570306048)%7311616)/2704:=by
 have hh:=p.hBound
 have floor : ((h%570306048)%7311616)*0x60f25deb00000000/2^74=((h%570306048)%7311616)/2704 :=
  scaled_floor (d:=2405181685760) (by decide) (by decide) (by omega)
 rw [u171,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u170_nat p]
 omega
theorem u172_nat : (u172 s).toNat=(((h%570306048)%7311616)/2704)*281474976710656:=by
 have hh:=p.hBound
 rw [u172,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u171_nat p]
 omega
theorem u173_nat : (u173 s).toNat=((((h%570306048)%7311616)/2704)*281474976710656)*1321533440/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u173,mulhu_toNat,u172_nat p,show (1321533440#64).toNat=1321533440 from rfl]
 omega
theorem u174_nat : (u174 s).toNat=(((h%570306048)%7311616)/2704)/52:=by
 have hh:=p.hBound
 have floor : (((h%570306048)%7311616)/2704)*1321533440/2^36=(((h%570306048)%7311616)/2704)/52 :=
  scaled_floor (d:=262144) (by decide) (by decide) (by omega)
 rw [u174,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u173_nat p]
 omega
theorem u175_nat : (u175 s).toNat=((((h%570306048)%7311616)/2704)/52)*52:=by
 have hh:=p.hBound
 rw [u175,BitVec.toNat_mul,u174_nat p,show (52#64).toNat=52 from rfl]
 omega
theorem u176_nat : (u176 s).toNat=(((h%570306048)%7311616)/2704)%52:=by
 have hh:=p.hBound
 rw [u176,BitVec.toNat_sub,u171_nat p,u175_nat p]
 omega
theorem u177_nat : (u177 s).toNat=(((h%570306048)%7311616)/2704)%52:=by
 have hh:=p.hBound
 rw [u177,BitVec.toNat_and,show (65535#64).toNat=2^16-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,u176_nat p]
 omega
theorem u178_nat : (u178 s).toNat=((((h%570306048)%7311616)/2704)%52)*2:=by
 have hh:=p.hBound
 rw [u178,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u177_nat p]
 omega
theorem u179_nat : (u179 s).toNat=16712400+2*(((h%570306048)%7311616)/2704%52):=by
 have hh:=p.hBound
 rw [u179,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u178_nat p]
 omega
theorem u185_nat : (u185 s).toNat=(((h%570306048)%7311616)*4294967296)*0x7751aeab00000000/0x10000000000000000:=by
 have hh:=p.hBound
 rw [u185,mulhu_toNat,u145_nat p,show (0x7751aeab00000000#64).toNat=0x7751aeab00000000 from rfl]
 omega
theorem u186_nat : (u186 s).toNat=((h%570306048)%7311616)/70304:=by
 have hh:=p.hBound
 have floor : ((h%570306048)%7311616)*0x7751aeab00000000/2^79=((h%570306048)%7311616)/70304 :=
  scaled_floor (d:=53738630807552) (by decide) (by decide) (by omega)
 rw [u186,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,u185_nat p]
 omega
theorem u187_nat : (u187 s).toNat=((h%570306048)%7311616)/140608*2:=by
 have hh:=p.hBound
 rw [u187,clear_low,u186_nat p]
 omega
theorem u188_nat : (u188 s).toNat=16712400+2*(((h%570306048)%7311616)/140608%52):=by
 have hh:=p.hBound
 rw [u188,BitVec.toNat_add,show (16712400#64).toNat=16712400 from rfl,u187_nat p]
 omega
theorem u194_nat : (u194 s).toNat=((h%570306048)/7311616)*2:=by
 have hh:=p.hBound
 rw [u194,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,u142_nat p]
 omega
theorem u195_nat : (u195 s).toNat=16712244+2*((h%570306048)/7311616):=by
 have hh:=p.hBound
 rw [u195,BitVec.toNat_add,u194_nat p,show (16712244#64).toNat=16712244 from rfl]
 omega
end A156.VerifyWalk.Ranks
end
