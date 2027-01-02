-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankCheck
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
def u0 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x11) (s.getMem (word 0xfca758))
def u1 (s : MachineState) : Word:=(u0 s) >>> (38:Nat)
def u2 (s : MachineState) : Word:=(u1 s) * 1431655766#64
def u3 (s : MachineState) : Word:=(u2 s) >>> (32:Nat)
def u4 (s : MachineState) : Word:=(u3 s) <<< (1:Nat)
def u5 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u1 s) (u3 s)
def u6 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u5 s) (u4 s)
def u7 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x10) (s.getMem (word 0xfca680))
def u8 (s : MachineState) : Word:=(u7 s) >>> (34:Nat)
def u9 (s : MachineState) : Word:=(u8 s) * 44161809120#64
def u10 (s : MachineState) : Word:=(s.getReg .x10) - (u9 s)
def u11 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x29) (s.getMem (word 0xfca750))
def u12 (s : MachineState) : Word:=(u11 s) >>> (26:Nat)
def u13 (s : MachineState) : Word:=rv64_mulhu (u10 s) (s.getMem (word 0xfca718))










def u24 (s : MachineState) : Word:=rv64_remu (u13 s) 3102#64
def u25 (s : MachineState) : Word:=(u24 s) <<< (1:Nat)
def u26 (s : MachineState) : Word:=(u24 s) + (u6 s)
def u27 (s : MachineState) : Word:=(u25 s) + (u26 s)
def u28 (s : MachineState) : Word:=(s.getReg .x16) * 9306#64
def u29 (s : MachineState) : Word:=BinOp.eval (.w .add) (u28 s) (u27 s)
def u30 (s : MachineState) : Word:=(u29 s) <<< (2:Nat)
def u31 (s : MachineState) : Word:=(u30 s) + 16558340#64
def u32 (s : MachineState) : Word:=(u12 s) * 19770609664#64
def u33 (s : MachineState) : Word:=(s.getReg .x29) - (u32 s)
def u43 (s : MachineState) : Word:=rv64_mulhu (u10 s) 1129482622412#64
def u44 (s : MachineState) : Word:=(u43 s) * 10083#64
def u45 (s : MachineState) : Word:=(u44 s) >>> (19:Nat)
def u46 (s : MachineState) : Word:=(u45 s) * 52#64
def u47 (s : MachineState) : Word:=(u43 s) - (u46 s)
def u48 (s : MachineState) : Word:=(u47 s) &&& 65535#64
def u49 (s : MachineState) : Word:=(u48 s) <<< (1:Nat)
def u50 (s : MachineState) : Word:=(u49 s) + 16634856#64
def u56 (s : MachineState) : Word:=rv64_mulhu (u10 s) 21720819662#64
def u57 (s : MachineState) : Word:=(u56 s) <<< (1:Nat)
def u58 (s : MachineState) : Word:=16634856#64 + (u57 s)
def u64 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfca738))
def u65 (s : MachineState) : Word:=(u64 s) >>> (4:Nat)
def u66 (s : MachineState) : Word:=(u65 s) * 52#64
def u67 (s : MachineState) : Word:=(u33 s) - (u66 s)
def u68 (s : MachineState) : Word:=(u67 s) <<< (1:Nat)
def u69 (s : MachineState) : Word:=16634856#64 + (u68 s)
def u75 (s : MachineState) : Word:=(u64 s) <<< (28:Nat)
def u76 (s : MachineState) : Word:=(u75 s) >>> (32:Nat)
def u77 (s : MachineState) : Word:=(u76 s) * 1321528399#64
def u78 (s : MachineState) : Word:=(u77 s) >>> (36:Nat)
def u79 (s : MachineState) : Word:=(u78 s) * 52#64
def u80 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u65 s) (u79 s)
def u81 (s : MachineState) : Word:=(u80 s) <<< (32:Nat)
def u82 (s : MachineState) : Word:=(u81 s) >>> (31:Nat)
def u83 (s : MachineState) : Word:=16634856#64 + (u82 s)
def u89 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfca720))
def u90 (s : MachineState) : Word:=(u89 s) * 82595525#64
def u91 (s : MachineState) : Word:=(u90 s) >>> (32:Nat)
def u92 (s : MachineState) : Word:=(u91 s) * 52#64
def u93 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u89 s) (u92 s)
def u94 (s : MachineState) : Word:=(u93 s) <<< (32:Nat)
def u95 (s : MachineState) : Word:=(u94 s) >>> (31:Nat)
def u96 (s : MachineState) : Word:=16634856#64 + (u95 s)
def u102 (s : MachineState) : Word:=rv64_mulhu (u33 s) (s.getMem (word 0xfca740))
def u103 (s : MachineState) : Word:=(u102 s) * 82595525#64
def u104 (s : MachineState) : Word:=(u103 s) >>> (32:Nat)
def u105 (s : MachineState) : Word:=(u104 s) * 52#64
def u106 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u102 s) (u105 s)
def u107 (s : MachineState) : Word:=(u106 s) <<< (32:Nat)
def u108 (s : MachineState) : Word:=(u107 s) >>> (31:Nat)
def u109 (s : MachineState) : Word:=16634856#64 + (u108 s)
def u115 (s : MachineState) : Word:=rv64_mulhu (u33 s) 2522936663210#64
def u116 (s : MachineState) : Word:=(u115 s) * 10083#64
def u117 (s : MachineState) : Word:=(u116 s) >>> (19:Nat)
def u118 (s : MachineState) : Word:=(u117 s) * 52#64
def u119 (s : MachineState) : Word:=(u115 s) - (u118 s)
def u120 (s : MachineState) : Word:=(u119 s) &&& 65535#64
def u121 (s : MachineState) : Word:=(u120 s) <<< (1:Nat)
def u122 (s : MachineState) : Word:=16634856#64 + (u121 s)
def u128 (s : MachineState) : Word:=rv64_mulhu (u33 s) 48518012755#64
def u129 (s : MachineState) : Word:=(u128 s) <<< (1:Nat)
def u130 (s : MachineState) : Word:=16634856#64 + (u129 s)
def u136 (s : MachineState) : Word:=rv64_mulhu (s.getReg .x12) (s.getMem (word 0xfca708))
def u137 (s : MachineState) : Word:=(u136 s) >>> (27:Nat)
def u138 (s : MachineState) : Word:=(u137 s) * 570306048#64
def u139 (s : MachineState) : Word:=(s.getReg .x12) - (u138 s)
def u140 (s : MachineState) : Word:=BinOp.eval (.w .srl) (u139 s) 8#64
def u141 (s : MachineState) : Word:=(u140 s) * 601515#64
def u142 (s : MachineState) : Word:=(u141 s) >>> (34:Nat)
def u143 (s : MachineState) : Word:=(u142 s) * 7311616#64
def u144 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u139 s) (u143 s)
def u145 (s : MachineState) : Word:=(u144 s) <<< (32:Nat)
def u146 (s : MachineState) : Word:=(u145 s) >>> (32:Nat)
def u147 (s : MachineState) : Word:=(u146 s) * 1321528399#64
def u148 (s : MachineState) : Word:=(u147 s) >>> (36:Nat)
def u149 (s : MachineState) : Word:=(u148 s) * 52#64
def u150 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u144 s) (u149 s)
def u151 (s : MachineState) : Word:=(u150 s) <<< (1:Nat)
def u152 (s : MachineState) : Word:=16634856#64 + (u151 s)
def u158 (s : MachineState) : Word:=(u148 s) * 82595525#64
def u159 (s : MachineState) : Word:=(u158 s) >>> (32:Nat)
def u160 (s : MachineState) : Word:=(u159 s) * 52#64
def u161 (s : MachineState) : Word:=BinOp.eval (.w .sub) (u148 s) (u160 s)
def u162 (s : MachineState) : Word:=(u161 s) <<< (32:Nat)
def u163 (s : MachineState) : Word:=(u162 s) >>> (31:Nat)
def u164 (s : MachineState) : Word:=16634856#64 + (u163 s)
def u170 (s : MachineState) : Word:=rv64_mulhu (u145 s) 0x60f25deb00000000#64
def u171 (s : MachineState) : Word:=(u170 s) >>> (42:Nat)
def u172 (s : MachineState) : Word:=(u171 s) <<< (48:Nat)
def u173 (s : MachineState) : Word:=rv64_mulhu (u172 s) 1321533440#64
def u174 (s : MachineState) : Word:=(u173 s) >>> (20:Nat)
def u175 (s : MachineState) : Word:=(u174 s) * 52#64
def u176 (s : MachineState) : Word:=(u171 s) - (u175 s)
def u177 (s : MachineState) : Word:=(u176 s) &&& 65535#64
def u178 (s : MachineState) : Word:=(u177 s) <<< (1:Nat)
def u179 (s : MachineState) : Word:=16634856#64 + (u178 s)
def u185 (s : MachineState) : Word:=rv64_mulhu (u145 s) 0x7751aeab00000000#64
def u186 (s : MachineState) : Word:=(u185 s) >>> (47:Nat)
def u187 (s : MachineState) : Word:=(u186 s) &&& 0xfffffffffffffffe#64
def u188 (s : MachineState) : Word:=16634856#64 + (u187 s)
def u194 (s : MachineState) : Word:=(u142 s) <<< (1:Nat)
def u195 (s : MachineState) : Word:=(u194 s) + 16634500#64
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
variable {s : MachineState}
theorem const27 (d : Data s) :
  (s.getMem (word 0xfca758)).toNat=0x6f3a14e59dd4f17d:=by
 rw [show 0xfca758=0xfca680 + 8*27 by decide,d _ (by decide)]
 decide +kernel
theorem const0 (d : Data s) :
  (s.getMem (word 0xfca680)).toNat=0x6396e099aca468d1:=by
 rw [show 0xfca680=0xfca680 + 8*0 by decide,d _ (by decide)]
 decide +kernel
theorem const26 (d : Data s) :
  (s.getMem (word 0xfca750)).toNat=0xde7429cb3ba9e3:=by
 rw [show 0xfca750=0xfca680 + 8*26 by decide,d _ (by decide)]
 decide +kernel
theorem const19 (d : Data s) :
  (s.getMem (word 0xfca718)).toNat=0xc728e45561c7f:=by
 rw [show 0xfca718=0xfca680 + 8*19 by decide,d _ (by decide)]
 decide +kernel
theorem const5 (d : Data s) :
  (s.getMem (word 0xfca6a8)).toNat=67377982590802:=by
 rw [show 0xfca6a8=0xfca680 + 8*5 by decide,d _ (by decide)]
 decide +kernel
theorem const23 (d : Data s) :
  (s.getMem (word 0xfca738)).toNat=0x4ec4ec4ec4ec4ec5:=by
 rw [show 0xfca738=0xfca680 + 8*23 by decide,d _ (by decide)]
 decide +kernel
theorem const20 (d : Data s) :
  (s.getMem (word 0xfca720)).toNat=6822020737318622:=by
 rw [show 0xfca720=0xfca680 + 8*20 by decide,d _ (by decide)]
 decide +kernel
theorem const24 (d : Data s) :
  (s.getMem (word 0xfca740)).toNat=0x7751aeaad271:=by
 rw [show 0xfca740=0xfca680 + 8*24 by decide,d _ (by decide)]
 decide +kernel
theorem const17 (d : Data s) :
  (s.getMem (word 0xfca708)).toNat=0x3c3f75fc6028ad79:=by
 rw [show 0xfca708=0xfca680 + 8*17 by decide,d _ (by decide)]
 decide +kernel
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
structure Feed (s : MachineState) (f g h w a : Nat) : Prop where
 data : Data s
 fReg : (s.getReg .x10).toNat=f
 wReg : (s.getReg .x11).toNat=w
 hReg : (s.getReg .x12).toNat=h
 aReg : (s.getReg .x16).toNat=a
 gReg : (s.getReg .x29).toNat=g
 fBound : f < 2^60
 gBound : g < 2^59
 hBound : h < 2^60
 aBound : a < 2
 wBound : w < 2^64
 joined : w/32=g
theorem narrow_sign (x : BitVec 32) (h : x.toNat < 2^31) :
  (x.signExtend 64).toNat=x.toNat:=by
 rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,
  decide_eq_false (by omega : ¬ 2^(32-1) ≤ x.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 omega
theorem sub32 (x y : Word) (hy : y.toNat ≤ x.toNat) (b : x.toNat-y.toNat < 2^31) :
  (BinOp.eval (.w .sub) x y).toNat=x.toNat-y.toNat:=by
 rw [BinOp.eval,sub_word,narrow_sign]
 all_goals rw [BitVec.toNat_setWidth,BitVec.toNat_sub];omega
theorem add32 (x y : Word) (b : x.toNat+y.toNat < 2^31) :
   (BinOp.eval (.w .add) x y).toNat=x.toNat+y.toNat:=by
 rw [BinOp.eval,wordResult,BitVec.truncate,← BitVec.setWidth_add _ _ (by decide),
   narrow_sign]
 all_goals rw [BitVec.toNat_setWidth,BitVec.toNat_add];omega
theorem shr32 (x : Word) (b : x.toNat < 2^32) :
  (BinOp.eval (.w .srl) x 8#64).toNat=x.toNat/256:=by
 change ((x.setWidth 32 >>> (8:Nat)).signExtend 64).toNat=_
 rw [narrow_sign]
 all_goals rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth];omega
theorem clear_low (x : Word) : (x &&& 0xfffffffffffffffe#64).toNat=x.toNat/2*2:=by
 have h : x &&& 0xfffffffffffffffe#64=((x >>> (1:Nat)) <<< (1:Nat)):=by
   apply BitVec.eq_of_getLsbD_eq;intro i hi
   have mask : (0xfffffffffffffffe#64).getLsbD i=decide (1 ≤ i):=by revert i;decide
   rw [BitVec.getLsbD_and,mask,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
   by_cases h0 : i=0
   · subst i;simp
   simp [hi,show ¬ i < 1 by omega,show 1 ≤ i by omega,show 1+(i-1)=i by omega]
 rw [h,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 omega
end A156.VerifyWalk.Ranks
end
