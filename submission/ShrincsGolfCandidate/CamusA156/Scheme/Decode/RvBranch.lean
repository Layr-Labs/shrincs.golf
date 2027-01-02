-- SPDX-License-Identifier: Apache-2.0
-- Validate the full side field, including the last digit of pass 42.
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvPass
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch
open A156.LinkedDecode.Stage1 A156.LinkedDecode.Stage2 R1R2.Wire
namespace A156.LinkedDecode.Branch
variable {verifyImage : Image} [slice : HasDecode verifyImage]
theorem decodeBytes_emit_eq (sig : Bytes 2737) :
  A156.Codec.decodeBytes (A156.Codec.emit sig)=A156.Codec.decode sig:=by
 have hlen : (A156.Codec.emit sig).length=2737:=A156.Codec.octets_length _ _
 unfold A156.Codec.decodeBytes
 rw [if_pos hlen,A156.Codec.load_emit]
theorem decode_none_iff_trailer (sig : Bytes 2737) :
  A156.Codec.decode sig=none ↔
   R1R2.Wire.side ≤ trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat:=by
 have hlen : (A156.Codec.emit sig).length=2737:=A156.Codec.octets_length _ _
 rw [← decodeBytes_emit_eq sig,A156.Codec.decodeBytes,if_pos hlen,A156.Codec.trailer_failure]
structure Post3Valid (s0 : MachineState) (sig : Bytes 2737) (s : MachineState) : Prop where
 pc : s.pc=0x3698#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfbcc4f
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat)
 tr_lt : trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat < R1R2.Wire.side
 out : Outside 0xfbc0b0 0xfbc200 s0 s
 digs : ∀ k < 168,(s.getByte (word (0xfbc0b4 + k))).toNat =
       (runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k 0
include slice in
theorem stage3_step {s0 s1 s2 : MachineState} {sig : Bytes 2737}
    (hout01 : Outside 0xfbc0b0 0xfbc200 s0 s1)
    (hp2 : Post2 s1 sig s2) (hconsts : DecodeConsts s2) :
    ∃ s3 : MachineState,Steps verifyImage s2 10 13 s3 ∧
      (∀ a,s3.getMem a=s2.getMem a) ∧
      (A156.Codec.decode sig=none→
        s3.pc=0x3ad8#64∧s3.getReg .x2=word 0xfbc0b0∧s3.getReg .x12=word 1) ∧
      (∀ v,A156.Codec.decode sig=some v→ Post3Valid s0 sig s3):=by

  have hl : (A156.Codec.emit sig).length=2737:=A156.Codec.octets_length _ _
  obtain ⟨_,hv01,_,hd⟩:=runPasses_final_trailer (A156.Codec.emit sig) hl
  let x := A156.Codec.load (A156.Codec.emit sig)
  let q := stage x 42
  let tr := trailerValue x.toNat
  let w0 := s2.getWord32 (word (0xfbc15c + 4*0))
  let w1 := s2.getWord32 (word (0xfbc15c + 4*1))
  let top := s2.getByte (word (0xfbc0b4 + 167))
  have hq : q < 2^60 := last_quotient x
  have ht : tr < 2^64 := trailer_fits x
  have hval : w0.toNat + 2^32*w1.toNat=q := by
    unfold w0 w1
    rw [hp2.limbs 0 (by decide), hp2.limbs 1 (by decide)]
    exact hv01
  have hlast : top.toNat = tr % 167:=by
    unfold top
    rw [hp2.digs 167 (by decide),hd 167 (by decide),← A156.Codec.load_value _ hl]
    rfl
  have hjoin : top.toNat + 167*q=tr:=by rw [hlast]; exact trailer_join x
  have h01 : (w1.zeroExtend 64 <<< 32) ||| w0.zeroExtend 64 = word q := by
    apply BitVec.eq_of_toNat_eq
    have hW0:=w0.isLt
    have hW1:=w1.isLt
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.zeroExtend,
      BitVec.toNat_setWidth,BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : w1.toNat < 2^64),Nat.mod_eq_of_lt (by omega : w0.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega : w1.toNat * 2^32 < 2^64),Nat.or_comm,nat_or_mul_two_pow hW0,
      word_toNat (by omega)]
    omega
  have htr : word q * word 167 + top.zeroExtend 64 = word tr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_mul,word_toNat (by omega),word_toNat (by decide),
      BitVec.zeroExtend,BitVec.toNat_setWidth,word_toNat (by omega)]
    omega
  have hpc : s2.pc=word (0x3544+4*75):=hp2.pc
  let u1:=(s2.setReg .x16 (w0.zeroExtend 64)).setPC 0x3674#64
  have st1 : Steps verifyImage s2 1 1 u1:=by
    refine step_decode (off:=75) (m:=.load .wu .x16 .x2 172#64) (c:=1) (by decide) hpc rfl rfl ?_
    have ha : s2.getReg .x2 + 172#64 = word (0xfbc15c + 4*0):=by
      change s2.getReg .x2 + 172#64 = _
      rw [hp2.sp]; decide
    have hv : accessValid (word (0xfbc15c + 4*0)) 4=true:=by decide
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha,hv,↓reduceIte,hpc]
    rfl
  let u2:=(u1.setReg .x17 (w1.zeroExtend 64)).setPC 0x3678#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_decode (off:=76) (m:=.load .wu .x17 .x2 176#64) (c:=1) (by decide) rfl rfl rfl ?_
    have ha : u1.getReg .x2 + 176#64 = word (0xfbc15c + 4*1):=by
      change s2.getReg .x2 + 176#64 = _
      rw [hp2.sp]; decide
    have hv : accessValid (word (0xfbc15c + 4*1)) 4=true:=by decide
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha,hv,↓reduceIte,hpc]
    rfl
  let u3:=(u2.setReg .x17 (w1.zeroExtend 64 <<< 32)).setPC 0x367c#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_decode (off:=77) (m:=.alu .x17 .sll (.reg .x17) (.imm 32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hp2.radix,h01,htr]
    rfl
  let u4:=(u3.setReg .x16 (word q)).setPC 0x3680#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_decode (off:=78) (m:=.alu .x16 .or (.reg .x17) (.reg .x16)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hp2.radix,h01,htr]
    rfl
  let u5:=(u4.setReg .x17 (top.zeroExtend 64)).setPC 0x3684#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_decode (off:=79) (m:=.load .bu .x17 .x2 171#64) (c:=1) (by decide) rfl rfl rfl ?_
    have ha : u4.getReg .x2 + 171#64 = word (0xfbc0b4 + 167):=by
      change s2.getReg .x2 + 171#64 = _
      rw [hp2.sp]; decide
    have hv : accessValid (word (0xfbc0b4 + 167)) 1=true:=by decide
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha,hv,↓reduceIte,hpc]
    rfl
  let u6:=(u5.setReg .x16 (word q * word 167)).setPC 0x3688#64
  have st6 : Steps verifyImage u5 1 4 u6:=by
    refine step_decode (off:=80) (m:=.alu .x16 .mul (.reg .x16) (.reg .x31)) (c:=4) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hp2.radix,h01,htr]
    rfl
  let u7:=(u6.setReg .x16 (word tr)).setPC 0x368c#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_decode (off:=81) (m:=.alu .x16 .add (.reg .x16) (.reg .x17)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hp2.radix,h01,htr]
    rfl
  let u8:=(u7.setReg .x5 (252497605879411199#64)).setPC 0x3690#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_decode (off:=82) (m:=.load .d .x5 .x13 1496#64) (c:=1) (by decide) rfl rfl rfl ?_
    have ha : u7.getReg .x13 + 1496#64 = word (0xfbd698):=by
      change s2.getReg .x13 + 1496#64 = _
      rw [hp2.a3]; decide
    have hv : accessValid (word (0xfbd698)) 8=true:=by decide
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ha,hv,↓reduceIte,hpc]
    change some ((u7.setReg .x5 (s2.getMem (word 0xfbd698))).setPC _) = _
    rw [hconsts.2]
    rfl
  let u9:=(u8.setReg .x12 (1#64)).setPC 0x3694#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_decode (off:=83) (m:=.alu .x12 .add (.reg .x0) (.imm 1#64)) (c:=1) (by decide) rfl rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hp2.radix,h01,htr]
    rfl
  let nextPc : Word:=if R1R2.Wire.side ≤ tr then 0x3ad8#64 else 0x3698#64
  let u10:=u9.setPC nextPc
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_decode (off:=84) (m := .branch .ltu .x5 .x16 1092#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr5 : u9.getReg .x5=252497605879411199#64:=by simp only [u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr16 : u9.getReg .x16=word tr:=by simp only [u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hult : BitVec.ult 252497605879411199#64 (word tr)=decide (R1R2.Wire.side ≤ tr):=by
      simp only [BitVec.ult,show (252497605879411199#64).toNat=252497605879411199 from rfl,word_toNat (by omega : tr < 2 ^ 64)]
      change decide (252497605879411199 < tr)=decide (252497605879411200 ≤ tr)
      by_cases h : 252497605879411200 ≤ tr
      · simp [h,show 252497605879411199 < tr by omega]
      · simp [h,show ¬ (252497605879411199 < tr) by omega]
    have hpc9 : u9.pc=0x3694#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr5,hr16,hult,hpc9]
    by_cases h : R1R2.Wire.side ≤ tr
    · simp only [h,decide_true,↓reduceIte,nextPc,u10]; rfl
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,u10]; rfl
  have hsteps : Steps verifyImage s2 10 13 u10 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans
      (st6.trans (st7.trans (st8.trans (st9.trans st10))))))))) rfl rfl
  have hu10_pres : ∀ r : Reg,r ∉ ([.x5,.x12,.x16,.x17] : List Reg)→ u10.getReg r=s2.getReg r:=by
    intro r hr
    have h5 : r ≠ .x5:=fun h=>hr (by simp [h])
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have h16 : r ≠ .x16:=fun h=>hr (by simp [h])
    have h17 : r ≠ .x17:=fun h=>hr (by simp [h])
    simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,
      getReg_setReg_ne _ (Ne.symm h5),getReg_setReg_ne _ (Ne.symm h12),
      getReg_setReg_ne _ (Ne.symm h16),getReg_setReg_ne _ (Ne.symm h17)]
  refine ⟨u10,hsteps,fun _=>rfl,?_,?_⟩
  · intro hnone
    have hge : R1R2.Wire.side ≤ tr:=(decode_none_iff_trailer sig).mp hnone
    refine ⟨by change nextPc = _; simp [nextPc, hge],
      (hu10_pres .x2 (by decide)).trans hp2.sp,
      by simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl⟩
  · intro v hsome
    have hlt : tr < R1R2.Wire.side:=by
      by_contra hge
      have hnone:=(decode_none_iff_trailer sig).mpr (Nat.le_of_not_lt hge)
      rw [hsome] at hnone; cases hnone
    exact {
      pc:=by change nextPc=_; simp [nextPc,Nat.not_le.mpr hlt]
      sp:=(hu10_pres .x2 (by decide)).trans hp2.sp
      ra:=(hu10_pres .x1 (by decide)).trans hp2.ra
      t2:=(hu10_pres .x7 (by decide)).trans hp2.t2
      a0:=(hu10_pres .x10 (by decide)).trans hp2.a0
      a1:=(hu10_pres .x11 (by decide)).trans hp2.a1
      a3:=(hu10_pres .x13 (by decide)).trans hp2.a3
      a4:=(hu10_pres .x14 (by decide)).trans hp2.a4
      a5:=(hu10_pres .x15 (by decide)).trans hp2.a5
      a6:=by simp only [u10,u9,u8,u7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl
      tr_lt:=hlt
      out:=Outside.trans hout01 hp2.out
      digs:=hp2.digs
    }
end A156.LinkedDecode.Branch
end Alternative2739
