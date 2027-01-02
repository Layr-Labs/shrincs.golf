-- SPDX-License-Identifier: Apache-2.0
-- All 41 input limbs use overlapping reads. The last read includes the
-- final byte at 2736, and uses the zero-extension of the last word at 2740.
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvFrame
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch
namespace A156.LinkedDecode.Stage1
variable {verifyImage : Image} [slice : HasDecode verifyImage]
def raw {n : Nat} (v : Bytes n) (k : Nat) := v.extractLsb' (64*k) 64
theorem raw_half {n : Nat} (v : Bytes n) (i : Nat) :
    extractWord32 (raw v (i/2)) (i%2) = v.extractLsb' (32*i) 32 := by
  unfold raw
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
  simp only [show i%2*32+j < 64 by omega,
    decide_true,Bool.true_and]
  congr 1
  omega
theorem raw_limb {n : Nat} (v : Bytes n) (i : Nat) :
    (extractWord32 (raw v (i/2)) (i%2)).toNat=Vector156.limb v.toNat i:=by
  rw [raw_half,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      Vector156.limb,R1R2.Wire.base,Nat.pow_mul]
def Stored {n : Nat} (s : MachineState) (base : Nat) (v : Bytes n) : Prop :=
  ∀ k,8*k < n→ s.getMem (word (base+8*k))=raw v k
theorem Stored.keep {n base : Nat} {s t : MachineState} {v : Bytes n}
    (cur : Stored s base v)
    (stable : ∀ k,8*k < n→ t.getMem (word (base+8*k))=s.getMem (word (base+8*k))) :
    Stored t base v:=fun k h ↦ (stable k h).trans (cur k h)
theorem Stored.limb {n a : Nat} {s : MachineState} {v : Bytes n}
    (cur : Stored s a v) (aligned : a % 8=0) (fits : a + n + 3 ≤ MEMORY_BYTES)
    (i : Nat) (inside : 8*(i/2) < n) :
    accessValid (word (a+4*i)) 4=true ∧
    (s.getWord32 (word (a+4*i))).toNat=Vector156.limb v.toNat i:=by
  unfold MEMORY_BYTES at fits
  have pos : (word (a+4*i)).toNat=a+4*i:=by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ha : alignToDword (word (a+4*i))=word (a+8*(i/2)):=by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,pos,word,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a+8*(i/2)<2^64 by omega)]
    omega
  have hb : byteOffset (word (a+4*i)) / 4=i%2:=by
    rw [byteOffset_eq,pos]
    omega
  constructor
  · simp only [accessValid,rangeValid,pos,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [MachineState.getWord32,ha,hb,cur _ (by omega)]
  exact raw_limb v i
structure Loaded (s : MachineState) : Prop where
 pc : s.pc=0x3544
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfbcc4f
 s0 : s.getReg .x8=word 0xfbc450
 src : s.getReg .x10=word 80
 dst : s.getReg .x11=word 0xfbc450
 hi : s.getReg .x12=word 2656
 aux : s.getReg .x13=word 0xfbd0c0
 last : s.getReg .x14=word 2600
 tmp : s.getReg .x15=word 2127
 stop : s.getReg .x16=word 2820
 buf : s.getReg .x17=word 0xfbc15c
theorem stored_sig_word (s : MachineState) (sig : Bytes 2736) (h : Stored s 80 sig)
  (i : Nat) (hi : i < 684) :
  accessValid (word (80 + 4 * i)) 4=true ∧
  (s.getWord32 (word (80 + 4 * i))).toNat=srcWord (A156.Codec.emit sig) i:=by
 have hl:=h.limb (by decide) (by decide) i (by omega)
 have hlen : (A156.Codec.emit sig).length=2736:=A156.Codec.octets_length _ _
 have he:=A156.Codec.load_value (A156.Codec.emit sig) hlen
 rw [A156.Codec.load_emit] at he
 refine ⟨hl.1,?_⟩
 rw [hl.2,he,srcWord_eq_limb (A156.Codec.emit sig) i]
private theorem stored_sig_word_pad (s : MachineState) (sig : Bytes 2736) (h : Stored s 80 sig)
  (hpad : s.getMem (word 2816) = 0#64) (i : Nat) (hi : i < 685) :
  (s.getWord32 (word (80 + 4 * i))).toNat=srcWord (A156.Codec.emit sig) i:=by
 by_cases hlt : i < 684
 · exact (stored_sig_word s sig h i hlt).2
 · have heq : i = 684 := by omega
   subst heq
   have hmem : s.getWord32 (word (80 + 4 * 684)) = 0#32 := by
     simp only [MachineState.getWord32]
     have ha : alignToDword (word (80 + 4 * 684)) = word 2816 := rfl
     rw [ha, hpad]; rfl
   rw [hmem]
   have hlen : (A156.Codec.emit sig).length=2736:=A156.Codec.octets_length _ _
   have he:=A156.Codec.load_value (A156.Codec.emit sig) hlen
   rw [A156.Codec.load_emit] at he
   rw [srcWord_eq_limb, ← he, Vector156.limb]
   have hpow : R1R2.Wire.base ^ 684 = 2 ^ (8 * 2736) := by rw [R1R2.Wire.base, ← Nat.pow_mul]
   have hlt2 : sig.toNat < R1R2.Wire.base ^ 684 := hpow.symm ▸ sig.isLt
   rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]; rfl
private theorem combine_limb_toNat (w0 w1 : BitVec 32) :
   let t0 : Word:=(wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 27#64)).signExtend 64
   let t1 : Word:=(w1.signExtend 64) <<< 5
   ((t1 ||| t0).truncate 32).toNat=w0.toNat / 2 ^ 27 + 32 * (w1.toNat % 2 ^ 27):=by
 have ht0 : wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 27#64)=w0 >>> 27:=by
   rw [truncate_signExtend_32]
   rfl
 dsimp only
 rw [ht0]
 have hw0 : (w0 >>> 27).toNat=w0.toNat / 2 ^ 27:=by
   rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have hw0_lt : w0.toNat / 2 ^ 27 < 2 ^ 5:=by
   have:=w0.isLt; omega
 have h2 : (((w1.signExtend 64) <<< 5) ||| (w0 >>> 27).signExtend 64).truncate 32 =
     (w1 <<< 5) ||| (w0 >>> 27):=by
   apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [BitVec.truncate,BitVec.getLsbD_setWidth,BitVec.getLsbD_or,
     BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,
     hi,decide_true,Bool.true_and,show i < 64 by omega,↓reduceIte]
   by_cases h3 : i < 5
   · simp [h3]
   · simp [h3,show i - 5 < 32 by omega,show i - 5 < 64 by omega]
 rw [h2,BitVec.toNat_or]
 have hsh : (w1 <<< 5).toNat=(w1.toNat % 2 ^ 27) * 32:=by
   rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
   have:=w1.isLt
   omega
 rw [hsh,hw0,Nat.or_comm]
 have hdisj : (w0.toNat / 2 ^ 27) ||| ((w1.toNat % 2 ^ 27) * 2 ^ 5) =
     w0.toNat / 2 ^ 27 + (w1.toNat % 2 ^ 27) * 2 ^ 5 :=
   nat_or_mul_two_pow hw0_lt
 change (w0.toNat / 2 ^ 27) ||| ((w1.toNat % 2 ^ 27) * 2 ^ 5)=_
 rw [hdisj,show (2 : Nat) ^ 5=32 from rfl,Nat.mul_comm 32 (w1.toNat % 2 ^ 27)]
private theorem initLimbs_getD_lt41 (src : Nat→ Nat) {i : Nat} (hi : i < 41) :
    (initLimbs src).getD i 0=src (643 + i) / 2 ^ 27 + 32 * (src (644 + i) % 2 ^ 27):=by
  unfold initLimbs
  simp [List.getD_eq_getElem?_getD,hi]
structure LoopInv (s0 : MachineState) (src : Nat → Nat) (k : Nat) (s : MachineState) : Prop where
 pc : s.pc=if k < 41 then 0x3544#64 else 0x3568#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfbcc4f
 s0r : s.getReg .x8=word 0xfbc450
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a2 : s.getReg .x12=word (2656 + 4 * k)
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word 2820
 a7 : s.getReg .x17=word (0xfbc15c + 4 * k)
 out : Outside 0xfbc158 0xfbc200 s0 s
 vals : ∀ i < k,(s.getWord32 (word (0xfbc15c + 4 * i))).toNat =
          (initLimbs src).getD i 0
private theorem memPC (s : MachineState) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl
private theorem memReg (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := MachineState.getMem_setReg ..

private theorem write_limb {s5 : MachineState} {src : Nat → Nat} {k : Nat} (hk : k < 41)
    (prior : ∀ i < k,(s5.getWord32 (word (0xfbc15c + 4 * i))).toNat = (initLimbs src).getD i 0)
    (v : BitVec 32) (hv : v.toNat = (initLimbs src).getD k 0) :
    ∀ i < k+1,((s5.setWord32 (word (0xfbc15c + 4*k)) v).getWord32 (word (0xfbc15c + 4*i))).toNat =
       (initLimbs src).getD i 0 := by
  intro i hi
  by_cases hik : i=k
  · subst hik
    rw [getWord32_setWord32_eq]
    exact hv
  · have hne := word_ne_of_ne (by omega) (by omega) (show 0xfbc15c + 4 * k ≠ 0xfbc15c + 4 * i by omega)
    have ha4 : (word (0xfbc15c + 4 * k)).toNat % 4=0:=by rw [word_toNat (by omega)]; omega
    have ha4' : (word (0xfbc15c + 4 * i)).toNat % 4 = 0 := by rw [word_toNat (by omega)]; omega
    rw [getWord32_setWord32_ne s5 ha4 ha4' hne]
    exact prior i (by omega)
private theorem readPC (s : MachineState) (pc a : Word) : (s.setPC pc).getWord32 a=s.getWord32 a := rfl
private theorem readReg (s : MachineState) (r : Reg) (x a : Word) : (s.setReg r x).getWord32 a=s.getWord32 a := by simp only [MachineState.getWord32,memReg]
include slice in
private theorem loop_step {s0 s : MachineState} {src : Nat → Nat}
    (hsrc : ∀ i < 685,(s.getWord32 (word (80 + 4*i))).toNat = src i) {k : Nat} (hk : k < 41) (inv : LoopInv s0 src k s) :
    ∃ t,Steps verifyImage s 9 9 t∧LoopInv s0 src (k + 1) t:=by
  have hpc0 : s.pc=word (0x3544 + 4 * 0):=by rw [inv.pc,if_pos hk]; rfl
  have hneg4 : (-4#64 : Word).toNat=2 ^ 64 - 4:=rfl
  have hw0_eq : s.getReg .x12 + (-4#64)=word (80 + 4 * (643 + k)):=by
    rw [inv.a2]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,word_toNat (by omega),hneg4,word_toNat (by omega)]
    omega
  have hw1_eq : s.getReg .x12 + 0#64=word (80 + 4 * (644 + k)):=by
    rw [inv.a2,BitVec.add_zero]; congr 1; omega
  have hdst_eq : s.getReg .x17 + 0#64=word (0xfbc15c + 4 * k):=by
    rw [inv.a7,BitVec.add_zero]
  have hsig0 : accessValid (word (80 + 4 * (643 + k))) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  have hsig1 : accessValid (word (80 + 4 * (644 + k))) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  have hvd : accessValid (word (0xfbc15c + 4 * k)) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let w0 : BitVec 32:=s.getWord32 (word (80 + 4 * (643 + k)))
  let w1 : BitVec 32:=s.getWord32 (word (80 + 4 * (644 + k)))
  let s1:=(s.setReg .x5 (w0.signExtend 64)).setPC 0x3548#64
  have st1 : Steps verifyImage s 1 1 s1:=by
    refine step_decode (off:=0) (m := .load .w .x5 .x12 (-4#64)) (c:=1) (by decide) hpc0 rfl rfl ?_
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hw0_eq,hsig0,↓reduceIte,hpc0]
    rfl
  let s2:=(s1.setReg .x6 (w1.signExtend 64)).setPC 0x354c#64
  have st2 : Steps verifyImage s1 1 1 s2:=by
    refine step_decode (off:=1) (m := .load .w .x6 .x12 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s1.getReg .x12=s.getReg .x12:=by
      simp only [s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hmem1 : s1.getWord32 (word (80 + 4 * (644 + k)))=w1:=rfl
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hr12,hw1_eq,hsig1,↓reduceIte,hmem1]
    rfl
  let v5 : Word:=(wordResult .srl (BitVec.truncate 32 (w0.signExtend 64)) (BitVec.truncate 32 27#64)).signExtend 64
  let s3:=(s2.setReg .x5 v5).setPC 0x3550#64
  have st3 : Steps verifyImage s2 1 1 s3:=by
    refine step_decode (off:=2) (m := .alu .x5 (.w .srl) (.reg .x5) (.imm 27#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr5 : s2.getReg .x5=w0.signExtend 64:=by
      simp only [s2,s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr5]
    rfl
  let v6 : Word:=(w1.signExtend 64) <<< 5
  let s4:=(s3.setReg .x6 v6).setPC 0x3554#64
  have st4 : Steps verifyImage s3 1 1 s4:=by
    refine step_decode (off:=3) (m := .alu .x6 .sll (.reg .x6) (.imm 5#64)) (c:=1) (by decide) rfl rfl rfl ?_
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
  let s6:=(s5.setWord32 (word (0xfbc15c + 4 * k)) (v5'.truncate 32)).setPC 0x355c#64
  have st6 : Steps verifyImage s5 1 1 s6:=by
    refine step_decode (off:=5) (m := .store .w .x17 .x5 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : s5.getReg .x17=s.getReg .x17:=by
      simp only [s5,s4,s3,s2,s1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr5 : s5.getReg .x5 = v5' := by
      simp only [s5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr17,hdst_eq,hvd,↓reduceIte,hr5]
    rfl
  let s7:=(s6.setReg .x12 (word (2656 + 4 * (k + 1)))).setPC 0x3560#64
  have st7 : Steps verifyImage s6 1 1 s7:=by
    refine step_decode (off:=6) (m := .alu .x12 .add (.reg .x12) (.imm 4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s6.getReg .x12=word (2656 + 4 * k):=by
      simp only [s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a2]
    have hadd : word (2656 + 4 * k) + 4#64=word (2656 + 4 * (k + 1)):=by
      change word (2656 + 4 * k) + word 4=word (2656 + 4 * (k + 1))
      rw [word_add_eq (by omega) (by omega) (by omega)]
      exact congrArg word (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hadd]
    rfl
  let s8:=(s7.setReg .x17 (word (0xfbc15c + 4 * (k + 1)))).setPC 0x3564#64
  have st8 : Steps verifyImage s7 1 1 s8:=by
    refine step_decode (off:=7) (m := .alu .x17 .add (.reg .x17) (.imm 4#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : s7.getReg .x17=word (0xfbc15c + 4 * k):=by
      simp only [s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a7]
    have hadd : word (0xfbc15c + 4 * k) + 4#64=word (0xfbc15c + 4 * (k + 1)):=by
      change word (0xfbc15c + 4 * k) + word 4=word (0xfbc15c + 4 * (k + 1))
      rw [word_add_eq (by omega) (by omega) (by omega)]
      exact congrArg word (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr17,hadd]
    rfl
  let nextPc : Word:=if k + 1 < 41 then 0x3544#64 else 0x3568#64
  let s9:=s8.setPC nextPc
  have st9 : Steps verifyImage s8 1 1 s9:=by
    refine step_decode (off:=8) (m := .branch .ne .x12 .x16 (-32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : s8.getReg .x12=word (2656 + 4 * (k + 1)):=by
      simp only [s8,s7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr16 : s8.getReg .x16=word 2820:=by
      simp only [s8,s7,s6,s5,s4,s3,s2,s1,getReg_setPC,getReg_setWord32,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a6]
    have hcmp : (word (2656 + 4 * (k + 1)) != word 2820)=decide (k + 1 < 41):=by
      by_cases hlt : k + 1 < 41
      · have hne := word_ne_of_ne (by omega) (by omega) (show 2656 + 4 * (k + 1) ≠ 2820 by omega)
        simp [hlt,hne]
      · have heq : 2656 + 4 * (k + 1) = 2820 := by omega
        rw [heq]; simp [hlt]
    have hpc8 : s8.pc=0x3564#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr12,hr16,hcmp,hpc8]
    by_cases hlt : k + 1 < 41
    · simp only [hlt,decide_true,↓reduceIte,nextPc,s9]; rfl
    · simp only [hlt,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,s9]; rfl
  have hsteps : Steps verifyImage s 9 9 s9 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans
      (st6.trans (st7.trans (st8.trans st9)))))))) rfl rfl
  have hout_step : Outside 0xfbc158 0xfbc200 s s9:=by
    have ha_lo : 0xfbc158 ≤ (word (0xfbc15c + 4 * k)).toNat:=by rw [word_toNat (by omega)]; omega
    have ha_hi : (word (0xfbc15c + 4 * k)).toNat < 0xfbc200:=by rw [word_toNat (by omega)]; omega
    have h56 : Outside 0xfbc158 0xfbc200 s5 (s5.setWord32 (word (0xfbc15c + 4 * k)) (v5'.truncate 32)) :=
      Outside.setWord32_self (by decide) (by decide) s5 ha_lo ha_hi _
    intro a ha
    simp only [s9,s8,s7,s6,memPC,memReg]
    exact (h56 a ha).trans (by simp only [s5,s4,s3,s2,s1,memPC,memReg])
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
  simp only [s9,s8,s7,s6,readPC,readReg]
  have prior : ∀ i < k,(s5.getWord32 (word (0xfbc15c + 4*i))).toNat = (initLimbs src).getD i 0:=by
    simp only [s5,s4,s3,s2,s1,readPC,readReg]
    exact inv.vals
  exact write_limb (s5:=s5) (src:=src) hk prior (v5'.truncate 32) (by
    have ha : w0.toNat=src (643 + k):=hsrc (643 + k) (by omega)
    have hb : w1.toNat=src (644 + k):=hsrc (644 + k) (by omega)
    exact (combine_limb_toNat w0 w1).trans ((congrArg₂ (fun x y : Nat => x / 2^27 + 32 * (y % 2^27)) ha hb).trans
      (initLimbs_getD_lt41 src hk).symm))
include slice in
private theorem loop_run {s0 : MachineState} {sig : Bytes 2736}
    (hsig : Stored s0 80 sig) (hpad : s0.getMem (word 2816) = 0#64)
    (inv0 : LoopInv s0 (srcWord (A156.Codec.emit sig)) 0 s0) :
    ∀ k ≤ 41,∃ t,Steps verifyImage s0 (9 * k) (9 * k) t∧LoopInv s0 (srcWord (A156.Codec.emit sig)) k t:=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨s0,Steps.refl s0,inv0⟩
  | succ k ih =>
    intro hk
    obtain ⟨t1,h1,inv1⟩:=ih (by omega)
    obtain ⟨t2,h2,inv2⟩:=loop_step (verifyImage:=verifyImage)
      (fun i hi => stored_sig_word_pad _ sig
        (hsig.keep (fun j hj=>inv1.out _ (Or.inl (by rw [word_toNat (by omega)]; omega))))
        ((inv1.out _ (Or.inl (by decide))).trans hpad) i hi) (by omega) inv1
    exact ⟨t2,Steps.of_eq (h1.trans h2) (by omega) (by omega),inv2⟩
include slice in
theorem stage1_run {s0 : MachineState} {sig : Bytes 2736}
    (hload : Loaded s0) (hsig : Stored s0 80 sig) (hpad : s0.getMem (word 2816) = 0#64) :
    ∃ s1,Steps verifyImage s0 371 371 s1∧Post1 s0 sig s1:=by
  have inv0 : LoopInv s0 (srcWord (A156.Codec.emit sig)) 0 s0:={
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
  obtain ⟨t,ht,inv40⟩:=loop_run (verifyImage:=verifyImage) hsig hpad inv0 41 le_rfl
  have hpc_t : t.pc=word (0x3544 + 4 * 9):=by rw [inv40.pc]; rfl

  let t1 := (t.setReg .x12 0#64).setPC 0x356c#64
  have init : Steps verifyImage t 1 1 t1 := by
    refine step_decode (off:=9) (m:=.alu .x12 .add (.reg .x0) (.imm 0#64)) (c:=1) (by decide) hpc_t rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,show t.getReg .x0=0#64 from rfl,hpc_t]
    rfl
  let t2 := t1.setPC 0x3578#64
  have skip : Steps verifyImage t1 1 1 t2 := by
    refine step_decode (off:=10) (m:=.branch .eq .x12 .x0 12#64) (c:=1) (by decide) rfl rfl rfl ?_
    rfl
  refine ⟨t2,Steps.of_eq (ht.trans (init.trans skip)) rfl rfl, {
    pc:=rfl
    sp:=inv40.sp
    ra:=inv40.ra
    t2:=inv40.t2
    s0r:=inv40.s0r
    a0:=inv40.a0
    a1:=inv40.a1
    a2:=rfl
    a3:=inv40.a3
    a4:=inv40.a4
    a5:=inv40.a5
    out:=inv40.out
    vals:=inv40.vals }⟩
end A156.LinkedDecode.Stage1
end Alternative2739
