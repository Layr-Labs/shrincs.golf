-- SPDX-License-Identifier: Apache-2.0
-- Derived from Stage2Branch. Proves the entire 42-pass routine.
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvFrame
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch
open A156.LinkedDecode.Stage1
namespace A156.LinkedDecode.Stage2
variable {verifyImage : Image} [slice : HasDecode verifyImage]
theorem rv64_mulhu_toNat (a b : Word) :
   (rv64_mulhu a b).toNat=(a.toNat * b.toNat) / 2 ^ 64:=by
 unfold rv64_mulhu
 have ha:=a.isLt
 have hb:=b.isLt
 have hprod : a.toNat * b.toNat < 2 ^ 128:=by
   have : (2 ^ 64 : Nat) * 2 ^ 64=2 ^ 128:=by decide
   calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
     _=2 ^ 128:=this
 have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64:=by
   rw [Nat.div_lt_iff_lt_mul (by decide)]
   exact hprod
 simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth,
   BitVec.toNat_ushiftRight,BitVec.toNat_mul,Nat.shiftRight_eq_div_pow]
 rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
     Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
     Nat.mod_eq_of_lt hprod,Nat.mod_eq_of_lt hdiv]
theorem barrett_div {x d m s : Nat} (hd : 0 < d)
    (hlo : 2 ^ s ≤ d * m) (hhi : x * (d * m - 2 ^ s) < 2 ^ s) :
    (x * m) / 2 ^ s=x / d:=by
  let q:=x / d
  have hqd : q * d ≤ x:=Nat.div_mul_le_self x d
  have hq1 : x + 1 ≤ (q + 1) * d:=by
    have hlt : x < (q + 1) * d:=by
      rw [Nat.add_mul,Nat.one_mul]
      have hdm:=Nat.div_add_mod x d
      have hml:=Nat.mod_lt x hd
      have hcomm : q * d=d * (x / d):=Nat.mul_comm _ _
      omega
    omega
  have hlow : q * 2 ^ s ≤ x * m:=by
    calc q * 2 ^ s ≤ q * (d * m) := Nat.mul_le_mul_left q hlo
      _=(q * d) * m:=(Nat.mul_assoc q d m).symm
      _ ≤ x * m:=Nat.mul_le_mul_right m hqd
  have hhigh_mul : (x * m) * d < ((q + 1) * 2 ^ s) * d:=by
    have hdm : x * (d * m)=x * 2 ^ s + x * (d * m - 2 ^ s):=by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hlo]
    calc (x * m) * d = x * (d * m) := by rw [Nat.mul_assoc, Nat.mul_comm m d]
      _=x * 2 ^ s + x * (d * m - 2 ^ s):=hdm
      _ < x * 2 ^ s + 2 ^ s:=Nat.add_lt_add_left hhi _
      _=(x + 1) * 2 ^ s:=by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ ((q + 1) * d) * 2 ^ s:=Nat.mul_le_mul_right _ hq1
      _=((q + 1) * 2 ^ s) * d:=by rw [Nat.mul_assoc,Nat.mul_comm d (2 ^ s),← Nat.mul_assoc]
  have hhigh : x * m < (q + 1) * 2 ^ s:=Nat.lt_of_mul_lt_mul_right hhigh_mul
  exact Nat.div_eq_of_lt_le hlow hhigh
theorem subw_mod_eq {x d : Nat} (_hd : 0 < d) (hx : x < 2 ^ 31) :
    (wordResult .sub (BitVec.truncate 32 (word x))
      (BitVec.truncate 32 (word ((x / d) * d)))).signExtend 64=word (x % d):=by
  have hdm:=Nat.div_add_mod x d
  have hmul_le : (x / d) * d ≤ x:=Nat.div_mul_le_self x d
  have hmod_lt : x % d < 2 ^ 31:=lt_of_le_of_lt (Nat.mod_le x d) hx
  have hsub32 : BitVec.truncate 32 (word x) - BitVec.truncate 32 (word ((x / d) * d)) =
      BitVec.ofNat 32 (x % d):=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate,BitVec.toNat_sub,BitVec.toNat_setWidth,
      word_toNat (by omega : x < 2 ^ 64),word_toNat (by omega : (x / d) * d < 2 ^ 64),
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (x / d) * d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : x < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : x % d < 2 ^ 32)]
    have heq : x=(x / d) * d + x % d:=by rw [Nat.mul_comm]; exact hdm.symm
    omega
  apply BitVec.eq_of_toNat_eq
  rw [wordResult,hsub32,BitVec.toNat_signExtend,word_toNat (by omega)]
  have hmsb : (BitVec.ofNat 32 (x % d)).msb=false:=by
    rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  simp only [hmsb,Bool.false_eq_true,↓reduceIte,Nat.add_zero,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x % d < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x % d < 2 ^ 64)]
private theorem barrett_groupRadix {cur : Nat} (hcur : cur < R1R2.Wire.groupRadix * 2 ^ 32) :
    (rv64_mulhu (word cur) 0x5efeed6d099fa700#64 >>> 28).toNat=cur / R1R2.Wire.groupRadix:=by
  have hcur64 : cur < 2 ^ 64:=by unfold R1R2.Wire.groupRadix at hcur; omega
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,rv64_mulhu_toNat,word_toNat hcur64,
      Nat.div_div_eq_div_mul,show (2 ^ 64 : Nat) * 2 ^ 28=2 ^ 92 by decide]
  apply barrett_div (d:=R1R2.Wire.groupRadix) (m:=(0x5efeed6d099fa700#64 : Word).toNat) (s:=92)
  · decide
  · decide
  · have hsub : R1R2.Wire.groupRadix * (0x5efeed6d099fa700#64 : Word).toNat - 2 ^ 92 = 646381568 := by decide
    rw [hsub]; unfold R1R2.Wire.groupRadix at hcur; omega
private theorem barrett_23104 {rem : Nat} (hrem : rem < R1R2.Wire.groupRadix) :
    let s4:=word rem <<< 32
    let s5:=rv64_mulhu s4 0x9bf1fd4300000000#64
    (s5 >>> 46).toNat=rem / 26896∧s5.toNat < 2 ^ 62:=by
  have hrem' : rem < 723394816 := hrem
  have hs4 : (word rem <<< 32).toNat=rem * 2 ^ 32:=by
    rw [BitVec.toNat_shiftLeft,word_toNat (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have hs5 : (rv64_mulhu (word rem <<< 32) 0x9bf1fd4300000000#64).toNat=rem * 0x9bf1fd43:=by
    rw [rv64_mulhu_toNat,hs4]
    have hm : (0x9bf1fd4300000000#64 : Word).toNat=0x9bf1fd43 * 2 ^ 32:=by decide
    rw [hm, show rem * 2 ^ 32 * (0x9bf1fd43 * 2 ^ 32) = (rem * 0x9bf1fd43) * 2 ^ 64 by ring,
        Nat.mul_div_cancel _ (by decide)]
  constructor
  · rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hs5]
    apply barrett_div (d:=26896) (m:=0x9bf1fd43) (s:=46) (by decide) (by decide)
    have hsub : 26896 * 0x9bf1fd43 - 2 ^ 46=20272:=by decide
    rw [hsub]; omega
  · rw [hs5]; omega
private theorem barrett_152 {x : Nat} (hx : x < 26896) :
    ((x / 4) * 51151) / 2 ^ 21=x / 164:=by
  have h1 : x / 164=(x / 4) / 41:=by rw [Nat.div_div_eq_div_mul]
  rw [h1]
  apply barrett_div (d:=41) (m:=51151) (s:=21) (by decide) (by decide)
  have hsub : 41 * 51151 - 2 ^ 21=39:=by decide
  rw [hsub]; omega
private theorem barrett_152_cubed {rem : Nat} (hrem : rem < R1R2.Wire.groupRadix) :
    (rv64_mulhu (word rem <<< 32) 0x3cdb501a00000000#64 >>> 52).toNat=rem / 26896 / 164:=by
  have hrem' : rem < 723394816 := hrem
  have hs4 : (word rem <<< 32).toNat=rem * 2 ^ 32:=by
    rw [BitVec.toNat_shiftLeft,word_toNat (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have hs3 : (rv64_mulhu (word rem <<< 32) 0x3cdb501a00000000#64).toNat=rem * 0x3cdb501a:=by
    rw [rv64_mulhu_toNat,hs4]
    have hm : (0x3cdb501a00000000#64 : Word).toNat=0x3cdb501a * 2 ^ 32:=by decide
    rw [hm, show rem * 2 ^ 32 * (0x3cdb501a * 2 ^ 32) = (rem * 0x3cdb501a) * 2 ^ 64 by ring,
        Nat.mul_div_cancel _ (by decide)]
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,hs3,Nat.div_div_eq_div_mul]
  apply barrett_div (d:=26896 * 164) (m:=0x3cdb501a) (s:=52) (by decide) (by decide)
  have hsub : 26896 * 164 * 0x3cdb501a - 2 ^ 52=651904:=by decide
  rw [hsub]; omega
private theorem a7_to_limbs (j : Nat) (hj : j < 42) :
  ((word (10546 - 235 * j) >>> 6) &&& (-4#64)).toNat=4 * R1R2.Wire.limbs j ∧
  0 < R1R2.Wire.limbs j∧R1R2.Wire.limbs j ≤ 41:=by
 have hfin : ∀ i : Fin 42,
   ((word (10546 - 235 * i.val) >>> 6) &&& (-4#64)).toNat=4 * R1R2.Wire.limbs i.val ∧
   0 < R1R2.Wire.limbs i.val∧R1R2.Wire.limbs i.val ≤ 41:=by decide +kernel
 exact hfin ⟨j,hj⟩
private theorem limbs_list_len (v : List Nat) : (divLimbsDesc v).2.length=v.length:=by
 induction v with
 | nil=>rfl
 | cons d ds ih=>simp [divLimbsDesc,ih]
private theorem divLimbsDesc_rem_lt (v : List Nat) : (divLimbsDesc v).1 < R1R2.Wire.groupRadix:=by
 cases v with
 | nil=>unfold divLimbsDesc R1R2.Wire.groupRadix; decide
 | cons d ds=>simp only [divLimbsDesc]; exact Nat.mod_lt _ (by decide)
private theorem runPassesAux_len (v0 : List Nat) (hv : v0.length=41) :
   ∀ j,(runPassesAux v0 [] j).1.length=41∧(runPassesAux v0 [] j).2.length=4 * j:=by
 intro j
 induction j with
 | zero=>simp [runPassesAux,hv]
 | succ j ih =>
   simp only [runPassesAux]
   have htake : ((runPassesAux v0 [] j).1.take (R1R2.Wire.limbs j)).length =
       min (R1R2.Wire.limbs j) 41:=by rw [List.length_take,ih.1]
   have hdrop : ((runPassesAux v0 [] j).1.drop (R1R2.Wire.limbs j)).length =
       41 - R1R2.Wire.limbs j:=by rw [List.length_drop,ih.1]
   constructor
   · rw [List.length_append,limbs_list_len,htake,hdrop]; omega
   · rw [List.length_append,ih.2]; unfold unpackFour; simp; omega
private theorem drop_take_cons {xs : List Nat} {wid idx : Nat}
    (hidx : idx < wid) (hwid : wid ≤ xs.length) :
    (xs.take wid).drop idx=xs.getD idx 0 :: (xs.take wid).drop (idx + 1):=by
  have hlt : idx < (xs.take wid).length:=by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlt,List.getElem_take]
  congr 1
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
structure LoopConsts (s : MachineState) : Prop where
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t0 : s.getReg .x5=0x5efeed6d099fa700#64
 t1 : s.getReg .x6=word 723394816
 t2 : s.getReg .x7=word 0xfbcc4f
 s0r : s.getReg .x8=word 0xfbc0b4
 s1r : s.getReg .x9=0x3cdb501a00000000#64
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word 0xfbc158
 s2r : s.getReg .x18=word 42
 t3 : s.getReg .x28=0x9bf1fd4300000000#64
 t4 : s.getReg .x29=word 26896
 t5 : s.getReg .x30=word 51151
 t6 : s.getReg .x31=word 164
structure InnerInv (sStart : MachineState) (vPrev : List Nat) (wid : Nat)
   (j t : Nat) (s : MachineState) : Prop where
 pc : s.pc=if t < wid then 0x35d8#64 else 0x3600#64
 c : LoopConsts s
 a2 : s.getReg .x12=word j
 a7 : s.getReg .x17=word (10546 - 235 * j)
 s3r : s.getReg .x19=word (divLimbsDesc ((vPrev.take wid).drop (wid - t))).1
 s4r : s.getReg .x20=word (0xfbc158 + 4 * (wid - t))
 out : Outside 0xfbc158 0xfbc200 sStart s
 lo : ∀ i < wid - t,(s.getWord32 (word (0xfbc15c + 4 * i))).toNat=vPrev.getD i 0
 hi : ∀ i,wid - t ≤ i→ i < wid→
          (s.getWord32 (word (0xfbc15c + 4 * i))).toNat =
            (divLimbsDesc ((vPrev.take wid).drop (wid - t))).2.getD (i - (wid - t)) 0
 top : ∀ i,wid ≤ i→ i < 41→
          (s.getWord32 (word (0xfbc15c + 4 * i))).toNat=vPrev.getD i 0
include slice in
private theorem inner_step {sStart s : MachineState} {vPrev : List Nat} {wid j t : Nat}
    (hvlen : vPrev.length=41) (hwid_le : wid ≤ 41) (ht : t < wid)
    (inv : InnerInv sStart vPrev wid j t s) :
    ∃ s', Steps verifyImage s 10 16 s' ∧ InnerInv sStart vPrev wid j (t + 1) s' := by
  let idx:=wid - (t + 1)
  have hwt : wid - t=idx + 1:=by omega
  have hpc0 : s.pc=word (0x3544 + 4 * 37):=by rw [inv.pc,if_pos ht]; rfl
  have hs4_eq : s.getReg .x20 + 0#64=word (0xfbc15c + 4 * idx):=by
    rw [inv.s4r,BitVec.add_zero]; exact congrArg word (by omega)
  have hvalid : accessValid (word (0xfbc15c + 4 * idx)) 4=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let dW : BitVec 32:=s.getWord32 (word (0xfbc15c + 4 * idx))
  have hdW_nat : dW.toNat=vPrev.getD idx 0:=inv.lo idx (by omega)
  let remHigh:=(divLimbsDesc ((vPrev.take wid).drop (idx + 1))).1
  have hrem_lt : remHigh < 723394816:=divLimbsDesc_rem_lt _
  have hs3_eq : s.getReg .x19=word remHigh:=by rw [inv.s3r,hwt]
  let curNat:=remHigh * 2 ^ 32 + dW.toNat
  have hcur_lt : curNat < R1R2.Wire.groupRadix * 2 ^ 32:=by
    have hd_lt:=dW.isLt
    change remHigh * 2 ^ 32 + dW.toNat < 723394816 * 2 ^ 32
    omega
  have hcur_64 : curNat < 2 ^ 64:=by
    have hbd : R1R2.Wire.groupRadix * 2 ^ 32 < 2 ^ 64:=by decide +kernel
    exact Nat.lt_trans hcur_lt hbd
  have hcomb : (word remHigh <<< 32) ||| dW.zeroExtend 64=word curNat:=by
    apply BitVec.eq_of_toNat_eq
    have hrem64 : remHigh < 2 ^ 64:=Nat.lt_trans hrem_lt (by decide)
    have hrem32_lt : remHigh * 2 ^ 32 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ dW.toNat) hcur_64
    have hsh : (word remHigh <<< 32).toNat=remHigh * 2 ^ 32:=by
      rw [BitVec.toNat_shiftLeft,word_toNat hrem64,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hrem32_lt]
    have hdw : (dW.zeroExtend 64).toNat=dW.toNat:=by
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have:=dW.isLt; omega)
    rw [BitVec.toNat_or,hsh,hdw,word_toNat hcur_64,Nat.or_comm,
        nat_or_mul_two_pow dW.isLt,Nat.add_comm]
  let qNat:=curNat / R1R2.Wire.groupRadix
  let rNat:=curNat % R1R2.Wire.groupRadix
  have hq_lt32 : qNat < 2 ^ 32:=by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hcur_lt
  have hbar:=barrett_groupRadix hcur_lt
  have hq_word : rv64_mulhu (word curNat) 0x5efeed6d099fa700#64 >>> 28=word qNat:=by
    apply BitVec.eq_of_toNat_eq
    rw [hbar,word_toNat (by omega)]
  have hmul_word : word qNat * word 723394816=word (qNat * R1R2.Wire.groupRadix):=by
    apply BitVec.eq_of_toNat_eq
    have hlt : qNat * R1R2.Wire.groupRadix < 2 ^ 64:=by
      have hle : qNat * R1R2.Wire.groupRadix ≤ curNat:=Nat.div_mul_le_self curNat R1R2.Wire.groupRadix
      omega
    have h592 : (word 723394816).toNat=R1R2.Wire.groupRadix:=rfl
    rw [BitVec.toNat_mul,word_toNat (by omega),h592,word_toNat hlt,Nat.mod_eq_of_lt hlt]
  have hsub_word : word curNat - word (qNat * R1R2.Wire.groupRadix)=word rNat:=by
    apply BitVec.eq_of_toNat_eq
    have hle : qNat * R1R2.Wire.groupRadix ≤ curNat:=Nat.div_mul_le_self curNat R1R2.Wire.groupRadix
    have hdm:=Nat.div_add_mod curNat R1R2.Wire.groupRadix
    have hlt1 : qNat * R1R2.Wire.groupRadix < 2 ^ 64:=by omega
    have hlt2 : rNat < 2 ^ 64:=by
      have:=Nat.mod_lt curNat (by decide : 0 < R1R2.Wire.groupRadix)
      unfold R1R2.Wire.groupRadix at this; omega
    rw [BitVec.toNat_sub,word_toNat hcur_64,word_toNat hlt1,word_toNat hlt2]
    have heq : curNat=qNat * R1R2.Wire.groupRadix + rNat:=by
      dsimp only [qNat,rNat]; rw [Nat.mul_comm]; exact hdm.symm
    omega
  let u1:=(s.setReg .x21 (dW.zeroExtend 64)).setPC 0x35dc#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_decode (off:=37) (m := .load .wu .x21 .x20 0#64) (c:=1) (by decide) hpc0 rfl rfl ?_
    simp only [Micro.exec,LoadKind.width,LoadKind.read,hs4_eq,hvalid,↓reduceIte,hpc0]; rfl
  let u2:=(u1.setReg .x19 (word remHigh <<< 32)).setPC 0x35e0#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_decode (off:=38) (m := .alu .x19 .sll (.reg .x19) (.imm 32#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u1.getReg .x19=word remHigh:=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hs3_eq]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19]; rfl
  let u3:=(u2.setReg .x19 (word curNat)).setPC 0x35e4#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_decode (off:=39) (m := .alu .x19 .or (.reg .x19) (.reg .x21)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u2.getReg .x19=word remHigh <<< 32:=by
      simp only [u2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr21 : u2.getReg .x21=dW.zeroExtend 64:=by
      simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr21,hcomb]; rfl
  let u4:=(u3.setReg .x21 (rv64_mulhu (word curNat) 0x5efeed6d099fa700#64)).setPC 0x35e8#64
  have st4 : Steps verifyImage u3 1 4 u4:=by
    refine step_decode (off:=40) (m := .alu .x21 .mulhu (.reg .x19) (.reg .x5)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr19 : u3.getReg .x19=word curNat:=by
      simp only [u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr5 : u3.getReg .x5=0x5efeed6d099fa700#64:=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.c.t0]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr5]; rfl
  let u5:=(u4.setReg .x21 (word qNat)).setPC 0x35ec#64
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_decode (off:=41) (m := .alu .x21 .srl (.reg .x21) (.imm 28#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr21 : u4.getReg .x21=rv64_mulhu (word curNat) 0x5efeed6d099fa700#64:=by
      simp only [u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr21,show (28#64 : Word).toNat % 64=28 from rfl,hq_word]; rfl
  let u6:=(u5.setReg .x22 (word (qNat * R1R2.Wire.groupRadix))).setPC 0x35f0#64
  have st6 : Steps verifyImage u5 1 4 u6:=by
    refine step_decode (off:=42) (m := .alu .x22 .mul (.reg .x21) (.reg .x6)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr21 : u5.getReg .x21=word qNat:=by
      simp only [u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr6 : u5.getReg .x6=word 723394816:=by
      simp only [u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.c.t1]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr21,hr6,hmul_word]; rfl
  let u7:=(u6.setWord32 (word (0xfbc15c + 4 * idx)) ((word qNat).truncate 32)).setPC 0x35f4#64
  have st7 : Steps verifyImage u6 1 1 u7:=by
    refine step_decode (off:=43) (m := .store .w .x20 .x21 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr20 : u6.getReg .x20=s.getReg .x20:=by
      simp only [u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr21 : u6.getReg .x21=word qNat:=by
      simp only [u6,u5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr20,hs4_eq,hvalid,↓reduceIte,hr21]; rfl
  let u8:=(u7.setReg .x20 (word (0xfbc158 + 4 * idx))).setPC 0x35f8#64
  have st8 : Steps verifyImage u7 1 1 u8:=by
    refine step_decode (off:=44) (m := .alu .x20 .add (.reg .x20) (.imm (-4#64))) (c:=1) (by decide) rfl rfl rfl ?_
    have hr20 : u7.getReg .x20=word (0xfbc158 + 4 * (idx + 1)):=by
      simp only [u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setWord32,
        getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.s4r,hwt]
    have hneg4 : (-4#64 : Word).toNat=2 ^ 64 - 4:=rfl
    have hdec : word (0xfbc158 + 4 * (idx + 1)) + (-4#64)=word (0xfbc158 + 4 * idx):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,word_toNat (by omega),hneg4,word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr20,hdec]; rfl
  let u9:=(u8.setReg .x19 (word rNat)).setPC 0x35fc#64
  have st9 : Steps verifyImage u8 1 1 u9:=by
    refine step_decode (off:=45) (m := .alu .x19 .sub (.reg .x19) (.reg .x22)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : u8.getReg .x19=word curNat:=by
      simp only [u8,u7,u6,u5,u4,u3,getReg_setPC,getReg_setWord32,
        getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr22 : u8.getReg .x22=word (qNat * R1R2.Wire.groupRadix):=by
      simp only [u8,u7,u6,getReg_setPC,getReg_setWord32,
        getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr22,hsub_word]; rfl
  let nextPc : Word:=if t + 1 < wid then 0x35d8#64 else 0x3600#64
  let u10:=u9.setPC nextPc
  have st10 : Steps verifyImage u9 1 1 u10:=by
    refine step_decode (off:=46) (m := .branch .ne .x20 .x16 (-36#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr20 : u9.getReg .x20=word (0xfbc158 + 4 * idx):=by
      simp only [u9,u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr16 : u9.getReg .x16=word 0xfbc158:=by
      simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setWord32,
        getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.c.a6]
    have hcmp : (word (0xfbc158 + 4 * idx) != word 0xfbc158)=decide (t + 1 < wid):=by
      by_cases hlt : t + 1 < wid
      · have hne := word_ne_of_ne (by omega) (by decide) (show 0xfbc158 + 4 * idx ≠ 0xfbc158 by omega)
        simp [hlt,hne]
      · have heq : 0xfbc158 + 4 * idx = 0xfbc158 := by omega
        rw [heq]; simp [hlt]
    have hpc9 : u9.pc=0x35fc#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr20,hr16,hcmp,hpc9]
    by_cases hlt : t + 1 < wid
    · simp only [hlt,decide_true,↓reduceIte,nextPc,u10]; rfl
    · simp only [hlt,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,u10]; rfl
  have hsteps : Steps verifyImage s 10 16 u10 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans
      (st6.trans (st7.trans (st8.trans (st9.trans st10))))))))) rfl rfl
  have hout_step : Outside 0xfbc158 0xfbc200 s u10:=by
    have hlo : 0xfbc158 ≤ (word (0xfbc15c + 4 * idx)).toNat:=by rw [word_toNat (by omega)]; omega
    have hhi : (word (0xfbc15c + 4 * idx)).toNat < 0xfbc200:=by rw [word_toNat (by omega)]; omega
    have h67:=Outside.setWord32_self (by decide) (by decide) u6 hlo hhi ((word qNat).truncate 32)
    intro a ha; exact h67 a ha
  have hcons:=drop_take_cons (xs:=vPrev) (wid:=wid) (idx:=idx) (by omega) (by omega)
  have hdesc_eq : divLimbsDesc ((vPrev.take wid).drop idx) =
      (rNat,qNat :: (divLimbsDesc ((vPrev.take wid).drop (idx + 1))).2):=by
    rw [hcons]; simp only [divLimbsDesc]
    have hstep_eq : R1R2.Wire.step remHigh (vPrev.getD idx 0)=curNat:=by
      unfold R1R2.Wire.step R1R2.Wire.base; rw [← hdW_nat]
    rw [hstep_eq]
  have hmem10 : ∀ a,u10.getWord32 a =
      (u6.setWord32 (word (0xfbc15c + 4 * idx)) ((word qNat).truncate 32)).getWord32 a:=fun _=>rfl
  have hu6_w : ∀ a,u6.getWord32 a=s.getWord32 a:=fun _=>rfl
  have hu10_pres : ∀ r : Reg,r ∉ ([.x19,.x20,.x21,.x22] : List Reg)→
      u10.getReg r=s.getReg r:=by
    intro r hr
    have h19 : r ≠ .x19:=fun h=>hr (by simp [h])
    have h20 : r ≠ .x20:=fun h=>hr (by simp [h])
    have h21 : r ≠ .x21:=fun h=>hr (by simp [h])
    have h22 : r ≠ .x22:=fun h=>hr (by simp [h])
    simp only [u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,getReg_setPC,getReg_setWord32,
      getReg_setReg_ne _ (Ne.symm h19),getReg_setReg_ne _ (Ne.symm h20),
      getReg_setReg_ne _ (Ne.symm h21),getReg_setReg_ne _ (Ne.symm h22)]
  refine ⟨u10,hsteps,{
    pc:=rfl
    c:={
      sp:=(hu10_pres .x2 (by decide)).trans inv.c.sp
      ra:=(hu10_pres .x1 (by decide)).trans inv.c.ra
      t0:=(hu10_pres .x5 (by decide)).trans inv.c.t0
      t1:=(hu10_pres .x6 (by decide)).trans inv.c.t1
      t2:=(hu10_pres .x7 (by decide)).trans inv.c.t2
      s0r:=(hu10_pres .x8 (by decide)).trans inv.c.s0r
      s1r:=(hu10_pres .x9 (by decide)).trans inv.c.s1r
      a0:=(hu10_pres .x10 (by decide)).trans inv.c.a0
      a1:=(hu10_pres .x11 (by decide)).trans inv.c.a1
      a3:=(hu10_pres .x13 (by decide)).trans inv.c.a3
      a4:=(hu10_pres .x14 (by decide)).trans inv.c.a4
      a5:=(hu10_pres .x15 (by decide)).trans inv.c.a5
      a6:=(hu10_pres .x16 (by decide)).trans inv.c.a6
      s2r:=(hu10_pres .x18 (by decide)).trans inv.c.s2r
      t3:=(hu10_pres .x28 (by decide)).trans inv.c.t3
      t4:=(hu10_pres .x29 (by decide)).trans inv.c.t4
      t5:=(hu10_pres .x30 (by decide)).trans inv.c.t5
      t6:=(hu10_pres .x31 (by decide)).trans inv.c.t6
    }
    a2:=(hu10_pres .x12 (by decide)).trans inv.a2
    a7:=(hu10_pres .x17 (by decide)).trans inv.a7
    s3r:=by
      simp only [u10,u9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      rw [show wid - (t + 1)=idx from rfl,hdesc_eq]
    s4r:=by
      simp only [u10,u9,u8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      rfl
    out:=Outside.trans inv.out hout_step
    lo:=fun i hi=>by
      rw [hmem10,getWord32_setWord32_ne u6
        (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega)
        (word_ne_of_ne (by omega) (by omega) (by omega)),hu6_w]
      exact inv.lo i (by omega)
    hi:=fun i hi1 hi2=>by
      rw [hmem10,show wid - (t + 1)=idx from rfl,hdesc_eq]
      by_cases hieq : i=idx
      · subst hieq
        rw [getWord32_setWord32_eq]
        simp only [BitVec.truncate, BitVec.toNat_setWidth, word_toNat (by omega : qNat < 2 ^ 64),
          Nat.mod_eq_of_lt hq_lt32,Nat.sub_self,List.getD_cons_zero]
      · rw [getWord32_setWord32_ne u6
          (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega)
          (word_ne_of_ne (by omega) (by omega) (by omega)),hu6_w]
        have hsub : i - idx=(i - (idx + 1)) + 1:=by omega
        rw [hsub,List.getD_cons_succ]
        have:=inv.hi i (by omega) hi2
        rw [hwt] at this
        exact this
    top:=fun i hi1 hi2=>by
      rw [hmem10,getWord32_setWord32_ne u6
        (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega)
        (word_ne_of_ne (by omega) (by omega) (by omega)),hu6_w]
      exact inv.top i hi1 hi2
  }⟩
include slice in
private theorem inner_run {sStart : MachineState} {vPrev : List Nat} {wid j : Nat}
    (hvlen : vPrev.length=41) (hwid_le : wid ≤ 41)
    (inv0 : InnerInv sStart vPrev wid j 0 sStart) :
    ∀ t ≤ wid, ∃ s', Steps verifyImage sStart (10 * t) (16 * t) s' ∧ InnerInv sStart vPrev wid j t s' := by
  intro t
  induction t with
  | zero=>intro _; exact ⟨sStart,Steps.refl sStart,inv0⟩
  | succ t ih =>
    intro ht
    obtain ⟨s1,h1,inv1⟩:=ih (by omega)
    obtain ⟨s2,h2,inv2⟩:=inner_step (verifyImage:=verifyImage) hvlen hwid_le (by omega) inv1
    exact ⟨s2,Steps.of_eq (h1.trans h2) (by omega) (by omega),inv2⟩
include slice in
private theorem unpack_tail_step {m : MachineState} {rem j : Nat}
    (hrem : rem < R1R2.Wire.groupRadix) (hj : j < 42)
    (hpc : m.pc=0x3600#64) (hc : LoopConsts m)
    (ha2 : m.getReg .x12=word j) (ha7 : m.getReg .x17=word (10546 - 235 * j))
    (hs3 : m.getReg .x19=word rem) :
    ∃ p : MachineState,Steps verifyImage m 28 49 p ∧
      p.pc=(if j + 1 < 42 then 0x35c8#64 else 0x3670#64) ∧
      LoopConsts p∧p.getReg .x12=word (j + 1) ∧
      p.getReg .x17=word (10546 - 235 * (j + 1)) ∧
      Outside 0xfbc0b0 0xfbc200 m p ∧
      (∀ i < 41,p.getWord32 (word (0xfbc15c + 4 * i))=m.getWord32 (word (0xfbc15c + 4 * i))) ∧
      (∀ k < 4 * j,p.getByte (word (0xfbc0b4 + k))=m.getByte (word (0xfbc0b4 + k))) ∧
      (∀ o < 4,(p.getByte (word (0xfbc0b4 + 4 * j + o))).toNat=(unpackFour rem).getD o 0):=by
  have hrem' : rem < 723394816 := hrem
  let aDig:=rem / 26896
  let loRem:=rem % 26896
  have haDig_lt : aDig < 26896:=by omega
  have hloRem_lt : loRem < 26896:=Nat.mod_lt rem (by decide)
  obtain ⟨hbar_a,hs5_lt⟩:=barrett_23104 hrem
  let s4w : Word:=word rem <<< 32
  let s5w : Word:=rv64_mulhu s4w 0x9bf1fd4300000000#64
  have hs6w : s5w >>> 46=word aDig:=by
    apply BitVec.eq_of_toNat_eq; rw [hbar_a,word_toNat (by omega)]
  have hmul_a : word aDig * word 26896=word (aDig * 26896):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word_toNat (by omega), word_toNat (by decide),
        word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hsub_lo : (wordResult .sub (BitVec.truncate 32 (word rem))
      (BitVec.truncate 32 (word (aDig * 26896)))).signExtend 64=word loRem :=
    subw_mod_eq (x:=rem) (d:=26896) (by decide) (by omega)
  have hsh_j : word j <<< 2=word (4 * j):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]; omega
  have hsh_48 : word loRem <<< 48=word (loRem * 2 ^ 48):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have hsh_51 : word (loRem * 2 ^ 48) >>> 50=word (loRem / 4):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftRight_eq_div_pow,show (2 : Nat) ^ 50=4 * 2 ^ 48 by decide,
        Nat.mul_div_mul_right _ _ (by decide)]
  have hmul_lo : word (loRem / 4) * word 51151=word ((loRem / 4) * 51151):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word_toNat (by omega), word_toNat (by decide),
        word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hsh_17 : word ((loRem / 4) * 51151) >>> 21=word (loRem / 164):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftRight_eq_div_pow,barrett_152 hloRem_lt]
  have hmul_d1 : word (loRem / 164) * word 164=word ((loRem / 164) * 164):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word_toNat (by omega), word_toNat (by decide),
        word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hsub_d0 : (wordResult .sub (BitVec.truncate 32 (word loRem))
      (BitVec.truncate 32 (word ((loRem / 164) * 164)))).signExtend 64=word (loRem % 164) :=
    subw_mod_eq (x:=loRem) (d:=164) (by decide) (by omega)
  have hadd_s7 : word 0xfbc0b4 + word (4 * j)=word (0xfbc0b4 + 4 * j) :=
    word_add_eq (by decide) (by omega) (by omega)
  let a1:=(m.setReg .x20 s4w).setPC 0x3604#64
  have st1 : Steps verifyImage m 1 1 a1:=by
    refine step_decode (off:=47) (m := .alu .x20 .sll (.reg .x19) (.imm 32#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hs3,hpc]; rfl
  let a2:=(a1.setReg .x21 s5w).setPC 0x3608#64
  have st2 : Steps verifyImage a1 1 4 a2:=by
    refine step_decode (off:=48) (m := .alu .x21 .mulhu (.reg .x20) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr20 : a1.getReg .x20=s4w:=by simp only [a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr28 : a1.getReg .x28=0x9bf1fd4300000000#64:=by simp only [a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t3]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr20,hr28]; rfl
  let a3:=(a2.setReg .x22 (word aDig)).setPC 0x360c#64
  have st3 : Steps verifyImage a2 1 1 a3:=by
    refine step_decode (off:=49) (m := .alu .x22 .srl (.reg .x21) (.imm 46#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr21 : a2.getReg .x21=s5w:=by simp only [a2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr21,show (46#64 : Word).toNat % 64=46 from rfl,hs6w]; rfl
  let a4:=(a3.setReg .x23 (word (aDig * 26896))).setPC 0x3610#64
  have st4 : Steps verifyImage a3 1 4 a4:=by
    refine step_decode (off:=50) (m := .alu .x23 .mul (.reg .x22) (.reg .x29)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr22 : a3.getReg .x22=word aDig:=by simp only [a3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr29 : a3.getReg .x29=word 26896:=by simp only [a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t4]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr22,hr29,hmul_a]; rfl
  let a5:=(a4.setReg .x19 (word loRem)).setPC 0x3614#64
  have st5 : Steps verifyImage a4 1 1 a5:=by
    refine step_decode (off:=51) (m := .alu .x19 (.w .sub) (.reg .x19) (.reg .x23)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a4.getReg .x19=word rem:=by simp only [a4,a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hs3]
    have hr23 : a4.getReg .x23=word (aDig * 26896):=by simp only [a4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr23,hsub_lo]; rfl
  let a6:=(a5.setReg .x23 (word (4 * j))).setPC 0x3618#64
  have st6 : Steps verifyImage a5 1 1 a6:=by
    refine step_decode (off:=52) (m := .alu .x23 .sll (.reg .x12) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : a5.getReg .x12=word j:=by simp only [a5,a4,a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha2]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,show (2#64 : Word).toNat % 64=2 from rfl,hsh_j]; rfl
  let a7:=(a6.setReg .x24 (word (loRem * 2 ^ 48))).setPC 0x361c#64
  have st7 : Steps verifyImage a6 1 1 a7:=by
    refine step_decode (off:=53) (m := .alu .x24 .sll (.reg .x19) (.imm 48#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a6.getReg .x19=word loRem:=by simp only [a6,a5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,show (48#64 : Word).toNat % 64=48 from rfl,hsh_48]; rfl
  let a8:=(a7.setReg .x24 (word (loRem / 4))).setPC 0x3620#64
  have st8 : Steps verifyImage a7 1 1 a8:=by
    refine step_decode (off:=54) (m := .alu .x24 .srl (.reg .x24) (.imm 50#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr24 : a7.getReg .x24=word (loRem * 2 ^ 48):=by simp only [a7,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr24,show (50#64 : Word).toNat % 64=50 from rfl,hsh_51]; rfl
  let a9:=(a8.setReg .x24 (word ((loRem / 4) * 51151))).setPC 0x3624#64
  have st9 : Steps verifyImage a8 1 4 a9:=by
    refine step_decode (off:=55) (m := .alu .x24 .mul (.reg .x24) (.reg .x30)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr24 : a8.getReg .x24=word (loRem / 4):=by simp only [a8,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr30 : a8.getReg .x30=word 51151:=by simp only [a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t5]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr24,hr30,hmul_lo]; rfl
  let a10:=(a9.setReg .x24 (word (loRem / 164))).setPC 0x3628#64
  have st10 : Steps verifyImage a9 1 1 a10:=by
    refine step_decode (off:=56) (m := .alu .x24 .srl (.reg .x24) (.imm 21#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr24 : a9.getReg .x24=word ((loRem / 4) * 51151):=by simp only [a9,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr24,show (21#64 : Word).toNat % 64=21 from rfl,hsh_17]; rfl
  let a11:=(a10.setReg .x25 (word ((loRem / 164) * 164))).setPC 0x362c#64
  have st11 : Steps verifyImage a10 1 4 a11:=by
    refine step_decode (off:=57) (m := .alu .x25 .mul (.reg .x24) (.reg .x31)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr24 : a10.getReg .x24=word (loRem / 164):=by simp only [a10,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr31 : a10.getReg .x31=word 164:=by simp only [a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t6]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr24,hr31,hmul_d1]; rfl
  let a12:=(a11.setReg .x19 (word (loRem % 164))).setPC 0x3630#64
  have st12 : Steps verifyImage a11 1 1 a12:=by
    refine step_decode (off:=58) (m := .alu .x19 (.w .sub) (.reg .x19) (.reg .x25)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a11.getReg .x19=word loRem:=by simp only [a11,a10,a9,a8,a7,a6,a5,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr25 : a11.getReg .x25=word ((loRem / 164) * 164):=by simp only [a11,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr25,hsub_d0]; rfl
  let a13:=(a12.setReg .x23 (word (0xfbc0b4 + 4 * j))).setPC 0x3634#64
  have st13 : Steps verifyImage a12 1 1 a13:=by
    refine step_decode (off:=59) (m := .alu .x23 .add (.reg .x8) (.reg .x23)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr8 : a12.getReg .x8=word 0xfbc0b4:=by simp only [a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.s0r]
    have hr23 : a12.getReg .x23=word (4 * j):=by simp only [a12,a11,a10,a9,a8,a7,a6,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr8,hr23,hadd_s7]; rfl
  have hsb0_addr : a13.getReg .x23 + 0#64=word (0xfbc0b4 + 4 * j + 0):=by
    simp only [a13,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,BitVec.add_zero,Nat.add_zero]
  have hsb0_v : accessValid (word (0xfbc0b4 + 4 * j + 0)) 1=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let a14:=(a13.setByte (word (0xfbc0b4 + 4 * j + 0)) ((word (loRem % 164)).truncate 8)).setPC 0x3638#64
  have st14 : Steps verifyImage a13 1 1 a14:=by
    refine step_decode (off:=60) (m := .store .b .x23 .x19 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a13.getReg .x19=word (loRem % 164):=by simp only [a13,a12,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hsb0_addr,hsb0_v,↓reduceIte,hr19]; rfl
  have hsb1_addr : a14.getReg .x23 + 1#64=word (0xfbc0b4 + 4 * j + 1):=by
    have hr23 : a14.getReg .x23=word (0xfbc0b4 + 4 * j):=by simp only [a14,a13,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    rw [hr23]; exact word_add_eq (by omega) (by decide) (by omega)
  have hsb1_v : accessValid (word (0xfbc0b4 + 4 * j + 1)) 1=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let a15:=(a14.setByte (word (0xfbc0b4 + 4 * j + 1)) ((word (loRem / 164)).truncate 8)).setPC 0x363c#64
  have st15 : Steps verifyImage a14 1 1 a15:=by
    refine step_decode (off:=61) (m := .store .b .x23 .x24 1#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr24 : a14.getReg .x24=word (loRem / 164):=by simp only [a14,a13,a12,a11,a10,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hsb1_addr,hsb1_v,↓reduceIte,hr24]; rfl
  have hs5_lt' : s5w.toNat < 2 ^ 62 := hs5_lt
  have hs5_sh2 : s5w <<< 2=word (s5w.toNat * 4):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,word_toNat (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have hs5_sh51 : word (s5w.toNat * 4) >>> 50=word (aDig / 4):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftRight_eq_div_pow,show (2 : Nat) ^ 50=2 ^ 48 * 4 by decide,
        Nat.mul_div_mul_right _ _ (by decide)]
    have h46 : s5w.toNat / 2 ^ 46=aDig:=by
      simpa [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] using hbar_a
    rw [show (2 : Nat) ^ 48=2 ^ 46 * 4 by decide,← Nat.div_div_eq_div_mul,h46]
  have hmul_a2 : word (aDig / 4) * word 51151=word ((aDig / 4) * 51151):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word_toNat (by omega), word_toNat (by decide),
        word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hsh_a17 : word ((aDig / 4) * 51151) >>> 21=word (aDig / 164):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word_toNat (by omega), word_toNat (by omega),
        Nat.shiftRight_eq_div_pow,barrett_152 haDig_lt]
  have hmul_a156 : word (aDig / 164) * word 164=word ((aDig / 164) * 164):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, word_toNat (by omega), word_toNat (by decide),
        word_toNat (by omega),Nat.mod_eq_of_lt (by omega)]
  have hsub_d2 : (wordResult .sub (BitVec.truncate 32 (word aDig))
      (BitVec.truncate 32 (word ((aDig / 164) * 164)))).signExtend 64=word (aDig % 164) :=
    subw_mod_eq (x:=aDig) (d:=164) (by decide) (by omega)
  let a16:=(a15.setReg .x21 (word (s5w.toNat * 4))).setPC 0x3640#64
  have st16 : Steps verifyImage a15 1 1 a16:=by
    refine step_decode (off:=62) (m := .alu .x21 .sll (.reg .x21) (.imm 2#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr21 : a15.getReg .x21=s5w:=by simp only [a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr21,show (2#64 : Word).toNat % 64=2 from rfl,hs5_sh2]; rfl
  let a17:=(a16.setReg .x19 (word (aDig / 4))).setPC 0x3644#64
  have st17 : Steps verifyImage a16 1 1 a17:=by
    refine step_decode (off:=63) (m := .alu .x19 .srl (.reg .x21) (.imm 50#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr21 : a16.getReg .x21=word (s5w.toNat * 4):=by simp only [a16,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr21,show (50#64 : Word).toNat % 64=50 from rfl,hs5_sh51]; rfl
  let a18:=(a17.setReg .x19 (word ((aDig / 4) * 51151))).setPC 0x3648#64
  have st18 : Steps verifyImage a17 1 4 a18:=by
    refine step_decode (off:=64) (m := .alu .x19 .mul (.reg .x19) (.reg .x30)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr19 : a17.getReg .x19=word (aDig / 4):=by simp only [a17,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr30 : a17.getReg .x30=word 51151:=by simp only [a17,a16,a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t5]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr30,hmul_a2]; rfl
  let a19:=(a18.setReg .x19 (word (aDig / 164))).setPC 0x364c#64
  have st19 : Steps verifyImage a18 1 1 a19:=by
    refine step_decode (off:=65) (m := .alu .x19 .srl (.reg .x19) (.imm 21#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a18.getReg .x19=word ((aDig / 4) * 51151):=by simp only [a18,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,show (21#64 : Word).toNat % 64=21 from rfl,hsh_a17]; rfl
  let a20:=(a19.setReg .x19 (word ((aDig / 164) * 164))).setPC 0x3650#64
  have st20 : Steps verifyImage a19 1 4 a20:=by
    refine step_decode (off:=66) (m := .alu .x19 .mul (.reg .x19) (.reg .x31)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr19 : a19.getReg .x19=word (aDig / 164):=by simp only [a19,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr31 : a19.getReg .x31=word 164:=by simp only [a19,a18,a17,a16,a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.t6]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,hr31,hmul_a156]; rfl
  let a21:=(a20.setReg .x19 (word (aDig % 164))).setPC 0x3654#64
  have st21 : Steps verifyImage a20 1 1 a21:=by
    refine step_decode (off:=67) (m := .alu .x19 (.w .sub) (.reg .x22) (.reg .x19)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr22 : a20.getReg .x22=word aDig:=by simp only [a20,a19,a18,a17,a16,a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr19 : a20.getReg .x19=word ((aDig / 164) * 164):=by simp only [a20,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr22,hr19,hsub_d2]; rfl
  have ha21_s7 : a21.getReg .x23=word (0xfbc0b4 + 4 * j):=by
    simp only [a21,a20,a19,a18,a17,a16,a15,a14,a13,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
  have hsb2_addr : a21.getReg .x23 + 2#64=word (0xfbc0b4 + 4 * j + 2):=by
    rw [ha21_s7]; exact word_add_eq (by omega) (by decide) (by omega)
  have hsb2_v : accessValid (word (0xfbc0b4 + 4 * j + 2)) 1=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let a22:=(a21.setByte (word (0xfbc0b4 + 4 * j + 2)) ((word (aDig % 164)).truncate 8)).setPC 0x3658#64
  have st22 : Steps verifyImage a21 1 1 a22:=by
    refine step_decode (off:=68) (m := .store .b .x23 .x19 2#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a21.getReg .x19=word (aDig % 164):=by simp only [a21,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hsb2_addr,hsb2_v,↓reduceIte,hr19]; rfl
  let d3m : Word:=rv64_mulhu s4w 0x3cdb501a00000000#64
  let a23:=(a22.setReg .x19 d3m).setPC 0x365c#64
  have st23 : Steps verifyImage a22 1 4 a23:=by
    refine step_decode (off:=69) (m := .alu .x19 .mulhu (.reg .x20) (.reg .x9)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr20 : a22.getReg .x20=s4w:=by simp only [a22,a21,a20,a19,a18,a17,a16,a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr9 : a22.getReg .x9=0x3cdb501a00000000#64:=by simp only [a22,a21,a20,a19,a18,a17,a16,a15,a14,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hc.s1r]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr20,hr9]; rfl
  let a24:=(a23.setReg .x19 (word (aDig / 164))).setPC 0x3660#64
  have st24 : Steps verifyImage a23 1 1 a24:=by
    refine step_decode (off:=70) (m := .alu .x19 .srl (.reg .x19) (.imm 52#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a23.getReg .x19=d3m:=by simp only [a23,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hsh : d3m >>> 52=word (aDig / 164):=by
      apply BitVec.eq_of_toNat_eq; rw [barrett_152_cubed hrem,word_toNat (by omega)]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr19,show (52#64 : Word).toNat % 64=52 from rfl,hsh]; rfl
  have hsb3_addr : a24.getReg .x23 + 3#64=word (0xfbc0b4 + 4 * j + 3):=by
    have hr23 : a24.getReg .x23=word (0xfbc0b4 + 4 * j):=by
      simp only [a24,a23,a22,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha21_s7]
    rw [hr23]; exact word_add_eq (by omega) (by decide) (by omega)
  have hsb3_v : accessValid (word (0xfbc0b4 + 4 * j + 3)) 1=true :=
    accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
  let a25:=(a24.setByte (word (0xfbc0b4 + 4 * j + 3)) ((word (aDig / 164)).truncate 8)).setPC 0x3664#64
  have st25 : Steps verifyImage a24 1 1 a25:=by
    refine step_decode (off:=71) (m := .store .b .x23 .x19 3#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr19 : a24.getReg .x19=word (aDig / 164):=by simp only [a24,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hsb3_addr,hsb3_v,↓reduceIte,hr19]; rfl
  have ha25_pres : ∀ r : Reg,r ∉ ([.x19,.x20,.x21,.x22,.x23,.x24,.x25] : List Reg)→
      a25.getReg r=m.getReg r:=by
    intro r hr
    have h19 : r ≠ .x19:=fun h=>hr (by simp [h])
    have h20 : r ≠ .x20:=fun h=>hr (by simp [h])
    have h21 : r ≠ .x21:=fun h=>hr (by simp [h])
    have h22 : r ≠ .x22:=fun h=>hr (by simp [h])
    have h23 : r ≠ .x23:=fun h=>hr (by simp [h])
    have h24 : r ≠ .x24:=fun h=>hr (by simp [h])
    have h25 : r ≠ .x25:=fun h=>hr (by simp [h])
    simp only [a25,a24,a23,a22,a21,a20,a19,a18,a17,a16,a15,a14,a13,a12,a11,a10,
      a9,a8,a7,a6,a5,a4,a3,a2,a1,getReg_setPC,getReg_setByte,
      getReg_setReg_ne _ (Ne.symm h19),getReg_setReg_ne _ (Ne.symm h20),
      getReg_setReg_ne _ (Ne.symm h21),getReg_setReg_ne _ (Ne.symm h22),
      getReg_setReg_ne _ (Ne.symm h23),getReg_setReg_ne _ (Ne.symm h24),
      getReg_setReg_ne _ (Ne.symm h25)]
  let a26:=(a25.setReg .x12 (word (j + 1))).setPC 0x3668#64
  have st26 : Steps verifyImage a25 1 1 a26:=by
    refine step_decode (off:=72) (m := .alu .x12 .add (.reg .x12) (.imm 1#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : a25.getReg .x12=word j:=(ha25_pres .x12 (by decide)).trans ha2
    have hadd : word j + 1#64=word (j + 1):=word_add_eq (by omega) (by decide) (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr12,hadd]; rfl
  let a27:=(a26.setReg .x17 (word (10546 - 235 * (j + 1)))).setPC 0x366c#64
  have st27 : Steps verifyImage a26 1 1 a27:=by
    refine step_decode (off:=73) (m := .alu .x17 .add (.reg .x17) (.imm (-235#64))) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : a26.getReg .x17=word (10546 - 235 * j):=by
      simp only [a26,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      exact (ha25_pres .x17 (by decide)).trans ha7
    have hneg : (-235#64 : Word).toNat=2 ^ 64 - 235:=rfl
    have hadd : word (10546 - 235 * j) + (-235#64)=word (10546 - 235 * (j + 1)):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,word_toNat (by omega),hneg,word_toNat (by omega)]; omega
    simp only [Micro.exec,BinOp.eval,Src.eval,hr17,hadd]; rfl
  let nextPc : Word:=if j + 1 < 42 then 0x35c8#64 else 0x3670#64
  let a28:=a27.setPC nextPc
  have st28 : Steps verifyImage a27 1 1 a28:=by
    refine step_decode (off:=74) (m := .branch .ne .x12 .x18 (-164#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr12 : a27.getReg .x12=word (j + 1):=by
      simp only [a27,a26,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr18 : a27.getReg .x18=word 42:=by
      simp only [a27,a26,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      exact (ha25_pres .x18 (by decide)).trans hc.s2r
    have hcmp : (word (j + 1) != word 42)=decide (j + 1 < 42):=by
      by_cases hlt : j + 1 < 42
      · have hne := word_ne_of_ne (by omega) (by decide) (show j + 1 ≠ 42 by omega)
        simp [hlt,hne]
      · have heq : j + 1 = 42 := by omega
        rw [heq]; simp
    have hpc27 : a27.pc=0x366c#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr12,hr18,hcmp,hpc27]
    by_cases hlt : j + 1 < 42
    · simp only [hlt,decide_true,↓reduceIte,nextPc,a28]; rfl
    · simp only [hlt,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,a28]; rfl
  have hsteps : Steps verifyImage m 28 49 a28 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans (st7.trans
      (st8.trans (st9.trans (st10.trans (st11.trans (st12.trans (st13.trans (st14.trans
        (st15.trans (st16.trans (st17.trans (st18.trans (st19.trans (st20.trans (st21.trans
          (st22.trans (st23.trans (st24.trans (st25.trans (st26.trans (st27.trans st28)))))))))))))))))))))))))))
      rfl rfl
  have ha28_pres : ∀ r : Reg,r ∉ ([.x12,.x17,.x19,.x20,.x21,.x22,.x23,.x24,.x25] : List Reg)→
      a28.getReg r=m.getReg r:=by
    intro r hr
    have h12 : r ≠ .x12:=fun h=>hr (by simp [h])
    have h17 : r ≠ .x17:=fun h=>hr (by simp [h])
    have hr' : r ∉ ([.x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg) := fun h => hr (by simp at h ⊢; tauto)
    have e1 : a28.getReg r=a25.getReg r:=by
      simp only [a28,a27,a26,getReg_setPC,getReg_setReg_ne _ (Ne.symm h17),getReg_setReg_ne _ (Ne.symm h12)]
    exact e1.trans (ha25_pres r hr')
  have hout_b0 : Outside 0xfbc0b0 0xfbc200 a13 a14 :=
    Outside.setByte_self (by decide) (by decide) a13 (by rw [word_toNat (by omega)]; omega)
      (by rw [word_toNat (by omega)]; omega) _
  have hout_b1 : Outside 0xfbc0b0 0xfbc200 a14 a15 :=
    Outside.setByte_self (by decide) (by decide) a14 (by rw [word_toNat (by omega)]; omega)
      (by rw [word_toNat (by omega)]; omega) _
  have hout_b2 : Outside 0xfbc0b0 0xfbc200 a21 a22 :=
    Outside.setByte_self (by decide) (by decide) a21 (by rw [word_toNat (by omega)]; omega)
      (by rw [word_toNat (by omega)]; omega) _
  have hout_b3 : Outside 0xfbc0b0 0xfbc200 a24 a25 :=
    Outside.setByte_self (by decide) (by decide) a24 (by rw [word_toNat (by omega)]; omega)
      (by rw [word_toNat (by omega)]; omega) _
  have hout_all : Outside 0xfbc0b0 0xfbc200 m a28 :=
    Outside.trans hout_b0 (Outside.trans hout_b1 (Outside.trans hout_b2 hout_b3))
  refine ⟨a28,hsteps,rfl,{
      sp:=(ha28_pres .x2 (by decide)).trans hc.sp
      ra:=(ha28_pres .x1 (by decide)).trans hc.ra
      t0:=(ha28_pres .x5 (by decide)).trans hc.t0
      t1:=(ha28_pres .x6 (by decide)).trans hc.t1
      t2:=(ha28_pres .x7 (by decide)).trans hc.t2
      s0r:=(ha28_pres .x8 (by decide)).trans hc.s0r
      s1r:=(ha28_pres .x9 (by decide)).trans hc.s1r
      a0:=(ha28_pres .x10 (by decide)).trans hc.a0
      a1:=(ha28_pres .x11 (by decide)).trans hc.a1
      a3:=(ha28_pres .x13 (by decide)).trans hc.a3
      a4:=(ha28_pres .x14 (by decide)).trans hc.a4
      a5:=(ha28_pres .x15 (by decide)).trans hc.a5
      a6:=(ha28_pres .x16 (by decide)).trans hc.a6
      s2r:=(ha28_pres .x18 (by decide)).trans hc.s2r
      t3:=(ha28_pres .x28 (by decide)).trans hc.t3
      t4:=(ha28_pres .x29 (by decide)).trans hc.t4
      t5:=(ha28_pres .x30 (by decide)).trans hc.t5
      t6:=(ha28_pres .x31 (by decide)).trans hc.t6
    },
    by simp only [a28,a27,a26,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [a28,a27,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    hout_all,?_,?_,?_⟩
  · intro i hi
    have ha4 : (word (0xfbc15c + 4 * i)).toNat % 4=0:=by rw [word_toNat (by omega)]; omega
    have hdisj (o : Nat) (ho : o < 4) :
        (word (0xfbc0b4 + 4 * j + o)).toNat < (word (0xfbc15c + 4 * i)).toNat ∨
        (word (0xfbc15c + 4 * i)).toNat + 4 ≤ (word (0xfbc0b4 + 4 * j + o)).toNat:=by
      left; rw [word_toNat (by omega),word_toNat (by omega)]; omega
    change a25.getWord32 _=m.getWord32 _
    have e3 : a25.getWord32 (word (0xfbc15c + 4 * i))=a22.getWord32 (word (0xfbc15c + 4 * i)) :=
      getWord32_setByte_disjoint a24 ha4 (hdisj 3 (by decide)) _
    have e2 : a22.getWord32 (word (0xfbc15c + 4 * i))=a15.getWord32 (word (0xfbc15c + 4 * i)) :=
      getWord32_setByte_disjoint a21 ha4 (hdisj 2 (by decide)) _
    have e1 : a15.getWord32 (word (0xfbc15c + 4 * i))=a14.getWord32 (word (0xfbc15c + 4 * i)) :=
      getWord32_setByte_disjoint a14 ha4 (hdisj 1 (by decide)) _
    have e0 : a14.getWord32 (word (0xfbc15c + 4 * i))=m.getWord32 (word (0xfbc15c + 4 * i)) :=
      getWord32_setByte_disjoint a13 ha4 (hdisj 0 (by decide)) _
    exact e3.trans (e2.trans (e1.trans e0))
  · intro k hk
    have hne (o : Nat) (ho : o < 4) : word (0xfbc0b4 + 4 * j + o) ≠ word (0xfbc0b4 + k) :=
      word_ne_of_ne (by omega) (by omega) (by omega)
    change a25.getByte _=m.getByte _
    have e3 : a25.getByte (word (0xfbc0b4 + k))=a22.getByte (word (0xfbc0b4 + k)):=getByte_setByte_ne a24 (hne 3 (by decide)) _
    have e2 : a22.getByte (word (0xfbc0b4 + k))=a15.getByte (word (0xfbc0b4 + k)):=getByte_setByte_ne a21 (hne 2 (by decide)) _
    have e1 : a15.getByte (word (0xfbc0b4 + k))=a14.getByte (word (0xfbc0b4 + k)):=getByte_setByte_ne a14 (hne 1 (by decide)) _
    have e0 : a14.getByte (word (0xfbc0b4 + k))=m.getByte (word (0xfbc0b4 + k)):=getByte_setByte_ne a13 (hne 0 (by decide)) _
    exact e3.trans (e2.trans (e1.trans e0))
  · intro o ho
    have hcases : o=0∨o=1∨o=2∨o=3:=by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have e3 : a25.getByte (word (0xfbc0b4 + 4 * j + 0)) = a22.getByte (word (0xfbc0b4 + 4 * j + 0)) := getByte_setByte_ne a24 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      have e2 : a22.getByte (word (0xfbc0b4 + 4 * j + 0))=a15.getByte (word (0xfbc0b4 + 4 * j + 0)):=getByte_setByte_ne a21 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      have e1 : a15.getByte (word (0xfbc0b4 + 4 * j + 0))=a14.getByte (word (0xfbc0b4 + 4 * j + 0)):=getByte_setByte_ne a14 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      change (a25.getByte _).toNat=_
      rw [e3,e2,e1]
      change ((a13.setByte (word (0xfbc0b4 + 4 * j + 0)) ((word (loRem % 164)).truncate 8)).getByte _).toNat=_
      rw [getByte_setByte_eq, BitVec.truncate, BitVec.toNat_setWidth, word_toNat (by omega),
          Nat.mod_eq_of_lt (by omega : loRem % 164 < 2 ^ 8)]
      simp [unpackFour,loRem]
    · have e3 : a25.getByte (word (0xfbc0b4 + 4 * j + 1)) = a22.getByte (word (0xfbc0b4 + 4 * j + 1)) := getByte_setByte_ne a24 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      have e2 : a22.getByte (word (0xfbc0b4 + 4 * j + 1))=a15.getByte (word (0xfbc0b4 + 4 * j + 1)):=getByte_setByte_ne a21 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      change (a25.getByte _).toNat=_
      rw [e3,e2]
      change ((a14.setByte (word (0xfbc0b4 + 4 * j + 1)) ((word (loRem / 164)).truncate 8)).getByte _).toNat=_
      rw [getByte_setByte_eq, BitVec.truncate, BitVec.toNat_setWidth, word_toNat (by omega),
          Nat.mod_eq_of_lt (by omega : loRem / 164 < 2 ^ 8)]
      simp [unpackFour,loRem]
    · have e3 : a25.getByte (word (0xfbc0b4 + 4 * j + 2)) = a22.getByte (word (0xfbc0b4 + 4 * j + 2)) := getByte_setByte_ne a24 (word_ne_of_ne (by omega) (by omega) (by omega)) _
      change (a25.getByte _).toNat=_
      rw [e3]
      change ((a21.setByte (word (0xfbc0b4 + 4 * j + 2)) ((word (aDig % 164)).truncate 8)).getByte _).toNat=_
      rw [getByte_setByte_eq, BitVec.truncate, BitVec.toNat_setWidth, word_toNat (by omega),
          Nat.mod_eq_of_lt (by omega : aDig % 164 < 2 ^ 8)]
      simp [unpackFour,aDig]
    · change ((a24.setByte (word (0xfbc0b4 + 4 * j + 3)) ((word (aDig / 164)).truncate 8)).getByte _).toNat=_
      rw [getByte_setByte_eq, BitVec.truncate, BitVec.toNat_setWidth, word_toNat (by omega),
          Nat.mod_eq_of_lt (by omega : aDig / 164 < 2 ^ 8)]
      simp [unpackFour,aDig]
def passSteps (j : Nat) : Nat:=((List.range j).map (fun i=>32 + 10 * R1R2.Wire.limbs i)).sum
def passCycles (j : Nat) : Nat:=((List.range j).map (fun i=>53 + 16 * R1R2.Wire.limbs i)).sum
private theorem passSteps_42 : passSteps 42=10544:=by decide +kernel
private theorem passCycles_42 : passCycles 42=16946:=by decide +kernel
private theorem passSteps_succ (j : Nat) :
  passSteps (j + 1)=passSteps j + (32 + 10 * R1R2.Wire.limbs j):=by
 simp [passSteps,List.range_succ,List.map_append,List.sum_append]
private theorem passCycles_succ (j : Nat) :
  passCycles (j + 1)=passCycles j + (53 + 16 * R1R2.Wire.limbs j):=by
 simp [passCycles,List.range_succ,List.map_append,List.sum_append]
structure OuterInv (sSetup : MachineState) (v0 : List Nat) (j : Nat) (s : MachineState) : Prop where
 pc : s.pc=if j < 42 then 0x35c8#64 else 0x3670#64
 c : LoopConsts s
 a2 : s.getReg .x12=word j
 a7 : s.getReg .x17=word (10546 - 235 * j)
 out : Outside 0xfbc0b0 0xfbc200 sSetup s
 limbs : ∀ i < 41,(s.getWord32 (word (0xfbc15c + 4 * i))).toNat =
      (runPassesAux v0 [] j).1.getD i 0
 digs : ∀ k < 4 * j,(s.getByte (word (0xfbc0b4 + k))).toNat =
      (runPassesAux v0 [] j).2.getD k 0
include slice in
private theorem outer_step {sSetup s : MachineState} {v0 : List Nat}
    (hv0_len : v0.length=41) {j : Nat} (hj : j < 42)
    (inv : OuterInv sSetup v0 j s) :
    ∃ s', Steps verifyImage s (32 + 10 * R1R2.Wire.limbs j) (53 + 16 * R1R2.Wire.limbs j) s' ∧
      OuterInv sSetup v0 (j + 1) s' := by
  have hpc0 : s.pc=word (0x3544 + 4 * 33):=by rw [inv.pc,if_pos hj]; rfl
  let wid:=R1R2.Wire.limbs j
  obtain ⟨ha7_wid,hwid_pos,hwid_le⟩:=a7_to_limbs j hj
  let vPrev:=(runPassesAux v0 [] j).1
  let dPrev:=(runPassesAux v0 [] j).2
  have hvPrev_len : vPrev.length=41:=(runPassesAux_len v0 hv0_len j).1
  have hdPrev_len : dPrev.length=4 * j:=(runPassesAux_len v0 hv0_len j).2
  let h1:=(s.setReg .x19 0#64).setPC 0x35cc#64
  have sh1 : Steps verifyImage s 1 1 h1:=by
    refine step_decode (off:=33) (m := .alu .x19 .add (.reg .x0) (.imm 0#64)) (c:=1) (by decide) hpc0 rfl rfl ?_
    have hx0 : s.getReg .x0=0#64:=rfl
    simp only [Micro.exec,BinOp.eval,Src.eval,hx0,hpc0]; rfl
  let h2:=(h1.setReg .x20 (word (10546 - 235 * j) >>> 6)).setPC 0x35d0#64
  have sh2 : Steps verifyImage h1 1 1 h2:=by
    refine step_decode (off:=34) (m := .alu .x20 .srl (.reg .x17) (.imm 6#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr17 : h1.getReg .x17=word (10546 - 235 * j):=by
      simp only [h1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.a7]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr17]; rfl
  let h3:=(h2.setReg .x20 (word (4 * wid))).setPC 0x35d4#64
  have sh3 : Steps verifyImage h2 1 1 h3:=by
    refine step_decode (off:=35) (m := .alu .x20 .and (.reg .x20) (.imm (-4#64))) (c:=1) (by decide) rfl rfl rfl ?_
    have hr20 : h2.getReg .x20=word (10546 - 235 * j) >>> 6:=by
      simp only [h2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hand : (word (10546 - 235 * j) >>> 6) &&& (-4#64)=word (4 * wid):=by
      apply BitVec.eq_of_toNat_eq; rw [ha7_wid,word_toNat (by omega)]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr20,hand]; rfl
  let h4:=(h3.setReg .x20 (word (0xfbc158 + 4 * wid))).setPC 0x35d8#64
  have sh4 : Steps verifyImage h3 1 1 h4:=by
    refine step_decode (off:=36) (m := .alu .x20 .add (.reg .x16) (.reg .x20)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr16 : h3.getReg .x16=word 0xfbc158:=by
      simp only [h3,h2,h1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,inv.c.a6]
    have hr20 : h3.getReg .x20=word (4 * wid):=by
      simp only [h3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hadd : word 0xfbc158 + word (4 * wid)=word (0xfbc158 + 4 * wid) :=
      word_add_eq (by decide) (by omega) (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr16,hr20,hadd]; rfl
  have st_hdr : Steps verifyImage s 4 4 h4 :=
    Steps.of_eq (sh1.trans (sh2.trans (sh3.trans sh4))) rfl rfl
  have hdrop_nil : (vPrev.take wid).drop (wid - 0)=[]:=by
    rw [Nat.sub_zero,List.drop_eq_nil_iff,List.length_take]; omega
  have hh4_pres : ∀ r : Reg,r ≠ .x19→ r ≠ .x20→ h4.getReg r=s.getReg r:=by
    intro r h19 h20
    simp only [h4,h3,h2,h1,getReg_setPC,getReg_setReg_ne _ (Ne.symm h19),getReg_setReg_ne _ (Ne.symm h20)]
  have inner0 : InnerInv h4 vPrev wid j 0 h4:={
    pc:=by rw [if_pos hwid_pos]; rfl
    c:={
      sp:=(hh4_pres .x2 (by decide) (by decide)).trans inv.c.sp
      ra:=(hh4_pres .x1 (by decide) (by decide)).trans inv.c.ra
      t0:=(hh4_pres .x5 (by decide) (by decide)).trans inv.c.t0
      t1:=(hh4_pres .x6 (by decide) (by decide)).trans inv.c.t1
      t2:=(hh4_pres .x7 (by decide) (by decide)).trans inv.c.t2
      s0r:=(hh4_pres .x8 (by decide) (by decide)).trans inv.c.s0r
      s1r:=(hh4_pres .x9 (by decide) (by decide)).trans inv.c.s1r
      a0:=(hh4_pres .x10 (by decide) (by decide)).trans inv.c.a0
      a1:=(hh4_pres .x11 (by decide) (by decide)).trans inv.c.a1
      a3:=(hh4_pres .x13 (by decide) (by decide)).trans inv.c.a3
      a4:=(hh4_pres .x14 (by decide) (by decide)).trans inv.c.a4
      a5:=(hh4_pres .x15 (by decide) (by decide)).trans inv.c.a5
      a6:=(hh4_pres .x16 (by decide) (by decide)).trans inv.c.a6
      s2r:=(hh4_pres .x18 (by decide) (by decide)).trans inv.c.s2r
      t3:=(hh4_pres .x28 (by decide) (by decide)).trans inv.c.t3
      t4:=(hh4_pres .x29 (by decide) (by decide)).trans inv.c.t4
      t5:=(hh4_pres .x30 (by decide) (by decide)).trans inv.c.t5
      t6:=(hh4_pres .x31 (by decide) (by decide)).trans inv.c.t6
    }
    a2:=(hh4_pres .x12 (by decide) (by decide)).trans inv.a2
    a7:=(hh4_pres .x17 (by decide) (by decide)).trans inv.a7
    s3r:=by rw [hdrop_nil]; simp only [divLimbsDesc,h4,h3,h2,h1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; rfl
    s4r:=by simp only [h4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,Nat.sub_zero]
    out:=Outside.refl _ _ h4
    lo:=fun i hi=>inv.limbs i (by omega)
    hi:=fun i hi1 hi2=>by omega
    top:=fun i hi1 hi2=>inv.limbs i hi2
  }
  obtain ⟨m,st_inner,invI⟩:=inner_run (verifyImage:=verifyImage) hvPrev_len hwid_le inner0 wid le_rfl
  let rem:=(divLimbsDesc (vPrev.take wid)).1
  have hrem_lt : rem < R1R2.Wire.groupRadix:=divLimbsDesc_rem_lt _
  have hm_pc : m.pc=0x3600#64:=by
    have h:=invI.pc
    dsimp only [wid] at h
    rw [if_neg (Nat.lt_irrefl _)] at h
    exact h
  have hm_s3 : m.getReg .x19=word rem:=by
    have h:=invI.s3r
    dsimp only [wid,rem] at h ⊢
    rw [Nat.sub_self,List.drop_zero] at h
    exact h
  obtain ⟨p,st_tail,hp_pc,hp_c,hp_a2,hp_a7,hp_out,hp_limbs,hp_old,hp_new⟩ :=
    unpack_tail_step (verifyImage:=verifyImage) hrem_lt hj hm_pc invI.c invI.a2 invI.a7 hm_s3
  have hsteps : Steps verifyImage s (32 + 10 * wid) (53 + 16 * wid) p :=
    Steps.of_eq (st_hdr.trans (st_inner.trans st_tail)) (by omega) (by omega)
  have hout_m : Outside 0xfbc0b0 0xfbc200 s m:=Outside.mono invI.out (by decide) (by decide)
  have hbyte_m : ∀ k < 4 * j,m.getByte (word (0xfbc0b4 + k))=s.getByte (word (0xfbc0b4 + k)):=by
    intro k hk
    have hlt_addr : (word (0xfbc0b4 + k)).toNat < 0xfbc158:=by rw [word_toNat (by omega)]; omega
    exact Outside.getByte (by decide) (by decide) invI.out (Or.inl hlt_addr)
  refine ⟨p,hsteps,{
    pc:=hp_pc
    c:=hp_c
    a2:=hp_a2
    a7:=hp_a7
    out:=Outside.trans inv.out (Outside.trans hout_m hp_out)
    limbs:=fun i hi=>by
      rw [hp_limbs i hi]
      simp only [runPassesAux]
      have hqlen : (divLimbsDesc ((runPassesAux v0 [] j).1.take (R1R2.Wire.limbs j))).2.length=R1R2.Wire.limbs j:=by
        have hwid_le' : R1R2.Wire.limbs j ≤ 41 := hwid_le
        rw [limbs_list_len,List.length_take,(runPassesAux_len v0 hv0_len j).1]; omega
      by_cases hiw : i < R1R2.Wire.limbs j
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        have h:=invI.hi i (by dsimp only [wid]; omega) hiw
        dsimp only [wid,vPrev] at h
        rw [Nat.sub_self,List.drop_zero,Nat.sub_zero] at h
        exact h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hqlen,
            List.getElem?_drop,show R1R2.Wire.limbs j + (i - R1R2.Wire.limbs j)=i by omega,← List.getD_eq_getElem?_getD]
        exact invI.top i (by omega) hi
    digs:=fun k hk=>by
      simp only [runPassesAux]
      have hdlen : (runPassesAux v0 [] j).2.length=4 * j:=(runPassesAux_len v0 hv0_len j).2
      by_cases hk_old : k < 4 * j
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        rw [hp_old k hk_old,hbyte_m k hk_old]
        exact inv.digs k hk_old
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hdlen,
            ← List.getD_eq_getElem?_getD]
        have hkeq : 0xfbc0b4 + k=0xfbc0b4 + 4 * j + (k - 4 * j):=by omega
        rw [hkeq]
        exact hp_new (k - 4 * j) (by omega)
  }⟩
include slice in
private theorem outer_run {sSetup : MachineState} {v0 : List Nat}
    (hv0_len : v0.length=41) (inv0 : OuterInv sSetup v0 0 sSetup) :
    ∀ j ≤ 42, ∃ s', Steps verifyImage sSetup (passSteps j) (passCycles j) s' ∧
      OuterInv sSetup v0 j s' := by
  intro j
  induction j with
  | zero=>intro _; exact ⟨sSetup,Steps.refl sSetup,inv0⟩
  | succ j ih =>
    intro hj
    obtain ⟨s1,h1,inv1⟩:=ih (by omega)
    obtain ⟨s2,h2,inv2⟩:=outer_step (verifyImage:=verifyImage) hv0_len (by omega) inv1
    exact ⟨s2,Steps.of_eq (h1.trans h2) (passSteps_succ j).symm (passCycles_succ j).symm,inv2⟩
structure Post2 (s1 : MachineState) (sig : Bytes 2736) (s : MachineState) : Prop where
 pc : s.pc=0x3670#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfbcc4f
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 radix : s.getReg .x31=word 164
 out : Outside 0xfbc0b0 0xfbc200 s1 s
 limbs : ∀ i < 41,(s.getWord32 (word (0xfbc15c + 4 * i))).toNat =
      (runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).1.getD i 0
 digs : ∀ k < 168,(s.getByte (word (0xfbc0b4 + k))).toNat =
      (runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k 0
include slice in
theorem stage2_run {s0 s1 : MachineState} {sig : Bytes 2736}
    (hp1 : Post1 s0 sig s1) (hconsts : DecodeConsts s1) :
    ∃ s2,Steps verifyImage s1 10564 16966 s2∧Post2 s1 sig s2:=by
  have hobl : blk_stage2_setup.res.obligs s1:=by
    simp only [Result.obligs,blk_stage2_setup.res,Oblig.all]
  have st_setup : Steps verifyImage s1 20 20 (blk_stage2_setup.res.toState s1) :=
    Steps.of_eq (symRun_sound blk_stage2_setup (codeAt_stage2_setup (verifyImage:=verifyImage)) s1 hp1.pc hobl) rfl rfl
  let sSetup:=blk_stage2_setup.res.toState s1
  have hmem_setup : ∀ a,sSetup.getMem a=s1.getMem a:=fun _=>rfl
  have hc21 : s1.getMem (word 0xfbd728)=0x5efeed6d099fa700#64 :=
    hconsts.1
  let v0:=initLimbs (srcWord (A156.Codec.emit sig))
  have hv0_len : v0.length=41:=by simp [v0,initLimbs]
  have inv0 : OuterInv sSetup v0 0 sSetup:={
    pc:=rfl
    c:={
      sp:=hp1.sp
      ra:=hp1.ra
      t0:=hc21
      t1:=rfl
      t2:=hp1.t2
      s0r:=plus hp1.sp 4#64
      s1r:=rfl
      a0:=hp1.a0
      a1:=hp1.a1
      a3:=hp1.a3
      a4:=hp1.a4
      a5:=hp1.a5
      a6:=plus hp1.sp 168#64
      s2r:=rfl
      t3:=rfl
      t4:=rfl
      t5:=rfl
      t6:=rfl
    }
    a2:=hp1.a2
    a7:=rfl
    out:=Outside.refl _ _ sSetup
    limbs:=fun i hi=>hp1.vals i hi
    digs:=fun k hk=>absurd hk (Nat.not_lt_zero k)
  }
  obtain ⟨s2,hs2,inv42⟩:=outer_run (verifyImage:=verifyImage) hv0_len inv0 42 le_rfl
  rw [passSteps_42,passCycles_42] at hs2
  refine ⟨s2,Steps.of_eq (st_setup.trans hs2) rfl rfl,{
    pc:=by simpa using inv42.pc
    sp:=inv42.c.sp
    ra:=inv42.c.ra
    t2:=inv42.c.t2
    a0:=inv42.c.a0
    a1:=inv42.c.a1
    a3:=inv42.c.a3
    a4:=inv42.c.a4
    a5:=inv42.c.a5
    radix:=inv42.c.t6
    out:=fun a ha=>(inv42.out a ha).trans (hmem_setup a)
    limbs:=inv42.limbs
    digs:=inv42.digs
  }⟩
end A156.LinkedDecode.Stage2
end Alternative2739
