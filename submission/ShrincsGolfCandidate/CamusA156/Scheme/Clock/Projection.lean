-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
set_option autoImplicit false
set_option maxHeartbeats 2000000
section
namespace A156.KG.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
theorem mulhu_toNat (a b : Word) :
  (rv64_mulhu a b).toNat=(a.toNat * b.toNat) / 2 ^ 64:=by
 unfold rv64_mulhu
 rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_mul,
  BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow]
 have ha128 : a.toNat < 2 ^ 128:=lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
 have hb128 : b.toNat < 2 ^ 128:=lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
 rw [Nat.mod_eq_of_lt ha128,Nat.mod_eq_of_lt hb128]
 have h1 : a.toNat * b.toNat < 2 ^ 128:=by
  have ha:=a.isLt; have hb:=b.isLt
  have h128 : (2 : Nat) ^ 128=2 ^ 64 * 2 ^ 64:=by rw [← pow_add]
  rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
 rw [Nat.mod_eq_of_lt h1]
 have h2 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_add])
 exact Nat.mod_eq_of_lt h2
theorem scaled_floor {N C S m d : Nat} (pm : 0 < m)
    (mag : m*C=S+d) (small : N*d < S) : N*C/S=N/m:=by
  have eq : m*(N*C)=N*S+N*d:=by
    rw [Nat.mul_left_comm,mag,Nat.mul_add]
  have first : (N*S + N*d)/S=N :=
    Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
      (by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left small _)
  rw [← Nat.mul_div_mul_left (N*C) S pm,eq,Nat.mul_comm m S,← Nat.div_div_eq_div_mul,first]
theorem reciprocal_of_lt (x : Word) {m C a b d : Nat} (pm : 0 < m) (pc : C < 2^64)
    (mag : m*C=2^(64+b)+d) (small : x.toNat/2^a*d < 2^(64+b)) :
    (rv64_mulhu (x >>> a) (BitVec.ofNat 64 C) >>> b).toNat=x.toNat / (2^a*m):=by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,BitVec.toNat_ushiftRight,
     Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pc,Nat.div_div_eq_div_mul,
     ← Nat.pow_add,← Nat.div_div_eq_div_mul x.toNat]
  exact scaled_floor pm mag small
theorem reciprocal (x : Word) {m C a b d : Nat} (pm : 0 < m) (pc : C < 2^64)
    (mag : m*C=2^(64+b)+d) (err : d ≤ 2^(a+b)) :
    (rv64_mulhu (x >>> a) (BitVec.ofNat 64 C) >>> b).toNat=x.toNat / (2^a*m):=by
  refine reciprocal_of_lt x pm pc mag ?_
  calc
    _ ≤ x.toNat / 2^a * 2^(a+b):=Nat.mul_le_mul_left _ err
    _=(x.toNat / 2^a * 2^a) * 2^b:=by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ x.toNat * 2^b:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ < 2^64 * 2^b:=Nat.mul_lt_mul_of_pos_right x.isLt (Nat.pow_pos (by decide))
    _=2^(64+b):=(Nat.pow_add ..).symm
def magic : Word:=0xc6980c6980c6980d
def q156 (x : Word):=rv64_mulhu (x >>> (0:Nat)) magic >>> (7:Nat)
def rem156 (x : Word):=x - q156 x * 165
theorem quotient (x : Word) : (q156 x).toNat=x.toNat / 165 :=
 reciprocal (m:=165) (C:=0xc6980c6980c6980d) (a:=0) (b:=7) (d:=97) x
  (by decide) (by decide) (by decide) (by decide)
theorem remainder (x : Word) : (rem156 x).toNat=x.toNat % 165:=by
 have hh:=x.isLt
 rw [rem156,BitVec.toNat_sub,BitVec.toNat_mul,quotient,show (165 : Word).toNat=165 by rfl]
 omega
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Flow A156.Sampling
def remWord (x : Word) :=
 (wordResult .sub (x.truncate 32) ((q156 x * 165).truncate 32)).signExtend 64
theorem sign_small (y : Word) (h : y.toNat < 165) :
  (y.setWidth 32).signExtend 64=y:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
   Nat.mod_eq_of_lt (by omega : y.toNat < 2^32)]
 rw [decide_eq_false (by omega : ¬ 2^(32-1) ≤ y.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 exact Nat.mod_eq_of_lt y.isLt
theorem sub_word (x y : Word) : wordResult .sub (x.truncate 32) (y.truncate 32) =
  (x-y).setWidth 32:=by
 change x.setWidth 32 - y.setWidth 32=_
 rw [BitVec.sub_eq_iff_eq_add,← BitVec.setWidth_add _ _ (by decide)]
 rw [BitVec.sub_add_cancel]
theorem rem_word (x : Word) : remWord x=rem156 x:=by
 rw [remWord,sub_word]
 exact sign_small (rem156 x) (by rw [remainder];exact Nat.mod_lt _ (by decide))
def hi121 (y z : Word) :=
 ((y <<< (7:Nat)) >>> (7:Nat)) ||| (rem156 z <<< (57:Nat))
def hi120 (y z : Word) :=
 ((y <<< (8:Nat)) >>> (8:Nat)) ||| (remWord z <<< (56:Nat))
theorem mid121 (y z : Word) : (hi121 y z).toNat =
  y.toNat%2^57 + z.toNat%165%2^7 * 2^57:=by
 have low : ((y <<< (7:Nat)) >>> (7:Nat)).toNat=y.toNat % 2^57:=by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega
 have high : (rem156 z <<< (57:Nat)).toNat=(z.toNat%165%2^7) <<< (57:Nat):=by
  rw [BitVec.toNat_shiftLeft,remainder,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega
 rw [hi121,BitVec.toNat_or,low,high,Nat.or_comm,
  ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0<2^57)),
  Nat.shiftLeft_eq,Nat.add_comm]
theorem mid120 (y z : Word) : (hi120 y z).toNat =
  y.toNat%2^56 + z.toNat%165 * 2^56:=by
 have low : ((y <<< (8:Nat)) >>> (8:Nat)).toNat=y.toNat % 2^56:=by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega
 have high : (rem156 z <<< (56:Nat)).toNat=(z.toNat%165) <<< (56:Nat):=by
  rw [BitVec.toNat_shiftLeft,remainder,Nat.shiftLeft_eq]
  omega
 rw [hi120,rem_word,BitVec.toNat_or,low,high,Nat.or_comm,
  ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0<2^56)),
  Nat.shiftLeft_eq,Nat.add_comm]
theorem words_of_eq (a : Node) (x y z : Word)
  (h : x.toNat + 2^64*y.toNat + 2^128*z.toNat=a.toNat) :
  x = a.extractLsb' 0 64 ∧ y = a.extractLsb' 64 64 ∧ z = a.extractLsb' 128 64 := by
 have hx:=x.isLt
 have hy:=y.isLt
 have hz:=z.isLt
 refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] <;> omega
theorem two_limbs (v p q : Nat) (hq : q ∣ p) :
  v%p + p*((v/p%p)%q)=v%(p*q):=by
 have h:=Nat.mod_add_div (v%(p*q)) p
 rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)] at h
 rw [Nat.mod_mod_of_dvd _ hq]
 exact h
theorem hi_sum (a b c : Nat) (hc : c<165) (ab : a + 2^64*b < 2^121) :
  a + 2^64*(b+c%2^7*2^57) + 2^128*(c/2^7)=(a+2^64*b+c*2^121)%2^129:=by
 rw [Nat.mod_eq_of_lt (by omega : a+2^64*b+c*2^121 < 2^129)]
 have h:=Nat.mod_add_div c (2^7)
 omega
theorem lo_sum (a b c : Nat) (hc : c<165) (ab : a + 2^64*b < 2^120) :
  a + 2^64*(b+c*2^56) + 2^128*0=(a+2^64*b+c*2^120)%2^129:=by
 rw [Nat.mod_eq_of_lt (by omega : a+2^64*b+c*2^120 < 2^129)]
 omega
theorem project121 (a : Answer) :
  a.extractLsb' 0 64 = (project 121 a).extractLsb' 0 64 ∧
  hi121 (a.extractLsb' 64 64) (a.extractLsb' 128 64) = (project 121 a).extractLsb' 64 64 ∧
  rem156 (a.extractLsb' 128 64) >>> (7:Nat) = (project 121 a).extractLsb' 128 64 := by
 apply words_of_eq
 simp only [mid121,BitVec.toNat_ushiftRight,remainder,BitVec.extractLsb'_toNat,
  Nat.shiftRight_eq_div_pow,project,BitVec.toNat_ofNat,Nat.pow_zero,Nat.div_one]
 have e : a.toNat%2^64+2^64*((a.toNat/2^64%2^64)%2^57)=a.toNat%2^121 :=
  two_limbs _ _ _ (by exact ⟨128,by decide⟩)
 rw [← e]
 apply hi_sum _ _ _ (Nat.mod_lt _ (by decide))
 rw [e]
 exact Nat.mod_lt _ (by decide)
theorem project120 (a : Answer) :
  a.extractLsb' 0 64 = (project 120 a).extractLsb' 0 64 ∧
  hi120 (a.extractLsb' 64 64) (a.extractLsb' 128 64) = (project 120 a).extractLsb' 64 64 ∧
  (0:Word) = (project 120 a).extractLsb' 128 64 := by
 apply words_of_eq
 simp only [mid120,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,project,
  BitVec.toNat_ofNat,show (0:Word).toNat=0 by rfl,Nat.pow_zero,Nat.div_one]
 have e : a.toNat%2^64+2^64*((a.toNat/2^64%2^64)%2^56)=a.toNat%2^120 :=
  two_limbs _ _ _ (by exact ⟨256,by decide⟩)
 rw [← e]
 apply lo_sum _ _ _ (Nat.mod_lt _ (by decide))
 rw [e]
 exact Nat.mod_lt _ (by decide)
end A156.KG.Chain
end
