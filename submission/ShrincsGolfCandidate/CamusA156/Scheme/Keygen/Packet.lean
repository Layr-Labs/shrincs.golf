-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.KeyPrefix
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 2048
section
namespace A156.KG.Chain
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Flow A156.Paid A156.Trace
def pairWords (x : Node) : List Word := [x.extractLsb' 0 64,x.extractLsb' 64 64]
def payloadWords (xs : List Node) : List Word:=xs.flatMap pairWords
def packet (hd : Nat) (xs : List Node) : List Word:=BitVec.ofNat 64 hd :: 0 :: payloadWords xs
def blend : List Word→ Nat
 | []=>0
 | w::ws=>w.toNat + 2^64 * blend ws
theorem blend_bound (ws : List Word) : blend ws < 2^(64*ws.length):=by
 induction ws with
 | nil=>decide
 | cons w ws ih =>
  have hw:=w.isLt
  rw [blend,List.length_cons,Nat.mul_succ,Nat.pow_add]
  omega
theorem blend_get (ws : List Word) (i : Nat) :
  blend ws / 2^(64*i) % 2^64=(ws.getD i 0).toNat:=by
 induction ws generalizing i with
 | nil=>simp [blend]
 | cons w ws ih =>
  cases i with
  | zero =>
   change (w.toNat+2^64*blend ws)/1%2^64=w.toNat
   rw [Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w.isLt]
  | succ i =>
   rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(64*i)),← Nat.div_div_eq_div_mul,
    blend,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt w.isLt,Nat.zero_add]
   exact ih i
theorem blend_extract (ws : List Word) (n i : Nat) (hn : ws.length ≤ n) :
  (BitVec.ofNat (64*n) (blend ws)).extractLsb' (64*i) 64 = ws.getD i 0 := by
 apply BitVec.eq_of_toNat_eq
 have h:=lt_of_lt_of_le (blend_bound ws)
  (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left _ hn))
 rw [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
  Nat.shiftRight_eq_div_pow,blend_get]
theorem lower_pair (x : Node) :
  (x.extractLsb' 0 64).toNat + 2^64 * (x.extractLsb' 64 64).toNat = x.toNat%2^128 := by
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
 omega
theorem blend_payload (xs : List Node) : blend (payloadWords xs)=payload xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  change (x.extractLsb' 0 64).toNat + 2^64 *
   ((x.extractLsb' 64 64).toNat + 2^64 * blend (payloadWords xs)) =
   x.toNat%2^128 + 2^128 * payload xs
  rw [ih,Nat.mul_add,← Nat.add_assoc,lower_pair,← Nat.mul_assoc]
  rfl
theorem packet_length (hd : Nat) (xs : List Node) : (packet hd xs).length=2*xs.length+2:=by
 have h : (payloadWords xs).length=2 * xs.length:=by
  unfold payloadWords
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
   rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
    show (pairWords x).length=2 by rfl]
   omega
 rw [packet,List.length_cons,List.length_cons,h]
theorem blend_packet (hd : Nat) (xs : List Node) (hh : hd < 2^64) :
  blend (packet hd xs)=hd + payload xs * 2^128:=by
 rw [packet,blend,blend,blend_payload,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hh,
  show (0:Word).toNat=0 by rfl,Nat.zero_add,← Nat.mul_assoc,Nat.mul_comm (2^64*2^64)]
 rfl
end A156.KG.Chain
end
