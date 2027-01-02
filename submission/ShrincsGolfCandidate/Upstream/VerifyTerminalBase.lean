-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Keygen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.KeyBasis
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def pairBits (u v : Word):=((v <<< (1:Nat)) &&& 2#64) ||| (u &&& 1#64)
theorem high_word (x : Node) : highNode x=word (x.toNat / 2^128):=by
 have hx:=x.isLt
 apply asWord
 rw [highNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
theorem pair_bits (x y : Node) : pairBits (highNode x) (highNode y)=word (A156.Flow.hi [x,y]):=by
 have hx:=x.isLt
 have hy:=y.isLt
 rw [high_word,high_word]
 simp only [A156.Flow.hi,Nat.mul_zero,Nat.add_zero]
 rcases (show x.toNat/2^128 = 0 ∨ x.toNat/2^128 = 1 by omega) with e|e <;>
   rcases (show y.toNat/2^128=0∨y.toNat/2^128=1 by omega) with f|f <;> rw [e,f] <;> decide
def mixHead (p a b : Word):=((pairBits a b <<< (40:Nat)) ||| p) + 2816#64
theorem mix_mask (site : Nat) (x y : Node) (hs : site < 2053) :
  mixHead (word (site*2^16)) (highNode x) (highNode y) =
   word (hdr 0 11 0 site 0 0 (A156.Flow.hi [x,y])):=by
 have hx:=x.isLt
 have hy:=y.isLt
 have ht : A156.Flow.hi [x,y] < 4:=by simp only [A156.Flow.hi];omega
 apply asWord
 rw [mixHead,pair_bits,BitVec.toNat_add,BitVec.toNat_or,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word_num (by omega),word_num (by omega),
  Nat.mod_eq_of_lt (by omega : A156.Flow.hi [x,y]*2^40 < 2^64),Nat.or_comm,glue 40 (by omega)]
 rw [show (2816#64).toNat=2816 by decide,hdr]
 omega
variable {s : MachineState} {d : Draw} {x y : Node}
end A156.VerifyWalk.Terminal
end
