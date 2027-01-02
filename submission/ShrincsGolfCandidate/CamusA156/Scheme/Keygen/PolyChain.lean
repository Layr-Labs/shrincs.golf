-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.Packet
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 2048
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def src : Word:=word 0xfec658
def dst : Word:=word 0xfec5b0
def cells (h t : Nat) (xs : List Node) : List Word :=
 word h :: word t :: payloadWords xs
theorem cells_value (h t : Nat) (xs : List Node) (bh : h < 2^64) :
  blend (cells h t xs)=h + t%2^64*2^64 + payload xs*2^128:=by
 rw [cells,blend,blend,blend_payload,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt bh,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,
   Nat.mul_comm (2^64) (t%2^64),Nat.mul_comm (2^64*2^64)]
 rfl
theorem cells_request {s : MachineState} {hd t : Nat} {xs : List Node}
    (bh : hd < 2^64) (few : xs.length ≤ 3)
    (start : s.getReg .x10=src) (len : s.getReg .x11=64)
    (h : ∀ u < 8,s.getMem (src + BitVec.ofNat 64 (8*u)) =
      (cells hd t xs).getD u 0) :
    hashInput s=A156.Flow.one (hd + t%2^64*2^64 + payload xs*2^128):=by
  have b : (cells hd t xs).length ≤ 8:=by
    change (packet hd xs).length ≤ 8
    rw [packet_length]
    omega
  rw [← cells_value hd t xs bh,hashInput,start,len]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact KeyPrefix.aligned_read s src 8 _ (by decide) (by decide)
    (fun u hu=>(h u hu).trans (blend_extract _ 8 u b).symm)
theorem words_request {s : MachineState} {k l t i j n : Nat} {xs : List Node}
    (short : k ≠ 2) (few : xs.length ≤ 3)
    (start : s.getReg .x10=src) (len : s.getReg .x11=64)
    (h : ∀ u < 8,s.getMem (src + BitVec.ofNat 64 (8*u)) =
      (cells (hdr 0 k l i j n (hi xs)) t xs).getD u 0) :
    hashInput s=circuit k l t i j n xs:=by
  rw [circuit,if_neg short]
  exact cells_request (by unfold hdr; omega) few start len h
end A156.VerifyWalk.Terminal
end
