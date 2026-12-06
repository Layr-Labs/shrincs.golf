import ShrincsGolfCandidate.Caps2833.WireDivisionBank

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000

private theorem trunc_nat (v : Nat) :
    (BitVec.ofNat 64 v).truncate 32=BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)

private theorem div_words (r a d : Nat) (rlt : r<2^32) (alt : a<2^32)
    (hd : 0<d) (short : d<2^64) (vlt : r*2^32+a<2^64) :
    let w := (BitVec.ofNat 64 r <<< 32) ||| (BitVec.ofNat 32 a).zeroExtend 64
    let q := rv64_divu w (BitVec.ofNat 64 d)
    w-q*BitVec.ofNat 64 d=BitVec.ofNat 64 ((r*2^32+a)%d) ∧ q.truncate 32=BitVec.ofNat 32 ((r*2^32+a)/d) := by
  dsimp only
  rw [packed_nat r a rlt alt,rv64_divu_ofNat (r*2^32+a) d vlt hd short]
  exact ⟨minus_product _ d vlt,trunc_nat _⟩

private theorem next32 (n d i : Nat) (hd : 0<d) (cap : d<2^32) : remAbove n d i<2^32 :=
  (Nat.mod_lt _ hd).trans cap
private theorem limb32 (n i : Nat) : limb n i<2^32 := Nat.mod_lt _ (by decide)

attribute [local irreducible] limb remAbove rv64_divu

/-- The arithmetic used by all three actual DIVU loops, with both carries. -/
theorem word_division (n d i : Nat) (hd : 0<d) (cap : d<2^32) :
  let w := (BitVec.ofNat 64 (remAbove n d (i+1)) <<< 32) ||| (BitVec.ofNat 32 (limb n i)).zeroExtend 64
  let q := rv64_divu w (BitVec.ofNat 64 d)
  w-q*BitVec.ofNat 64 d=BitVec.ofNat 64 (remAbove n d i) ∧ q.truncate 32=BitVec.ofNat 32 (limb (n/d) i) := by
  obtain ⟨vlt,digit,next,_⟩:=limb_step n d i hd cap
  obtain ⟨p,q⟩:=div_words (remAbove n d (i+1)) (limb n i) d (next32 _ _ _ hd cap) (limb32 _ _) hd
    (cap.trans (by decide : 2^32<2^64)) vlt
  exact ⟨p.trans (congrArg (BitVec.ofNat 64) next),q.trans (congrArg (BitVec.ofNat 32) digit)⟩

/-- Slots beyond a normalized count are already zero on both sides of a pass. -/
theorem above_zero (n count i : Nat) (hn : n<2^(32*count)) (hc : count ≤ i) : limb n i=0 := by
  have room : n<2^(32*i) := hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 hc))
  unfold limb;rw [Nat.div_eq_of_lt room,Nat.zero_mod]

theorem mixed_start (s : MachineState) (b limit count n d : Nat) (nfits : n<2^(32*count))
    (bank : BankAt s b limit n) : mixed s b limit n d count := by
  intro i hi
  rw [bank i hi]
  by_cases small : i<count
  · rw [if_pos small]
  · have le : count ≤ i := Nat.le_of_not_gt small
    rw [if_neg small,above_zero n count i nfits le,above_zero (n/d) count i ((Nat.div_le_self _ _).trans_lt nfits) le]
#print axioms word_division
#print axioms mixed_start
end ShrincsGolfCandidate.Caps2833.WireBank
