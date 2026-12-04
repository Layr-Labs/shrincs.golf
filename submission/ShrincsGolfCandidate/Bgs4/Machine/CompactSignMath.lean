import ShrincsGolfCandidate.Bgs4.CompactWire
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
private theorem formulas : ∀ x : Fin 128,
    two (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 2) ∧
    three (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 3) ∧
    four (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 4) := by decide +kernel

private theorem down (x n : Nat) (hx : x<2^64) : (BitVec.ofNat 64 x >>> n)=BitVec.ofNat 64 (x/2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt ((Nat.div_le_self x _).trans_lt hx)).symm

private theorem add_const (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x+y) := BitVec.ofNat_add_ofNat x y

theorem rank_eq (a b c d : Nat) (ha:a<2^23) (hb:b<2^23) (hc:c<2^24) (hd:d<2^24) :
    rank (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)=
    BitVec.ofNat 64 (CompactColex.rank (CompactColex.bars (CompactWire.high a b c d))) := by
  have a2 := formulas ⟨a/524288+b/524288+1,by omega⟩
  have a3 := formulas ⟨a/524288+b/524288+1+c/262144+1,by omega⟩
  have a4 := formulas ⟨a/524288+b/524288+1+c/262144+1+d/1048576+1,by omega⟩
  dsimp only at a2 a3 a4
  unfold rank
  rw [down a 19 (by omega),down b 19 (by omega),down c 18 (by omega),down d 20 (by omega)]
  have one : (1 : Word)=BitVec.ofNat 64 1 := rfl
  simp only [one,add_const] 
  simp only [show (2^19:Nat)=524288 by decide,show (2^18:Nat)=262144 by decide,show (2^20:Nat)=1048576 by decide]
  rw [a2.1,a3.2.1,a4.2.2,add_const,add_const,add_const,CompactColex.rank_formula]
  unfold CompactWire.high
  have eq3 : a/524288+b/524288+1+c/262144+1 = a/524288+b/524288+c/262144+2 := by omega
  have eq4 : a/524288+b/524288+1+c/262144+1+d/1048576+1 = a/524288+b/524288+c/262144+d/1048576+3 := by omega
  rw [eq4,eq3]

end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactSign.rank_eq
