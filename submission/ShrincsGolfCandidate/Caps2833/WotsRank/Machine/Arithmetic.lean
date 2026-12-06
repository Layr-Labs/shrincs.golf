import Init

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev U64 := BitVec 64

def pairNat (lo hi : U64) := hi.toNat * 2^64 + lo.toNat

def borrow (x y : U64) : U64 := if x.toNat < y.toNat then 1 else 0

theorem pair_lt (lo hi lo' hi' : U64) : pairNat lo hi < pairNat lo' hi' ↔
    hi.toNat < hi'.toNat ∨ (hi=hi' ∧ lo.toNat<lo'.toNat) := by
  have a:=lo.isLt
  have b:=lo'.isLt
  have eq : hi=hi' ↔ hi.toNat=hi'.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  simp only [pairNat,eq]
  omega

theorem pair_sub (a b c d : U64) (ord : pairNat c d≤pairNat a b) :
    pairNat (a-c) (b-d-borrow a c) = pairNat a b-pairNat c d := by
  have A:=a.isLt
  have B:=b.isLt
  have C:=c.isLt
  have D:=d.isLt
  unfold pairNat at *
  by_cases h : a.toNat<c.toNat
  · have t : d.toNat<b.toNat := by omega
    simp only [borrow,if_pos h,BitVec.toNat_sub,show (1:U64).toNat=1 from rfl]
    omega
  · have t : d.toNat≤b.toNat := by omega
    simp only [borrow,if_neg h,BitVec.toNat_sub,show (0:U64).toNat=0 from rfl]
    omega

theorem pair_add_mod (a b c d : U64) :
    pairNat (a+c) (b+d+borrow (a+c) a) = (pairNat a b+pairNat c d)%(2^128) := by
  have A:=a.isLt
  have B:=b.isLt
  have C:=c.isLt
  have D:=d.isLt
  unfold pairNat borrow
  simp only [BitVec.toNat_add]
  split <;> simp only [show (0:U64).toNat=0 from rfl,show (1:U64).toNat=1 from rfl] <;> omega

#print axioms pair_sub
#print axioms pair_add_mod
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
