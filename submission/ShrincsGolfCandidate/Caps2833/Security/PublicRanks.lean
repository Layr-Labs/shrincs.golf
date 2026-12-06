import ShrincsGolfCandidate.Caps2833.Security.PublicAddress
import ShrincsGolfCandidate.Caps2833.Logical.Path

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting
set_option autoImplicit false
set_option maxHeartbeats 650000

def rank (a : Address) : Nat :=
  let header:=a.1.toNat
  let r:=header/256%16
  let base:=(11-r)*512
  let tag:=header%256
  if tag=4 then base+1+header/2^24%16 else
  if tag=8 then base+40 else
  if tag=12 then base+41+(3-header/2^20%8)*64+header/2^28%32 else
  if tag=16 then base+40+(4-header/2^20%8)*64 else
  if tag=20 then 6000+(5-r) else
  if tag=24 then 6100+header/2^32%256 else
  if tag=28 then 6400 else
  if tag=32 then 6400+header/4096%16 else 0

def chainSite (l lf tree c j : Nat) : Address :=site (24+256*l+4096*lf+2^24*c+2^32*j) tree

def leafSite (l lf tree : Nat) : Address :=site (28+256*l+4096*lf+2^24*tree) 0

def mergeSite (l level j tree : Nat) : Address :=site (32+256*l+4096*level+65536*j) tree

theorem chain_rank (l lf tree c j : Nat) (hl:l<16) (hf:lf<4096) (hc:c<256) (hj:j<256) :
  rank (chainSite l lf tree c j)=6100+j := by
  have t:24+256*l+4096*lf+2^24*c+2^32*j<2^64:=by omega
  simp only [rank,chainSite,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt t]
  rw [show (24+256*l+4096*lf+2^24*c+2^32*j)%256=24 by omega];norm_num1 <;> simp only [if_false,if_true] <;> omega

theorem leaf_rank (l lf tree : Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^40) :
  rank (leafSite l lf tree)=6400 := by
  have t:28+256*l+4096*lf+2^24*tree<2^64:=by omega
  simp only [rank,leafSite,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt t]
  rw [show (28+256*l+4096*lf+2^24*tree)%256=28 by omega];norm_num1 <;> simp only [if_false,if_true]

theorem merge_rank (l level j tree : Nat) (hl:l<16) (hd:level<16) (hn:j<2^48) :
  rank (mergeSite l level j tree)=6400+level := by
  have t:32+256*l+4096*level+65536*j<2^64:=by omega
  simp only [rank,mergeSite,site,BitVec.toNat_ofNat,Nat.mod_eq_of_lt t]
  rw [show (32+256*l+4096*level+65536*j)%256=32 by omega];norm_num1 <;> simp only [if_false,if_true] <;> omega

/-- The lower tree's prefix carries the route class. The top tree shares one
address and chooses the route separately for each leaf. -/
def region (l tree lf : Nat) : Bool :=
  if l=3 then decide (124≤lf) else
  decide (tree < (match l with | 0=>268435456 | 1=>262144 | _=>512))

theorem region_real (p : Position) (l : Fin 4) (lf : Nat) :
  region l.val (treeId p l) lf = leafRoute (route p) l.val lf := by
  have h0:=p.1.isLt;have h1:=p.2.isLt
  fin_cases l <;> by_cases deep:p.1.val<124 <;>
    simp [region,treeId,F5Caps2833.Address.physical,F5Caps2833.Address.flag,F5Caps2833.Address.loc,
      F5Caps2833.Address.afterSize,F5Caps2833.Address.heightSize,F5Caps2833.Address.stride,
      F5Caps2833.Address.deep,leafRoute,route,deep] <;> omega

#print axioms region_real
#print axioms chain_rank
#print axioms merge_rank
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
