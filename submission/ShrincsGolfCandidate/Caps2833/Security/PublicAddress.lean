import ShrincsGolfCandidate.Caps2833.Security.Disclosure
import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.F5_2871.SecTransfer

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical LeafWords F5_2871.SecPlanting
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- The six-block leaf request embeds its complete tree index in its first word.
All single-block forest and hypertree requests carry their tree in word one. -/
abbrev Address := BitVec 64 × BitVec 64

def site (header tree : Nat) : Address := (BitVec.ofNat 64 header,BitVec.ofNat 64 tree)

def address (q : Query) : Address :=
  site (limb 0 q.2.toNat) (if q.1=5 then 0 else limb 1 q.2.toNat)

private theorem trunc (x : Nat) : BitVec.ofNat 64 (x%2^64)=BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_mod _ _

private theorem receipt (n header tree : Nat) (tail : List Nat) (fits : tail.length+2 ≤ 8*(n+1)) :
   address ⟨n, BitVec.ofNat (8*(64*(n+1))) (packWords (header::tree::tail))⟩=
     site header (if n=5 then 0 else tree) := by
  have b:=pack_bound (header::tree::tail)
  have al : 64*(header::tree::tail).length≤8*(64*(n+1)) := by simp at *;omega
  have limit:=b.trans_le (Nat.pow_le_pow_right (by decide : 0<2) al)
  simp only [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit,limb_pack,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  by_cases hn : n=5 <;> simp only [hn,if_true,if_false,site,R,trunc]

theorem chain_address (l lf tree c j x : Nat) :
    address (chainQuery l lf tree c j x)=site (24+256*l+4096*lf+2^24*c+2^32*j) tree :=
  receipt 0 _ _ _ (by change 8≤8;decide)

theorem merge_address (l level j tree left right : Nat) :
    address (mergeQuery l level j tree left right)=site (32+256*l+4096*level+65536*j) tree :=
  receipt 0 _ _ _ (by change 8≤8;decide)

private theorem frame_address (tag pos a b c d e f : Nat) :
  address (Forest.frame tag pos a b c d e f)=site tag pos := by
  have eq : Forest.frame tag pos a b c d e f = oneBlock [tag,pos,a,b,c,d,e,f] := by
    simp only [Forest.frame,oneBlock,packWords,Nat.mul_zero,Nat.add_zero]
  rw [eq];exact receipt 0 _ _ _ (by change 8≤8;decide)

theorem forest_address (pos tag a b : Nat) (top : Bool) :
    address (Forest.nodeQuery pos tag a b top)=site tag pos := by
  cases top <;> exact frame_address ..

private theorem first (n head : Nat) (tail : List Nat) (len : tail.length+1≤8*(n+1)) :
  limb 0 (BitVec.ofNat (8*(64*(n+1))) (packWords (head::tail))).toNat=head%2^64 := by
  have b:=pack_bound (head::tail)
  have al : 64*(head::tail).length≤8*(64*(n+1)) := by simp at *;omega
  have limit:=b.trans_le (Nat.pow_le_pow_right (by decide : 0<2) al)
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit,limb_pack,List.getElem?_cons_zero,Option.getD_some,R]

theorem leaf_address (l lf tree : Nat) (ends : List Nat) (len : ends.length≤23) :
    address (leafQuery l lf tree ends)=site (28+256*l+4096*lf+2^24*tree) 0 := by
  let tag:=28+256*l+4096*lf+2^24*tree
  let rest:=body ends++List.replicate (46-(body ends).length) 0++[flags ends]
  have k : rest.length+1≤8*(5+1) := by simpa only [words,List.length_cons] using (words_len tag ends len).le
  change site (limb 0 (BitVec.ofNat (8*(64*(5+1))) (packWords (tag::rest))).toNat) 0=site tag 0
  rw [first 5 tag rest k];simp only [site,trunc]

#print axioms chain_address
#print axioms leaf_address
#print axioms forest_address
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
