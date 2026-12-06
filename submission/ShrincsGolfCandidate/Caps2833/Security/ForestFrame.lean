import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.F5_2871.SecCodec

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.ForestFrame
open ShrincsGolf Forest F5_2871.SecCodec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem words {a b c d e f g h a' b' c' d' e' f' g' h' : Nat}
    (eq : frame a b c d e f g h=frame a' b' c' d' e' f' g' h') :
    a%2^64=a'%2^64 ∧ b%2^64=b'%2^64 ∧ c%2^64=c'%2^64 ∧ d%2^64=d'%2^64 ∧
    e%2^64=e'%2^64 ∧ f%2^64=f'%2^64 ∧ g%2^64=g'%2^64 ∧ h%2^64=h'%2^64 := by
  rw [Physical.frame_pack,Physical.frame_pack] at eq
  obtain ⟨a,b,c,d,e,f,g,h⟩:=qBlock1_words eq
  exact ⟨congrArg BitVec.toNat a,congrArg BitVec.toNat b,congrArg BitVec.toNat c,
     congrArg BitVec.toNat d,congrArg BitVec.toNat e,congrArg BitVec.toNat f,
     congrArg BitVec.toNat g,congrArg BitVec.toNat h⟩

/-- All 129 bits of each forest chain and all 128 bits of each Merkle root
survive the two distinct forest request formats. -/
theorem node_injective (top : Bool) {pos pos' tag tag' a b c d : Nat}
    (hp : pos<2^64) (hp' : pos'<2^64) (ht : tag<2^64) (ht' : tag'<2^64)
    (bounds : ∀x ∈ [a,b,c,d], x < (if top then 2^128 else 2^129))
    (eq : nodeQuery pos tag a b top=nodeQuery pos' tag' c d top) :
    pos=pos' ∧ tag=tag' ∧ a=c ∧ b=d := by
  have ha:=bounds a (by simp);have hb:=bounds b (by simp)
  have hc:=bounds c (by simp);have hd:=bounds d (by simp)
  cases top
  · simp only [nodeQuery,Bool.false_eq_true,if_false] at eq ha hb hc hd
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=words eq
    omega
  · simp only [nodeQuery,if_true] at eq ha hb hc hd
    obtain ⟨w0,w1,w2,w3,w4,w5,_,_⟩:=words eq
    omega

/-- Recover the message and canonical 129-bit salt from the actual H_MSG query. -/
theorem hmsg_injective {a b : Nat} {m n : Message} (ha : a<2^129) (hb : b<2^129)
    (eq : hmsgQuery a m=hmsgQuery b n) : a=b ∧ m=n := by
  obtain ⟨high,_,lo,mid,m0,m1,m2,m3⟩:=words eq
  have mw (s : Message) (j : Nat) : word64 s j < 2^64 := BitVec.isLt _
  have limbEq (j : Nat) (eq : word64 m j%2^64=word64 n j%2^64) :
      word64 m j=word64 n j := by simpa only [Nat.mod_eq_of_lt (mw _ _)] using eq
  have p0:=limbEq 0 m0;have p1:=limbEq 1 m1;have p2:=limbEq 2 m2;have p3:=limbEq 3 m3
  constructor
  · omega
  · apply BitVec.eq_of_toNat_eq
    simp only [word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at p0 p1 p2 p3
    have lm:=m.isLt;have ln:=n.isLt
    omega

#print axioms node_injective
#print axioms hmsg_injective
end ShrincsGolfCandidate.Caps2833.Security.ForestFrame
