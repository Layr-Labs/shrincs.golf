import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.RankArithmetic
open ShrincsGolf ShrincsGolfCandidate.Caps2833.Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Word := BitVec 64
def value (lo hi : Word) := lo.toNat+2^64*hi.toNat

/-- Adding the complement of both boundary limbs supplies the signer's extra subtraction of one. -/
theorem subParts (rawLo rawHi baseLo baseHi : Word) :
    let lo:=rawLo + ~~~baseLo
    let carry : Word := if BitVec.ult lo rawLo then 1 else 0
    let hi := ~~~baseHi+carry+rawHi
    value lo hi = (value rawLo rawHi + 2^128 - (value baseLo baseHi + 1)) % 2^128 := by
  dsimp only [value]
  have x:=rawLo.isLt;have y:=rawHi.isLt;have p:=baseLo.isLt;have q:=baseHi.isLt
  simp only [BitVec.ult,BitVec.toNat_add,BitVec.toNat_not]
  split <;> rename_i hh <;> simp at hh ⊢ <;> omega

theorem lex (x y u v : Word) : value x y < value u v ↔ y < v ∨ y=v ∧ x<u := by
  have hx:=x.isLt;have hu:=u.isLt
  simp only [value,BitVec.lt_def];constructor
  · intro h
    by_cases e : y.toNat=v.toNat
    · exact Or.inr ⟨BitVec.eq_of_toNat_eq e,by omega⟩
    · exact Or.inl (by omega)
  · rintro (a|⟨rfl,a⟩) <;> omega

/-- A projected digest and its carry-indexed boundary live far enough below 2^128
that the modular low comparison cannot wrap into a valid rank. -/
theorem accepts (l : Fin 4) (r : Bool) (a raw : Nat) (hv : raw<MerkleSize) :
    let s:=params r l
    let target:=a%s.divisor
    let base:=target*s.words
    let rank:=(raw+2^128-(base+1))%2^128
    (rank<s.words ↔ ∃ k, readRank s raw=some (target,k)) ∧
      (rank<s.words → readRank s raw=some (target,rank)) := by
  dsimp only
  let s:=params r l
  let target:=a%s.divisor
  let base:=target*s.words
  change _ ∧ _
  have f:=layerFacts r l
  have hd : 0<s.divisor:=f.1
  have hc : 0<s.words:=f.2.1
  have hf : s.words*s.divisor<MerkleSize:=f.2.2.2.2.2.2.1
  have tlt : target<s.divisor:=Nat.mod_lt _ hd
  have width : s.words<2^120 := by cases r <;> fin_cases l <;> decide +kernel
  have mulLo := Nat.mul_le_mul_right s.words (show target+1≤s.divisor by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s.divisor s.words] at mulLo
  change base+s.words≤s.words*s.divisor at mulLo
  have bounded : base+s.words<2^128 := by dsimp only [MerkleSize] at *;omega
  have hnear : base+1+s.words<2^128 := by dsimp only [MerkleSize] at *;omega
  change ((((raw+2^128-(base+1))%2^128<s.words) ↔ ∃k,readRank s raw=some (target,k)) ∧ _)
  have band : (raw+2^128-(base+1))%2^128<s.words ↔ base<raw ∧ raw≤base+s.words := by
    by_cases b : base<raw
    · have eq:raw+2^128-(base+1)=raw-(base+1)+2^128:=by omega
      rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by dsimp only [MerkleSize] at hv;omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have split (m : Nat) (hr : raw=base+1+m) (hm : m<s.words) : readRank s raw = some (target,m) := by
    have inRange : ¬(raw=0 ∨ s.words*s.divisor<raw):=by omega
    unfold readRank;rw [if_neg inRange]
    have eq: raw-1=target*s.words+m:=by change raw-1=base+m;omega
    rw [eq,Nat.mul_comm target s.words,Nat.mul_add_div hc,Nat.div_eq_of_lt hm,Nat.add_zero]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hm]
  have back (m : Nat) (ok : readRank s raw=some (target,m)) : base<raw ∧ raw≤base+s.words := by
    unfold readRank at ok
    split at ok
    · contradiction
    · rename_i bound
      simp only [Option.some.injEq,Prod.mk.injEq] at ok
      have e:=Nat.div_add_mod (raw-1) s.words
      have hr:=Nat.mod_lt (raw-1) hc
      rw [ok.1,Nat.mul_comm s.words target] at e
      change base + (raw-1)%s.words = raw-1 at e
      omega
  have fromBand (p : (raw+2^128-(base+1))%2^128<s.words) :
      readRank s raw = some (target,(raw+2^128-(base+1))%2^128) := by
    obtain ⟨lo,hi⟩:=band.mp p
    have eq:raw+2^128-(base+1)=raw-(base+1)+2^128:=by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by dsimp only [MerkleSize] at hv;omega)]
    apply split <;> omega
  exact ⟨⟨fun p=>⟨_,fromBand p⟩,fun ⟨m,hm⟩=>band.mpr (back m hm)⟩,fromBand⟩

#print axioms subParts
#print axioms accepts
end ShrincsGolfCandidate.Caps2833.Signer.RankArithmetic
