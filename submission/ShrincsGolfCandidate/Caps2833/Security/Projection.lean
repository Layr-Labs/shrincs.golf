import ShrincsGolfCandidate.F5_2871.Rates

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Projection
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- `true` selects the 113-bit chain node; `false` selects the 112-bit Merkle node. -/
abbrev lowRadix (chain : Bool) : Nat := if chain then 2^113 else 2^112
abbrev freeLows (chain : Bool) : Nat := if chain then 32768 else 65536
abbrev quotient : Nat := 2^128/36079
abbrev cap (chain : Bool) := 36079*lowRadix chain

def project (chain : Bool) (v : BitVec 256) : Nat :=
  v.toNat % lowRadix chain + lowRadix chain * ((v.toNat/2^128)%36079)

def point (chain : Bool) (x : Nat) := Finset.univ.filter (fun v : BitVec 256 => project chain v=x)

def pointMass (chain : Bool) (x : Nat) : Nat :=
  freeLows chain * (quotient + if x < 14820*lowRadix chain then 1 else 0)

private def indexOf (chain : Bool) (v : Nat) :=
  (v/lowRadix chain)%freeLows chain + freeLows chain * ((v/2^128)/36079)

private def encode (chain : Bool) (x i : Nat) :=
  x % lowRadix chain + lowRadix chain*(i%freeLows chain) + 2^128*(x/lowRadix chain + 36079*(i/freeLows chain))

macro "project_arith" : tactic => `(tactic|
  (first | split_ifs at * | skip) <;> norm_num at * <;> omega)

theorem project_lt (chain : Bool) (v : BitVec 256) : project chain v < cap chain := by
  cases chain <;> unfold project cap lowRadix <;> project_arith

private theorem index_bound (chain : Bool) (v : BitVec 256) : indexOf chain v.toNat < pointMass chain (project chain v) := by
  have hv:=v.isLt
  cases chain <;> simp only [pointMass,project,indexOf,lowRadix,freeLows,quotient,Bool.false_eq_true,if_false,if_true] <;> project_arith

private theorem encoding (chain : Bool) (x i : Nat) (hx : x<cap chain) (hi : i<pointMass chain x) :
    encode chain x i < 2^256 ∧
    (encode chain x i % lowRadix chain + lowRadix chain*((encode chain x i/2^128)%36079) = x) ∧
    indexOf chain (encode chain x i)=i := by
  cases chain <;> simp only [cap,pointMass,lowRadix,freeLows,quotient,encode,indexOf,Bool.false_eq_true,if_false,if_true] at * <;> project_arith

private theorem reconstruct (chain : Bool) (v : BitVec 256) : encode chain (project chain v) (indexOf chain v.toNat)=v.toNat := by
  have hv:=v.isLt
  cases chain <;> simp only [encode,project,indexOf,lowRadix,freeLows,Bool.false_eq_true,if_false,if_true] <;> project_arith

private def fiberEquiv (chain : Bool) (x : Nat) (hx : x<cap chain) : ↥(point chain x) ≃ Fin (pointMass chain x) where
  toFun := fun ⟨v,hv⟩ => ⟨indexOf chain v.toNat,by
    have he : project chain v=x := (Finset.mem_filter.mp hv).2
    rw [←he];exact index_bound _ _⟩
  invFun := fun i => ⟨BitVec.ofNat 256 (encode chain x i.val),by
    obtain ⟨hs,hp,_⟩:=encoding chain x i.val hx i.isLt
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    simpa only [project,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hs] using hp⟩
  left_inv := by
    rintro ⟨v,hv⟩; apply Subtype.ext;apply BitVec.eq_of_toNat_eq
    have he : project chain v=x := (Finset.mem_filter.mp hv).2
    change (encode chain x (indexOf chain v.toNat))%2^256=v.toNat
    rw [←he,reconstruct,Nat.mod_eq_of_lt v.isLt]
  right_inv := by
    intro i; apply Fin.ext
    obtain ⟨hs,_,hi⟩:=encoding chain x i.val hx i.isLt
    change indexOf chain ((encode chain x i.val)%2^256)=i.val
    rw [Nat.mod_eq_of_lt hs,hi]

theorem point_card (chain : Bool) (x : Nat) (hx : x<cap chain) :
    (point chain x).card=pointMass chain x := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr (fiberEquiv chain x hx)

#print axioms point_card
end ShrincsGolfCandidate.Caps2833.Security.Projection

