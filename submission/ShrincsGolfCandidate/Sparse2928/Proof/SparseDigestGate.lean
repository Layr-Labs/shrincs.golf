import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact mixed-radix interpretation and preimage count of the digest gate
executed by the 2,928-byte sparse guarded graph. -/
namespace ShrincsGolfCandidate.Sparse2928.DigestGate

def Digits : List Nat → Type
  | [] => Unit
  | d :: ds => Fin d × Digits ds

def radix : List Nat → Nat
  | [] => 1
  | d :: ds => radix ds * d

def little : (ds : List Nat) → Digits ds ≃ Fin (radix ds)
  | [] => {toFun := fun _ => (0:Fin 1), invFun := fun _ => (),
           left_inv := fun _ => rfl, right_inv := fun i => @Subsingleton.elim (Fin 1) _ _ i}
  | d :: ds => (Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (little ds) (Equiv.refl (Fin d))).trans finProdFinEquiv)

theorem read_word {d : Nat} {ds : List Nat} (x : Fin (radix (d::ds))) :
    ((little (d::ds)).symm x).1.val = x.val % d ∧
      (little ds (((little (d::ds)).symm x).2)).val = x.val / d := by
  constructor
  · rfl
  · change (little ds ((little ds).symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl

def layout : List Nat := [2^36,64] ++ List.replicate 10 16 ++ [8] ++ List.replicate 10 1190 ++ [442]

abbrev Fields := Digits layout
def copies := 9562215499481
def limit := copies * radix layout

theorem dimensions : radix layout = 2^85 * 1190^10 * 442 := by decide +kernel
theorem fits : limit ≤ 2^256 := by decide +kernel

def below : {x : BitVec 256 // x.toNat < limit} ≃ Fin limit where
  toFun x := ⟨x.1.toNat,x.2⟩
  invFun i := ⟨BitVec.ofNatLT i.val (i.isLt.trans_le fits),i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def unpack : {x : BitVec 256 // x.toNat < limit} ≃ Fin copies × Fields :=
  below.trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (little layout).symm))

def decode (x : BitVec 256) : Option Fields :=
  if h : x.toNat < limit then some (unpack ⟨x,h⟩).2 else none

theorem accept (x : BitVec 256) : (decode x).isSome ↔ x.toNat < limit := by
  unfold decode
  split <;> simp_all

def fiber (c : Fields) : {x : BitVec 256 // decode x = some c} ≃ Fin copies where
  toFun x := (unpack ⟨x.1,(accept x.1).mp (by rw [x.2];rfl)⟩).1
  invFun f := ⟨(unpack.symm (f,c)).1,by
    rw [decode,dif_pos (unpack.symm (f,c)).2]
    change some ((unpack (unpack.symm (f,c))).2) = some c
    rw [Equiv.apply_symm_apply]⟩
  left_inv x := by
    obtain ⟨x,hx⟩ := x
    have hlt := (accept x).mp (by rw [hx];rfl)
    rw [decode,dif_pos hlt] at hx
    have heq := Option.some.inj hx
    apply Subtype.ext
    change (unpack.symm ((unpack ⟨x,hlt⟩).1,c)).val=x
    rw [←heq,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv f := by
    change (unpack (unpack.symm (f,c))).1=f
    rw [Equiv.apply_symm_apply]

theorem exact_fiber (c : Fields) : Nat.card {x : BitVec 256 // decode x=some c}=9562215499481 := by
  rw [Nat.card_congr (fiber c),Nat.card_fin]
  rfl

end ShrincsGolfCandidate.Sparse2928.DigestGate
#print axioms ShrincsGolfCandidate.Sparse2928.DigestGate.exact_fiber
