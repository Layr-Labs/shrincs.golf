import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparseOwner
import Mathlib.Data.Fin.Tuple.Basic
namespace ShrincsGolfCandidate.Sparse2928.DigestGate

def peel : (n base : Nat) → (tail : List Nat) →
    Digits (List.replicate n base ++ tail) ≃ (Fin n → Fin base) × Digits tail
  | 0, _, _ => {
      toFun := fun x => (Fin.elim0,x), invFun := Prod.snd, left_inv := fun _ => rfl
      right_inv := fun ⟨_,_⟩ => Prod.ext (funext fun i => i.elim0) rfl }
  | n+1, d, tail =>
    (Equiv.prodCongr (Equiv.refl _) (peel n d tail)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)) (Equiv.refl _)))

def one (n : Nat) : Digits [n] ≃ Fin n where
  toFun := Prod.fst
  invFun := fun x => (x,())
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Coordinates := Fin (2^36) × (Fin 4 × Nibble) × MiddleBranches × TerminalBranch × (Fin 10 → Fin 1190) × Fin 442

def coordinates : Fields ≃ Coordinates :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (@finProdFinEquiv 4 16).symm
    ((peel 10 16 (8 :: (List.replicate 10 1190 ++ [442]))).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) ((peel 10 1190 [442]).trans (Equiv.prodCongr (Equiv.refl _) (one 442)))))))

def read (x : BitVec 256) := (decode x).map coordinates

def coordinateFiber (c : Coordinates) : {x : BitVec 256 // read x = some c} ≃ Fin copies := by
  apply Equiv.trans _ (fiber (coordinates.symm c))
  apply Equiv.subtypeEquivRight
  intro x
  unfold read
  cases v : decode x with
  | none => simp
  | some y => simp [Equiv.eq_symm_apply]

theorem every_coordinate (c : Coordinates) :
    Nat.card {x : BitVec 256 // read x = some c}=9562215499481 := by
  rw [Nat.card_congr (coordinateFiber c),Nat.card_fin]
  rfl
end ShrincsGolfCandidate.Sparse2928.DigestGate
#print axioms ShrincsGolfCandidate.Sparse2928.DigestGate.every_coordinate
