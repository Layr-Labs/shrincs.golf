import ShrincsGolfCandidate.Caps2833.WireAppend
import ShrincsGolfCandidate.Caps2833.WireLaws

set_option Elab.async false

namespace F5Caps2833.Wire.Limbs
open F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 24000

theorem append_minimal (r : Nat) (pos : 0<r) (xs : List Nat) (canonical : minimal xs) (c : Nat) :
    minimal (appendDigit r xs c) := by
  induction xs generalizing c with
  | nil =>
    by_cases zero : c=0 <;> simp [appendDigit,zero,minimal] <;> omega
  | cons x xs ih =>
    cases xs with
    | nil =>
      change 0<x at canonical
      have positive : 0<x*r+c := by have := Nat.mul_pos canonical pos;omega
      by_cases last : (x*r+c)/B=0
      · simp only [appendDigit,if_pos last,minimal]
        have small : x*r+c<B := (Nat.div_eq_zero_iff.mp last).resolve_left (by decide)
        rwa [Nat.mod_eq_of_lt small]
      · simp only [appendDigit,if_neg last,minimal]
        exact Nat.pos_of_ne_zero last
    | cons y ys =>
      have tail := ih canonical ((x*r+c)/B)
      change minimal ((x*r+c)%B :: appendDigit r (y::ys) ((x*r+c)/B))
      change minimal (appendDigit r (y::ys) ((x*r+c)/B)) at tail
      exact tail

/-- Descending mixed-radix loop. The most significant digit enters the empty bank first. -/
def buildBank (rad dig : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => appendDigit (rad 0) (buildBank (fun i=>rad (i+1)) (fun i=>dig (i+1)) n) (dig 0)

theorem bank_value (rad dig : Nat → Nat) (n : Nat) :
    little (buildBank rad dig n)=pack rad dig n := by
  induction n generalizing rad dig with
  | zero => rfl
  | succ n ih =>
    simp only [buildBank,append_value,ih,pack]
    ring

theorem bank_canonical (rad dig : Nat → Nat) (n : Nat)
    (bounds : ∀j<n, 0<rad j ∧ rad j≤B ∧ dig j<rad j) :
    minimal (buildBank rad dig n) ∧ (∀ x∈buildBank rad dig n,x<B) := by
  induction n generalizing rad dig with
  | zero => simp [buildBank,minimal]
  | succ n ih =>
    have ⟨p,hb,hd⟩:=bounds 0 (by omega)
    have ⟨min,digits⟩:=ih (fun i=>rad (i+1)) (fun i=>dig (i+1)) (fun j hj=>bounds (j+1) (by omega))
    exact ⟨append_minimal _ p _ min _,append_limbs _ hb _ digits _ hd⟩

theorem bank_space (rad dig : Nat → Nat) (n : Nat)
    (bounds : ∀j<n, 0<rad j ∧ rad j≤B ∧ dig j<rad j) (vol : volume rad n≤2^587) :
    (buildBank rad dig n).length≤19 := by
  apply nineteen _ (bank_canonical rad dig n bounds).1
  rw [bank_value]
  exact (pack_bound rad dig (fun j hj=>(bounds j hj).2.2)).trans_le vol

attribute [local irreducible] pack buildBank little volume

theorem block_bank {r : Bool} {m : Material} (h : Valid r m) (g : Fin 4) :
    let b:=buildBank (fun _=>radix) (fun j=>hi m (36*g.val+j)) 36
    little b = block m g ∧ b.length≤19 ∧ minimal b := by
  dsimp only
  have bounds : ∀j<36,0<radix ∧ radix≤B ∧ hi m (36*g.val+j)<radix := by
    intro j hj
    exact ⟨by decide,by decide,hi_bound h _ (by have hg:=g.isLt;omega)⟩
  refine ⟨bank_value _ _ _,bank_space _ _ _ bounds ?_,(bank_canonical _ _ _ bounds).1⟩
  rw [volume_const]
  exact block_volume.trans (Nat.pow_le_pow_right (by decide) (by decide))
#print axioms bank_space
#print axioms block_bank
end F5Caps2833.Wire.Limbs
