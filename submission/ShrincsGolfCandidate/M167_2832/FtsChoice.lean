import ShrincsGolfCandidate.M167_2832.FtsShape
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Few-time choice and sparse De Bruijn owners (`FtsChoice.lean`)

Imported by the heavy tables, so nothing here may mention positions or signing load.
-/

namespace ShrincsGolfCandidate.M167_2832

/-- BGS-CC FTS choice independent of HT position. -/
structure BgsChoice where
  uInit   : Fin BGS_U
  leaves0 : Fin 11 → Fin BGS_U
  leaf11  : Fin 4
  rk0     : Fin BGS_N0
  rkM     : Fin 10 → Fin BGS_NM
  rk11    : Fin BGS_NL
  deriving DecidableEq

def bgsChoiceEquiv :
    BgsChoice ≃ (Fin BGS_U × (Fin 11 → Fin BGS_U) × Fin 4 × Fin BGS_N0 × (Fin 10 → Fin BGS_NM) × Fin BGS_NL) where
  toFun b := (b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BgsChoice := Fintype.ofEquiv _ bgsChoiceEquiv.symm

theorem card_bgsChoice :
    Fintype.card BgsChoice = 2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL := by
  rw [Fintype.card_congr bgsChoiceEquiv]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  unfold BGS_U BGS_N0 BGS_NM BGS_NL
  norm_num

/-- Sparse De Bruijn owner recurrence: `owners[0] = uInit`, `owners[r+1] = ((owners[r] % 16) << 4) | leaves[r]`. -/
def bgsOwnerOf (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) : Nat → Nat
  | 0 => uInit.val
  | r + 1 =>
    if h : r < 11 then
      (bgsOwnerOf uInit leaves0 r % 16) * 16 + (leaves0 ⟨r, h⟩).val
    else 0

theorem bgsOwnerOf_zero (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) :
    bgsOwnerOf uInit leaves0 0 = uInit.val := rfl

theorem bgsOwnerOf_mod16 (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) {r : Nat} (hr : r < 11) :
    bgsOwnerOf uInit leaves0 (r + 1) % 16 = (leaves0 ⟨r, hr⟩).val := by
  unfold bgsOwnerOf
  rw [dif_pos hr]
  have hlt : (leaves0 ⟨r, hr⟩).val < 16 := (leaves0 ⟨r, hr⟩).isLt
  omega

theorem bgsOwnerOf_one (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) :
    bgsOwnerOf uInit leaves0 1 = uInit.val * 16 + (leaves0 ⟨0, by decide⟩).val := by
  change (if h : 0 < 11 then (bgsOwnerOf uInit leaves0 0 % 16) * 16 + (leaves0 ⟨0, h⟩).val else 0) = _
  rw [dif_pos (by decide)]
  have hu : uInit.val < 16 := uInit.isLt
  rw [bgsOwnerOf_zero, Nat.mod_eq_of_lt hu]

theorem bgsOwnerOf_succ_succ (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) {r : Nat} (hr : r < 10) :
    bgsOwnerOf uInit leaves0 (r + 2) =
      (leaves0 ⟨r, by omega⟩).val * 16 + (leaves0 ⟨r + 1, by omega⟩).val := by
  change bgsOwnerOf uInit leaves0 ((r + 1) + 1) = _
  unfold bgsOwnerOf
  rw [dif_pos (by omega), bgsOwnerOf_mod16 uInit leaves0 (by omega)]

theorem bgsOwnerOf_lt_256 (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) (r : Nat) :
    bgsOwnerOf uInit leaves0 r < 256 := by
  cases r with
  | zero => have := uInit.isLt; unfold BGS_U at this; simp [bgsOwnerOf]; omega
  | succ k =>
    unfold bgsOwnerOf
    split
    · rename_i hk
      have h1 : bgsOwnerOf uInit leaves0 k % 16 < 16 := Nat.mod_lt _ (by decide)
      have h2 : (leaves0 ⟨k, hk⟩).val < 16 := (leaves0 ⟨k, hk⟩).isLt
      omega
    · omega

end ShrincsGolfCandidate.M167_2832
