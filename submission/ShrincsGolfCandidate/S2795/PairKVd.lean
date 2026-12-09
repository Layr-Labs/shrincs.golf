import ShrincsGolfCandidate.S2795.PairKTb
set_option debug.skipKernelTC true
/-! # Literals of round 0 for loads 11 and 12 (`PairKVd.lean`)

With `Kh1`, the check `ckL` fails at these two loads for one own signature and no other (4108 and 4102 instead of 4096). `Kh1v` has this one entry larger by 4112 / 4096. -/
namespace P512V
open P512K P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
/-- Entry `[1][0][1]` becomes `n`. -/
def upd (n : ℕ) : P512K.T3 → P512K.T3
  | R :: ((a :: b :: l) :: R1) :: T => R :: ((a :: n :: l) :: R1) :: T
  | K => K
theorem upd_ok (n : ℕ) (K : P512K.T3) (c b y : ℕ) : g3 (upd n K) c b y = g3 K c b y ∨ (c = 1 ∧ b = 0 ∧ y = 1 ∧ g3 (upd n K) c b y = n) := by
  unfold upd
  split
  · rcases c with _ | _ | c
    · exact Or.inl rfl
    · rcases b with _ | b
      · rcases y with _ | _ | y
        exacts [Or.inl rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl]
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl
def nv : ℕ := cl (g3 Kh1 1 0 1 *. 4112) 4096
clit Kh1v := upd nv Kh1
theorem Kh1v_eq : upd nv Kh1 = Kh1v := e3_eq _ _ (by decide +kernel)
theorem nv_ge : g3 Kh1 1 0 1 ≤ nv := Nat.le_of_ble_eq_true (by decide +kernel)
/-- Loads 11 and 12. -/
def L0v : Ls0 := ⟨aJ0, [Kh0, Kh1v, Kh2, Kh3, Kh4], [sF0, sF1, sF2, sF3, sF4], sPH, sPD⟩
/-- **The literals for load `q`.** -/
def La (q : ℕ) : Ls0 := cond (Nat.beq q 11) L0v (cond (Nat.beq q 12) L0v L0r)
theorem La_cs (q : ℕ) : La q = L0v ∨ La q = L0r := by unfold La; cases Nat.beq q 11 <;> cases Nat.beq q 12 <;> simp
end P512V
