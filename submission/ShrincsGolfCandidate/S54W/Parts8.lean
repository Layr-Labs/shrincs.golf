-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Scalar7
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512
namespace Pair54.Window
open Clip
noncomputable section

def sumRoutes (f : Nat → ℚ) := f 0 + f 1 + f 2
def mass (x : List Table) (w : Table) (i j : Nat) :=
  fixedNum i * dot (w.getD i []) (x.getD i []) j
def charge (x : List Table) (w : Table) (i j bits : Nat) : ℚ :=
  (mass x w i j : ℚ) / fixedDen / 2^bits

theorem charge_eq (x : List Table) (w : Table) (i j bits : Nat) :
    charge x w i j bits =
    ((((w.getD i []).zip (x.getD i [])).map fun z =>
      ((fixedNum i : ℚ) * z.1 / fixedDen) * Loss.units bits (z.2.getD j 0))).sum := by
  unfold charge mass dot Loss.units
  generalize ((w.getD i []).zip (x.getD i [])) = pairs
  induction pairs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, Nat.cast_add, add_div, add_div, ih,
        List.map_cons, List.sum_cons, Nat.cast_mul, Nat.cast_mul]
    ring

def jump (i : Nat) : ℚ := (jumpNum i : ℚ)/jumpDen

def weighted (x : List Table) (w : Table) (rate d h l p : ℚ) : Prop :=
  ∃ k : Nat → Nat,
    (∀ i, rounds 1 (64 * jump i * rate / d) (k i)) ∧
    h = sumRoutes (fun i => charge x w i 0 140) ∧
    l = sumRoutes (fun i => k i * charge x w i 1 165 / 256) ∧
    p = sumRoutes (fun i => jump i * charge x w i 2 320)

theorem weighted_of_parts {s r d h l p : Nat} {x : List Table} {w : Table}
    (hs : 0 < s) (hd : 0 < d) (ok : parts s r d x w h l p = true) :
    weighted x w (scaled s r) (scaled s d) (scaled s h) (scaled s l) (scaled s p) := by
  let k := fun i => up (64 * jumpNum i * r) (jumpDen * d)
  have S : (0 : ℚ) < s := by exact_mod_cast hs
  have D : (0 : ℚ) < d := by exact_mod_cast hd
  have J : (0 : ℚ) < jumpDen := by exact_mod_cast (show 0 < jumpDen by decide)
  have F : (0 : ℚ) < fixedDen := by exact_mod_cast (show 0 < fixedDen by decide)
  simp only [parts, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hh,hl⟩,hp⟩ := ok
  refine ⟨k, fun i => ?_, ?_, ?_, ?_⟩
  · have eq : 64 * jump i * scaled s r / scaled s d =
        (↑(64 * jumpNum i * r : Nat) : ℚ) / ↑(jumpDen * d) := by
      unfold scaled jump
      push_cast
      field_simp
    rw [eq]
    refine ⟨k i, by simp, ?_⟩
    rw [Nat.cast_one, mul_one]
    exact up_bounds _ _ (Nat.mul_pos (by decide) hd)
  · have e : (h : ℚ)*fixedDen*2^140 = s * ((mass x w 0 0 : ℚ) + mass x w 1 0 + mass x w 2 0) := by
      exact_mod_cast hh
    unfold scaled sumRoutes charge
    field_simp
    linarith only [e]
  · have e : (l : ℚ)*fixedDen*2^165*256 = s * ((k 0 : ℚ)*mass x w 0 1 +
        (k 1 : ℚ)*mass x w 1 1 + (k 2 : ℚ)*mass x w 2 1) := by
      exact_mod_cast hl
    unfold scaled sumRoutes charge
    field_simp
    linarith only [e]
  · have e : (p : ℚ)*fixedDen*2^320*jumpDen = s * ((jumpNum 0 : ℚ)*mass x w 0 2 +
        (jumpNum 1 : ℚ)*mass x w 1 2 + (jumpNum 2 : ℚ)*mass x w 2 2) := by
      exact_mod_cast hp
    unfold scaled sumRoutes charge jump
    field_simp
    linarith only [e]
end
end Pair54.Window
