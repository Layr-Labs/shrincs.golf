-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairTSSnd
import ShrincsGolfCandidate.S2795.PairTSCf
/-! The program of one owner load computes `4 ZT 0 + 2 ZT 1 + ZT 2` (`TVal.lean`). -/
namespace P512S
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset P512L P512T PD0
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)

theorem nG_eq (t : ℕ × ℕ × ℕ) : nG t = ((get 0 (gr t) 1 : ℕ) : ℤ) - ((get 0 (gr t) 2 : ℕ) : ℤ) := by
  obtain ⟨x, y, z⟩ := t
  change _ = ((Nat.sub (dP TT x y z) (dN TT x y z) : ℕ) : ℤ) - ((Nat.sub (dN TT x y z) (dP TT x y z) : ℕ) : ℤ)
  have e1 : nG (x, y, z) = (dP TT x y z : ℤ) - dN TT x y z := by
    unfold dP dN nG nu
    simp only [gT_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  rw [e1, Nat.sub_eq, Nat.sub_eq]; omega

/-- Own signatures for the open levels `S`, `T`. -/
noncomputable def OO (d a S T : ℕ) (Y V : ℤ) : ℤ := ∑ t ∈ Gd, ∑ u ∈ Gd, if gq t = S ∧ gq u = T then nG t * nG u * UU d (vc t) (vc u) Y V ^ a else 0

noncomputable def PL (i : ℕ) : List (List (List ℕ)) := tab 8 fun S => gl i S

theorem ot_eq (Y V a : ℕ) {d k : ℕ} (hd : d < 3) (hk : k < 64) :
    ((get 0 (get [] (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) d) k : ℕ) : ℤ) - ((get 0 (get [] (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) d) k : ℕ) : ℤ) =
      OO d a (k / 8) (k % 8) Y V := by
  have h1 : k / 8 < 8 := by omega
  have h2 : k % 8 < 8 := by omega
  have g : ∀ i S, S < 8 → get [] (PL i) S = gl i S := fun i S h => get_tab _ _ h
  have e : ∀ i j P' N', get 0 (get [] (ot Y V a i j (PL 1) (PL 2) P' N') d) k =
      P512T.sp d Y V a 1 i (get [] (PL 1) (k / 8)) (get [] P' (k % 8)) + P512T.sp d Y V a 2 j (get [] (PL 2) (k / 8)) (get [] N' (k % 8)) := fun i j P' N' => by
    unfold ot
    rw [get_tab _ _ hd, get_tab _ _ hk]; rfl
  rw [e, e, g 1 _ h1, g 2 _ h1, g 1 _ h2, g 2 _ h2, Nat.cast_add, Nat.cast_add, sp_eq, sp_eq, sp_eq, sp_eq]
  unfold OO
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  rw [ug_eq Y V hd ht hu, nG_eq, nG_eq]
  split_ifs
  · ring
  · ring

theorem bs4_eq (Y V b : ℕ) {h : ℕ} (hh : h < 28) : ((bs4 Y V h : ℕ) : ℤ) ^ b = bF b Y V (h / 7) (h % 7) := by
  unfold bF
  congr 1
  have h6 : h % 7 ≤ 6 := by omega
  have e : bs4 Y V h = get 0 [1, 0, 1, 0] (h / 7) * Y + get 0 [1, 1, 0, 0] (h / 7) * V + (6 - h % 7) := rfl
  rw [e]
  have h4 : h / 7 < 4 := by omega
  generalize h / 7 = i at h4
  generalize h % 7 = j at h6
  push_cast [Nat.cast_sub h6]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [get_eq] <;> ring

theorem sum28 (f : ℕ → ℕ → ℤ) : ∑ h ∈ range 28, f (h / 7) (h % 7) = ∑ i ∈ range 4, ∑ j ∈ range 7, f i j := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- Coefficient of the program. -/
def cfN (d k h : ℕ) : ℤ := (((CFP.getD d []).getD k []).getD h 0 : ℤ) - (((CFN.getD d []).getD k []).getD h 0 : ℤ)

theorem ob_eq (O O' : List (List ℕ)) {h : ℕ} (hh : h < 28) : ((get 0 (ob CFP CFN O O') h : ℕ) : ℤ) - ((get 0 (ob CFP CFN O' O) h : ℕ) : ℤ) =
    ∑ d ∈ range 3, ((get 0 [4, 2, 1] d : ℕ) : ℤ) * ∑ k ∈ range 64, cfN d k h * (((get 0 (get [] O d) k : ℕ) : ℤ) - ((get 0 (get [] O' d) k : ℕ) : ℤ)) := by
  unfold ob
  rw [get_tab _ _ hh, get_tab _ _ hh, adR, adR, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul, ← mul_sub, adR, adR, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold cfN
  simp only [get_eq, Nat.add_eq, Nat.mul_eq]
  push_cast; ring

theorem OO_sum (d a b : ℕ) (Y V : ℤ) : ∑ k ∈ range 64, OO d a (k / 8) (k % 8) Y V * FF d (Sb (k / 8)) (Sb (k % 8)) b Y V = ZT d a b Y V := by
  unfold OO ZT
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨t1, t2⟩ := fc_eq t.1 t.2.1 t.2.2
  obtain ⟨u1, u2⟩ := fc_eq u.1 u.2.1 u.2.2
  have e1 : gq t < 8 := t1
  have e2 : gq u < 8 := u1
  have e3 : Sb (gq t) = fG t := t2
  have e4 : Sb (gq u) = fG u := u2
  rw [sum_eq_single (8 * gq t + gq u)]
  · rw [show (8 * gq t + gq u) / 8 = gq t by omega, show (8 * gq t + gq u) % 8 = gq u by omega, if_pos ⟨rfl, rfl⟩, e3, e4]; ring
  · intro k _ hk
    rw [if_neg fun h => hk (by omega), zero_mul]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- The packed outcomes for owner load `a`. -/
noncomputable def zTs (Y V a b : ℕ) : ℕ :=
  Nat.sub (zb Y V b (ob CFP CFN (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1))))
    (zb Y V b (ob CFP CFN (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2))))

theorem zTs_eq (Y V a b : ℕ) {N : ℕ} (hN : (N : ℤ) = 4 * ZT 0 a b Y V + 2 * ZT 1 a b Y V + ZT 2 a b Y V) : zTs Y V a b = N := by
  have z : ∀ A B : List ℕ, ((zb Y V b A : ℕ) : ℤ) - (zb Y V b B : ℕ) = ∑ h ∈ range 28, (((get 0 A h : ℕ) : ℤ) - ((get 0 B h : ℕ) : ℤ)) * bF b Y V (h / 7) (h % 7) := fun A B => by
    unfold zb
    rw [adR, adR, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun h hh => ?_
    rw [← bs4_eq Y V b (mem_range.mp hh), Nat.mul_eq, Nat.mul_eq, Nat.pow_eq]; push_cast; ring
  have key : ((zb Y V b (ob CFP CFN (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1))) : ℕ) : ℤ) -
      (zb Y V b (ob CFP CFN (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2))) : ℕ) = N := by
    rw [z, sum_congr rfl fun h hh => by rw [ob_eq _ _ (mem_range.mp hh), sum_mul], sum_comm, hN]
    have one : ∀ d < 3, ∑ h ∈ range 28, ((get 0 [4, 2, 1] d : ℕ) : ℤ) * (∑ k ∈ range 64, cfN d k h *
        (((get 0 (get [] (ot Y V a 1 2 (PL 1) (PL 2) (PL 1) (PL 2)) d) k : ℕ) : ℤ) - ((get 0 (get [] (ot Y V a 2 1 (PL 1) (PL 2) (PL 2) (PL 1)) d) k : ℕ) : ℤ))) *
          bF b Y V (h / 7) (h % 7) = ((get 0 [4, 2, 1] d : ℕ) : ℤ) * ZT d a b Y V := fun d hd => by
      rw [← OO_sum, mul_sum]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ot_eq Y V a hd hk]
      unfold FF
      rw [← sum28 fun i j => cF d (Sb (k / 8)) (Sb (k % 8)) i j * bF b Y V i j, mul_sum, mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [cF_chk d hd k hk h (mem_range.mp hh)]
      unfold cfN; ring
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, one 0 (by omega), one 1 (by omega), one 2 (by omega)]
    simp [get_eq]
  unfold zTs
  rw [Nat.sub_eq]
  omega
end P512S
