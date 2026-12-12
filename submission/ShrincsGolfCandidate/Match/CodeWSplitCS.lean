import ShrincsGolfCandidate.Match.CodeWTP
import ShrincsGolfCandidate.Match.CodeWPathFracTab
import ShrincsGolfCandidate.Match.CodeWP28aj
import ShrincsGolfCandidate.Match.CodeWP28bk
import ShrincsGolfCandidate.Match.CodeWP17b
import ShrincsGolfCandidate.Match.CodeWP19b
import ShrincsGolfCandidate.Match.CodeWP21b
import ShrincsGolfCandidate.Match.CodeWP22b
import ShrincsGolfCandidate.Match.CodeWP23b
import ShrincsGolfCandidate.Match.CodeWP24b
import ShrincsGolfCandidate.Match.CodeWP25b
import ShrincsGolfCandidate.Match.CodeWP26b4
import ShrincsGolfCandidate.Match.CodeWP27b4
import ShrincsGolfCandidate.Match.CodeWP28b5

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option Elab.async false

/-!
# Round-0/1 `same2M` Cauchy-Schwarz (`CS_sE` with `beta0`-separation) (`CodeWSplitCS.lean`)
-/
namespace PWCS
section Part3A
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  Th1 S1 X1 X1_nn X2_nn sumv sumv_eq force4 force4_eq chT midW run1 OP12 ON12 ot1 nth_rl)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

def W_E : ℕ := 400
def beta0L : List ℕ := [1024, 1126, 1239, 1363, 1499, 1649, 1814, 1995, 2195, 2414, 2656, 2921, 3214, 3535, 3889, 4278]
noncomputable def beta0Val (d : ℕ) : ℕ := nth 1024 beta0L d

noncomputable def newtonFin (n x : ℕ) : ℕ :=
  force x fun x =>
  force (if Nat.ble n (Nat.mul x x) then x else Nat.add x 1) fun y =>
  if Nat.ble n (Nat.mul y y) then y else n

theorem le_newtonFin_sq (n x : ℕ) : n ≤ newtonFin n x * newtonFin n x := by
  unfold newtonFin
  rw [force_eq, force_eq]
  by_cases h1 : Nat.ble n (Nat.mul x x) = true
  · simp only [h1, ↓reduceIte]; exact Nat.le_of_ble_eq_true h1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : Nat.ble n (Nat.mul (Nat.add x 1) (Nat.add x 1)) = true
    · simp only [h2, ↓reduceIte]; exact Nat.le_of_ble_eq_true h2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_mul_self n

noncomputable def nStep (n x : ℕ) : ℕ :=
  force x fun x => if Nat.beq x 0 then 1 else Nat.div (Nat.add x (Nat.div n x)) 2

noncomputable def initSq (n : ℕ) : ℕ :=
  force (if Nat.ble (Nat.shiftLeft 1 96) n then 96 else 0) fun s1 =>
  force (Nat.add s1 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s1 48)) n then 48 else 0)) fun s2 =>
  force (Nat.add s2 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s2 24)) n then 24 else 0)) fun s3 =>
  force (Nat.add s3 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s3 12)) n then 12 else 0)) fun s4 =>
  force (Nat.add s4 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s4 6)) n then 6 else 0)) fun s5 =>
  force (Nat.add s5 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s5 3)) n then 3 else 0)) fun s6 =>
  let s7 := Nat.add s6 (if Nat.ble (Nat.shiftLeft 1 (Nat.add s6 1)) n then 1 else 0)
  Nat.shiftLeft 1 (Nat.add (Nat.div s7 2) 1)

noncomputable def newton (n : ℕ) : ℕ :=
  force n fun n =>
  if Nat.beq n 0 then 0 else
  newtonFin n (nStep n (nStep n (nStep n (nStep n (nStep n (nStep n (initSq n)))))))

theorem le_newton_sq (n : ℕ) : n ≤ newton n * newton n := by
  unfold newton
  rw [force_eq]
  by_cases h0 : Nat.beq n 0 = true
  · simp only [h0, ↓reduceIte]; rw [Nat.eq_of_beq_eq_true h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact le_newtonFin_sq n _

def wN (k u : ℕ) : ℕ :=
  if k = 0 then wVal D_FRAC T0_0 BS0 u else wVal D_FRAC T0_1 BS1 u

def wQ (k u : ℕ) : ℚ := (wN k u : ℚ) / 64

theorem wN_clamp (k u : ℕ) : wN k u = wN k (min u 50) := by
  unfold wN wVal T0_0 T0_1 D_FRAC
  by_cases hk : k = 0 <;> simp only [hk, if_true, if_false]
  · by_cases hu : u < 50
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]; simp [show ¬ u < 42 by omega, hu]
  · by_cases hu : u < 50
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]; simp [show ¬ u < 40 by omega, hu]

theorem wN_le64 (k u : ℕ) : wN k u ≤ 64 := by
  rw [wN_clamp]
  have h : ∀ k : Fin 2, ∀ u : Fin 51, wN k.val u.val ≤ 64 := by decide +kernel
  by_cases hk : k = 0
  · subst hk; exact h ⟨0, by omega⟩ ⟨min u 50, by omega⟩
  · have : wN k (min u 50) = wN 1 (min u 50) := by unfold wN; simp [hk]
    rw [this]; exact h ⟨1, by omega⟩ ⟨min u 50, by omega⟩

theorem wN_zero_lt25 (k : ℕ) {u : ℕ} (hu : u < 40) : wN k u = 0 := by
  unfold wN wVal T0_0 T0_1 D_FRAC
  split_ifs <;> omega

/-- Pure-`ℚ` Cauchy-Schwarz inequality for uniform means. -/
theorem umean_mul_le_of_sq_le {A : Type} [Fintype A] [Nonempty A] (f g : A → ℚ) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : umean A (fun x => f x ^ 2) ≤ a ^ 2) (hg : umean A (fun x => g x ^ 2) ≤ b ^ 2) :
    umean A (fun x => f x * g x) ≤ a * b := by
  have hcard : (0 : ℚ) < (Fintype.card A : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hzero : ∀ (h : A → ℚ), umean A (fun x => h x ^ 2) ≤ 0 → ∀ x, h x = 0 := fun h hh x => by
    unfold umean at hh
    rw [div_le_iff₀ hcard, zero_mul] at hh
    have hsq : h x ^ 2 ≤ 0 := (single_le_sum (fun y _ => sq_nonneg (h y)) (mem_univ x)).trans hh
    have hsq0 : h x ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_pow two_ne_zero, zero_mul] at hf ⊢
    have hf0 := hzero f hf
    rw [umean_congr (fun x => by rw [hf0 x, zero_mul]), umean_const]
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [zero_pow two_ne_zero, mul_zero] at hg ⊢
      have hg0 := hzero g hg
      rw [umean_congr (fun x => by rw [hg0 x, mul_zero]), umean_const]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpt : ∀ x, f x * g x ≤ b / (2 * a) * f x ^ 2 + a / (2 * b) * g x ^ 2 := fun x => by
        have h1 : 0 ≤ (b * f x - a * g x) ^ 2 / (2 * a * b) := div_nonneg (sq_nonneg _) (by positivity)
        have h2 : b / (2 * a) * f x ^ 2 + a / (2 * b) * g x ^ 2 - f x * g x =
            (b * f x - a * g x) ^ 2 / (2 * a * b) := by field_simp; ring
        linarith
      refine (umean_mono hpt).trans ?_
      rw [umean_add, umean_mul_left, umean_mul_left]
      have h1 := mul_le_mul_of_nonneg_left hf (show 0 ≤ b / (2 * a) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ a / (2 * b) by positivity)
      have h3 : b / (2 * a) * a ^ 2 + a / (2 * b) * b ^ 2 = a * b := by field_simp; ring
      linarith

/-- Product of two packed polynomials (`pack W m f * pack W n g`). -/
theorem pack_mul_pack (W m n : ℕ) (f g : ℕ → ℕ) :
    pack W m f * pack W n g =
      pack W (m + n) (fun s => ∑ e ∈ range m, f e * if e ≤ s ∧ s - e < n then g (s - e) else 0) := by
  unfold pack
  rw [sum_mul]
  simp_rw [mul_sum]
  symm
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hem : e < m := mem_range.mp he
  rw [← sum_filter_add_sum_filter_not (range (m + n)) (fun s => e ≤ s ∧ s - e < n)]
  rw [add_eq_left.mpr (sum_eq_zero fun s hs => by rw [if_neg (mem_filter.mp hs).2]; simp)]
  symm
  refine sum_nbij' (fun t => e + t) (fun s => s - e) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_filter, mem_range] at ht ⊢; omega
  · intro s hs; simp only [mem_filter, mem_range] at hs ⊢; omega
  · intro t _; omega
  · intro s hs; simp only [mem_filter] at hs; omega
  · intro t ht
    have htn : t < n := mem_range.mp ht
    rw [if_pos (by omega), show e + t - e = t by omega, pow_add]
    ring

/-- Unpack bottom `n` slots of width `W` from `z`. -/
noncomputable def unpackW (W mask : ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih cur => force cur fun cur => Nat.land cur mask :: ih (Nat.shiftRight cur W)) n

private theorem land_mask (a n : ℕ) : Nat.land a (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n
private theorem shr_eq (a n : ℕ) : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n
private theorem shl_eq (a n : ℕ) : Nat.shiftLeft a n = a * 2 ^ n := Nat.shiftLeft_eq a n

theorem unpackW_eq (W : ℕ) : ∀ (n cur : ℕ),
    unpackW W (2 ^ W - 1) n cur = rl n (fun i => slot W cur i)
  | 0, _ => rfl
  | n + 1, cur => by
    change force cur (fun cur => Nat.land cur (2 ^ W - 1) :: unpackW W (2 ^ W - 1) n (Nat.shiftRight cur W)) = _
    rw [force_eq, unpackW_eq W n, rl_succ]
    congr 1
    · rw [land_mask]; unfold slot; simp
    · refine rl_congr rfl fun i _ => ?_
      unfold slot
      rw [shr_eq, Nat.div_div_eq_div_mul, ← pow_succ']

noncomputable def packL (W : ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih W))

theorem packL_rl (W : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ),
    packL W (rl n f) = pack W n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [rl_succ, pack_succ]
    change f 0 + Nat.shiftLeft (packL W (rl n (fun i => f (i + 1)))) W = _
    rw [packL_rl W n, shl_eq, mul_comm]

noncomputable def wPoly (k : ℕ) : ℕ :=
  sumv 41 fun t => let w := wN k (min (Nat.add 25 t) 50); Nat.shiftLeft (Nat.mul w w) (Nat.mul 313 t)

theorem wPoly_eq (k : ℕ) : wPoly k = pack 313 41 (fun t => wN k (min (25 + t) 50) ^ 2) := by
  unfold wPoly pack
  rw [sumv_eq]
  refine sum_congr rfl fun t _ => ?_
  change Nat.shiftLeft (wN k (min (25 + t) 50) * wN k (min (25 + t) 50)) (313 * t) =
    wN k (min (25 + t) 50) ^ 2 * (2 ^ 313) ^ t
  rw [shl_eq, pow_mul, sq]

noncomputable def maxDiv (mask313 : ℕ) : List ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun bb _ ih cur acc =>
      force cur fun cur => force acc fun acc =>
      let f := Nat.land cur mask313
      force (Nat.div (Nat.add (Nat.shiftLeft f 21) (Nat.sub bb 1)) bb) fun qv =>
      ih (Nat.shiftRight cur 313) (if Nat.ble acc qv then qv else acc))

theorem maxDiv_cons (mask bb : ℕ) (l : List ℕ) (cur acc : ℕ) :
    maxDiv mask (bb :: l) cur acc =
      let qv := (Nat.land cur mask * 2 ^ 21 + (bb - 1)) / bb
      maxDiv mask l (Nat.shiftRight cur 313) (if Nat.ble acc qv then qv else acc) := by
  have h1 : maxDiv mask (bb :: l) cur acc =
      force cur fun cur => force acc fun acc =>
      let f := Nat.land cur mask
      force (Nat.div (Nat.add (Nat.shiftLeft f 21) (Nat.sub bb 1)) bb) fun qv =>
      maxDiv mask l (Nat.shiftRight cur 313) (if Nat.ble acc qv then qv else acc) := rfl
  rw [h1, force_eq, force_eq, force_eq]
  simp only [shl_eq]; rfl

theorem maxDiv_ge_acc (mask : ℕ) : ∀ (l : List ℕ) (cur acc : ℕ), acc ≤ maxDiv mask l cur acc
  | [], _, _ => le_rfl
  | bb :: l, cur, acc => by
    rw [maxDiv_cons]
    refine le_trans ?_ (maxDiv_ge_acc mask l _ _)
    set qv := (Nat.land cur mask * 2 ^ 21 + (bb - 1)) / bb
    by_cases h : Nat.ble acc qv = true
    · rw [if_pos h]; exact Nat.le_of_ble_eq_true h
    · rw [if_neg h]

theorem maxDiv_ge_at : ∀ (l : List ℕ) (cur acc i : ℕ), i < l.length →
    let bb := nth 1048576 l i
    let f := slot 313 cur i
    (f * 2 ^ 21 + (bb - 1)) / bb ≤ maxDiv (2 ^ 313 - 1) l cur acc
  | [], _, _, _, hi => by simp at hi
  | bb :: l, cur, acc, 0, _ => by
    change (slot 313 cur 0 * 2 ^ 21 + (bb - 1)) / bb ≤ _
    rw [maxDiv_cons]
    have hf : Nat.land cur (2 ^ 313 - 1) = slot 313 cur 0 := by rw [land_mask]; unfold slot; simp
    rw [hf]
    refine le_trans ?_ (maxDiv_ge_acc (2 ^ 313 - 1) l _ _)
    set qv := (slot 313 cur 0 * 2 ^ 21 + (bb - 1)) / bb
    by_cases h : Nat.ble acc qv = true
    · rw [if_pos h]
    · rw [if_neg h]; have := mt Nat.ble_eq.mpr h; omega
  | bb :: l, cur, acc, i + 1, hi => by
    have hi' : i < l.length := by simp at hi; omega
    rw [maxDiv_cons]
    have ih := maxDiv_ge_at l (Nat.shiftRight cur 313)
      (if Nat.ble acc ((Nat.land cur (2 ^ 313 - 1) * 2 ^ 21 + (bb - 1)) / bb)
       then (Nat.land cur (2 ^ 313 - 1) * 2 ^ 21 + (bb - 1)) / bb else acc) i hi'
    refine le_trans (le_of_eq ?_) ih
    have hs : slot 313 (Nat.shiftRight cur 313) i = slot 313 cur (i + 1) := by
      unfold slot; rw [shr_eq, Nat.div_div_eq_div_mul, ← pow_succ']
    dsimp only at ih ⊢; rw [hs]; rfl

def beta0SqL : List ℕ := beta0L.map fun b => b * b

noncomputable def alpha0Cell (wP : ℕ) (bSq : List ℕ) (mask313 mask26 z : ℕ) : ℕ :=
  force (Nat.shiftRight (Nat.mul (Nat.land z mask26) wP) 7825) fun prod =>
  newton (maxDiv mask313 bSq prod 0)

theorem alpha0Cell_spec {k : ℕ} {U : ℕ → ℕ} (hM : ∑ i ∈ range 51, U i ≤ 2 * P512S.mN 51 165 12 + 51)
    {d0 : ℕ} (hd0 : d0 < 16) :
    (∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j)) * 2 ^ 21 ≤
      (alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (pkD 313 51 U) * beta0Val d0) ^ 2 := by
  have hm1 : 2 ^ (4 * 28 + 33) * (2 * P512S.mN 51 165 12 + 51) + 2 ^ (4 * 28 + 32) < 2 ^ 313 := okB.m1
  have h1le : 1 ≤ 2 ^ (4 * 28 + 33) := Nat.one_le_two_pow
  have h64le : 64 ^ 2 ≤ 2 ^ (4 * 28 + 33) := by
    have : 64 ^ 2 = 2 ^ 12 := by decide
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hMlt : (2 * P512S.mN 51 165 12 + 51) * 64 ^ 2 < 2 ^ 313 := by
    have hmul : 64 ^ 2 * (2 * P512S.mN 51 165 12 + 51) ≤ 2 ^ (4 * 28 + 33) * (2 * P512S.mN 51 165 12 + 51) :=
      Nat.mul_le_mul_right _ h64le
    calc (2 * P512S.mN 51 165 12 + 51) * 64 ^ 2 = 64 ^ 2 * (2 * P512S.mN 51 165 12 + 51) := Nat.mul_comm _ _
      _ ≤ 2 ^ (4 * 28 + 33) * (2 * P512S.mN 51 165 12 + 51) := hmul
      _ < 2 ^ 313 := lt_of_le_of_lt (Nat.le_add_right _ _) hm1
  have hU_lt : ∀ j < 51, U (50 - j) < 2 ^ 313 := fun j hj => by
    have h1 : U (50 - j) ≤ ∑ i ∈ range 51, U i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have h2 : ∑ i ∈ range 51, U i ≤ (2 * P512S.mN 51 165 12 + 51) * 64 ^ 2 :=
      hM.trans (Nat.le_mul_of_pos_right _ (by decide))
    exact lt_of_le_of_lt (h1.trans h2) hMlt
  have hland : Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) = pack 313 26 (fun j => U (50 - j)) := by
    rw [land_mask, show (8138 : ℕ) = 313 * 26 by decide, pow_mul]
    unfold pkD
    exact pack_mod (W := 313) (a := 26) 25 (fun j hj => hU_lt j (by omega))
  set F : ℕ → ℕ := fun s => ∑ j ∈ range 26, U (50 - j) * if j ≤ s ∧ s - j < 41 then wN k (min (25 + (s - j)) 50) ^ 2 else 0
  have hprod : Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k = pack 313 67 F := by
    rw [hland, wPoly_eq, pack_mul_pack 313 26 41]
  have hF_lt : ∀ s < 67, F s < 2 ^ 313 := fun s _ => by
    have hle : F s ≤ (∑ j ∈ range 26, U (50 - j)) * 64 ^ 2 := by
      unfold F; rw [sum_mul]
      refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
      split_ifs
      · exact Nat.pow_le_pow_left (wN_le64 k _) 2
      · exact Nat.zero_le _
    have hsum : ∑ j ∈ range 26, U (50 - j) ≤ ∑ i ∈ range 51, U i := by
      have h1 : ∑ j ∈ range 26, U (50 - j) ≤ ∑ j ∈ range 51, U (50 - j) :=
        sum_le_sum_of_subset (Finset.range_subset.mpr (by decide))
      refine h1.trans (le_of_eq ?_)
      have href := sum_range_reflect U 51
      exact href.trans rfl
    exact lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_right _ (hsum.trans hM))) hMlt
  have hshift : Nat.shiftRight (Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k) 7825 =
      pack 313 42 (fun d => F (25 + d)) := by
    rw [hprod, shr_eq, show (7825 : ℕ) = 313 * 25 by decide, pow_mul]
    exact pack_div (W := 313) (a := 25) 42 (fun s hs => hF_lt s (by omega))
  have hslot : slot 313 (Nat.shiftRight (Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k) 7825) d0 =
      ∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j) := by
    have hd42 : d0 < 42 := lt_trans hd0 (by decide)
    rw [hshift, slot_pack (fun d hd => hF_lt (25 + d) (Nat.add_lt_add_left hd 25)) hd42]
    unfold F
    refine sum_congr rfl fun j hj => ?_
    have hj26 : j < 26 := mem_range.mp hj
    have h1 : j ≤ 25 + d0 ∧ 25 + d0 - j < 41 := ⟨Nat.le_trans (Nat.le_of_lt_succ hj26) (Nat.le_add_right 25 d0), by omega⟩
    rw [if_pos h1, show 25 + (25 + d0 - j) = d0 + (50 - j) by omega, mul_comm]
  have hbb : nth 1048576 beta0SqL d0 = beta0Val d0 ^ 2 := by
    have : ∀ d : Fin 16, nth 1048576 beta0SqL d.val = beta0Val d.val ^ 2 := by decide +kernel
    exact this ⟨d0, hd0⟩
  have hbb_pos : 0 < beta0Val d0 ^ 2 := by
    have : ∀ d : Fin 16, 0 < beta0Val d.val ^ 2 := by decide +kernel
    exact this ⟨d0, hd0⟩
  have hmd := maxDiv_ge_at beta0SqL (Nat.shiftRight (Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k) 7825) 0 d0 (by simp [beta0SqL, beta0L]; omega)
  dsimp only at hmd
  rw [hslot, hbb] at hmd
  have halpha : alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (pkD 313 51 U) =
      newton (maxDiv (2 ^ 313 - 1) beta0SqL (Nat.shiftRight (Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k) 7825) 0) := by
    unfold alpha0Cell; rw [force_eq]; rfl
  rw [halpha]
  have hnew := le_newton_sq (maxDiv (2 ^ 313 - 1) beta0SqL (Nat.shiftRight (Nat.land (pkD 313 51 U) (2 ^ 8138 - 1) * wPoly k) 7825) 0)
  have hceil : (∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j)) * 2 ^ 21 ≤
      ((∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j)) * 2 ^ 21 + (beta0Val d0 ^ 2 - 1)) / beta0Val d0 ^ 2 * beta0Val d0 ^ 2 := by
    have := Nat.lt_div_mul_add (a := (∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j)) * 2 ^ 21 + (beta0Val d0 ^ 2 - 1)) hbb_pos
    omega
  calc (∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U (50 - j)) * 2 ^ 21
      ≤ _ * beta0Val d0 ^ 2 := hceil
    _ ≤ maxDiv (2 ^ 313 - 1) beta0SqL _ 0 * beta0Val d0 ^ 2 := Nat.mul_le_mul_right _ hmd
    _ ≤ (newton _ * newton _) * beta0Val d0 ^ 2 := Nat.mul_le_mul_right _ hnew
    _ = (newton _ * beta0Val d0) ^ 2 := by ring

end Part3A

section Part3B
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT midW run1 OP12 ON12 ot1 nth_rl)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

noncomputable def pathVal1 {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (k : ℕ) (p1 : I → ℕ) (t1 : ℕ)
    (d0 : ℕ) (l1 : L16) (π : P512S.Pth n) (θ : Th1 I n) (sig : I → PWL.SigL) : ℚ :=
  wQ k (d0 + S1 ls scQ p1 t1 l1 π θ) *
    shr dg1 p1 t1 l1 (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) *
    PWS.pre n (fun i => nxO (p1 i) (θ.1 i).1) (nxO t1 l1) π θ.2 *
    PWL.cL (fun i => PWF.endO n (nxO (p1 i) (θ.1 i).1) (θ.2 i)) (PWF.endP n (nxO t1 l1) π) sig

theorem fr4_empty {Om : Type} [Fintype Om] [Nonempty Om] (dg : Om → Fin 4 → ℕ) {Z : Type} [IsEmpty Z]
    (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) :
    fr4 dg M l r v = 0 := by
  unfold fr4
  refine (umean_congr fun _ => if_neg ?_).trans (umean_const _ 0)
  intro h
  rcases h.2 with ⟨x, _⟩ | ⟨i, _⟩
  · exact IsEmpty.false x
  · exact IsEmpty.false i

theorem pathVal1_zero_of_s0 {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (k : ℕ) (p1 : I → ℕ) (t1 : ℕ)
    (hs0 : (cm 32 p1 t1).card = 0) (d0 : ℕ) (l1 : L16) (π : P512S.Pth n) (θ : Th1 I n) (sig : I → PWL.SigL) :
    pathVal1 k p1 t1 d0 l1 π θ sig = 0 := by
  unfold pathVal1 shr
  have : IsEmpty (cm 32 p1 t1) := ⟨fun x => by
    have : (cm 32 p1 t1).Nonempty := ⟨x.val, x.2⟩
    have := Finset.card_pos.mpr this; omega⟩
  rw [fr4_empty dg1 (oM p1 t1), mul_zero, zero_mul, zero_mul]

/-- Helper for `bd1_alpha0` with general `n` so `Th1 I n` stays opaque! -/
theorem bd1_alpha0_gen {I : Type} [Fintype I] [DecidableEq I] {q k n : ℕ} {V : List (List (List ℕ))}
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hI : Fintype.card I = q)
    (hRep' : P512E.RepE q V (fun c b h => pkD 313 51 (U c b h)))
    (hMass' : ∀ c b h, ∑ i ∈ range 51, U c b h i ≤ 2 * P512S.mN 51 165 12 + 51)
    (hBdI' : PWE.Bd1 I ls PWL.r2 scQ 2 50 51 165 n U)
    (p1 : I → ℕ) (t1 : ℕ) (hp1 : ∀ i, p1 i < 512) (ht1 : t1 < 512)
    {d0 : ℕ} (hd0 : d0 < 16) (l1 : L16) (π : P512S.Pth n) :
    umean (Th1 I n × (I → PWL.SigL)) (fun x => pathVal1 k p1 t1 d0 l1 π x.1 x.2 ^ 2) ≤
      ((alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1)
        (at3 V (min (cm 512 p1 t1).card 8) ((cm 32 p1 t1).card - min (cm 512 p1 t1).card 8)
          (cm 4 p1 t1 \ cm 32 p1 t1).card) : ℚ) * (beta0Val d0 : ℚ) / 2 ^ 99) ^ 2 := by
  set a := min (cm 512 p1 t1).card 8
  set s := (cm 32 p1 t1).card
  set E := (cm 4 p1 t1 \ cm 32 p1 t1).card
  have ha8 : a ≤ 8 := min_le_right _ _
  have hs_le_q : s ≤ q := hI ▸ card_le_univ _
  have has : a ≤ s := (min_le_left _ _).trans (card_le_card fun i hi => by
    simp only [cm, mem_filter, mem_univ, true_and] at hi ⊢
    rw [← Nat.mod_mod_of_dvd (p1 i) (show 32 ∣ 512 by decide), hi, Nat.mod_mod_of_dvd t1 (show 32 ∣ 512 by decide)])
  have hsE : s + E ≤ q := by
    have := card3 (sub32 (c := 4) (by decide) p1 t1)
    omega
  have hVat : at3 V a (s - a) E = pkD 313 51 (U a (s - a) E) := by
    unfold at3
    rw [hRep']
    rw [nth_rl [] _ (by omega), nth_rl [] _ (by omega), nth_rl 0 _ (by omega)]
  rw [hVat]
  have hsig : umean (Th1 I n × (I → PWL.SigL)) (fun x => pathVal1 k p1 t1 d0 l1 π x.1 x.2 ^ 2) =
      umean (Th1 I n) fun θ => wQ k (d0 + S1 ls scQ p1 t1 l1 π θ) ^ 2 * X1 PWL.r2 2 p1 t1 l1 π θ := by
    rw [umean_prod]
    refine umean_congr fun θ => ?_
    have hpt : ∀ sig : I → PWL.SigL, pathVal1 k p1 t1 d0 l1 π θ sig ^ 2 =
        (wQ k (d0 + S1 ls scQ p1 t1 l1 π θ) ^ 2 *
          shr dg1 p1 t1 l1 (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) ^ 2 *
          PWS.pre n (fun i => nxO (p1 i) (θ.1 i).1) (nxO t1 l1) π θ.2 ^ 2) *
        (PWL.cL (fun i => PWF.endO n (nxO (p1 i) (θ.1 i).1) (θ.2 i)) (PWF.endP n (nxO t1 l1) π) sig *
         PWL.cL (fun i => PWF.endO n (nxO (p1 i) (θ.1 i).1) (θ.2 i)) (PWF.endP n (nxO t1 l1) π) sig) := fun sig => by
      unfold pathVal1; ring
    simp_rw [hpt]
    rw [umean_mul_left]
    have hsame := PWL.lastP_same (fun i => PWF.endO n (nxO (p1 i) (θ.1 i).1) (θ.2 i)) (PWF.endP n (nxO t1 l1) π)
    have hload : P512S.sA (fun i => PWF.endO n (nxO (p1 i) (θ.1 i).1) (θ.2 i)) (PWF.endP n (nxO t1 l1) π) =
        PWS.load n (fun i => nxO (p1 i) (θ.1 i).1) (nxO t1 l1) π θ.2 := by
      have aux : ∀ (m : ℕ) (p : I → P512S.Owner) (t : P512S.Owner) (π : P512S.Pth m) (h : I → PWS.Tape m),
          P512S.sA (fun i => PWF.endO m (p i) (h i)) (PWF.endP m t π) = PWS.load m p t π h := by
        intro m; induction m with
        | zero => intro p t π h; rfl
        | succ m ih => intro p t π h; exact ih _ _ _ _
      exact aux n _ _ _ _
    rw [hload] at hsame
    unfold PWL.lastP at hsame
    rw [hsame]
    unfold X1 PWE.X2; ring
  rw [hsig]
  have hdec : (umean (Th1 I n) fun θ => wQ k (d0 + S1 ls scQ p1 t1 l1 π θ) ^ 2 * X1 PWL.r2 2 p1 t1 l1 π θ) =
      ∑ i ∈ range 51, wQ k (min (d0 + i) 50) ^ 2 *
        umean (Th1 I n) (fun θ => if min (S1 ls scQ p1 t1 l1 π θ) 50 = i then X1 PWL.r2 2 p1 t1 l1 π θ else 0) := by
    have hpt : ∀ θ : Th1 I n,
        wQ k (d0 + S1 ls scQ p1 t1 l1 π θ) ^ 2 * X1 PWL.r2 2 p1 t1 l1 π θ =
        ∑ i ∈ range 51, wQ k (min (d0 + i) 50) ^ 2 *
          if min (S1 ls scQ p1 t1 l1 π θ) 50 = i then X1 PWL.r2 2 p1 t1 l1 π θ else 0 := fun θ => by
      rw [sum_eq_single_of_mem (min (S1 ls scQ p1 t1 l1 π θ) 50) (mem_range.mpr (by omega))
        (fun i _ hi => by rw [if_neg (Ne.symm hi), mul_zero]), if_pos rfl]
      congr 2; unfold wQ; rw [wN_clamp k (d0 + _), show min (d0 + S1 ls scQ p1 t1 l1 π θ) 50 = min (d0 + min (S1 ls scQ p1 t1 l1 π θ) 50) 50 by omega]
    simp_rw [hpt, umean_sum, umean_mul_left]
  rw [hdec]
  have hle1 : ∑ i ∈ range 51, wQ k (min (d0 + i) 50) ^ 2 *
        umean (Th1 I n) (fun θ => if min (S1 ls scQ p1 t1 l1 π θ) 50 = i then X1 PWL.r2 2 p1 t1 l1 π θ else 0) ≤
      ∑ i ∈ range 51, wQ k (min (d0 + i) 50) ^ 2 * ((U a (s - a) E i : ℚ) / 2 ^ 165) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    exact hBdI' p1 t1 hp1 ht1 l1 π i (mem_range.mp hi)
  refine hle1.trans ?_
  have hsum26 : ∑ i ∈ range 51, wQ k (min (d0 + i) 50) ^ 2 * ((U a (s - a) E i : ℚ) / 2 ^ 165) =
      ((∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U a (s - a) E (50 - j) : ℕ) : ℚ) / (64 ^ 2 * 2 ^ 165) := by
    rw [← sum_range_reflect]
    have hsplit : (51 : ℕ) = 26 + 25 := rfl
    rw [hsplit, sum_range_add]
    have hzero : ∑ j ∈ range 25, wQ k (min (d0 + (26 + 25 - 1 - (26 + j))) 50) ^ 2 *
        ((U a (s - a) E (26 + 25 - 1 - (26 + j)) : ℚ) / 2 ^ 165) = 0 :=
      sum_eq_zero fun j hj => by
        have : min (d0 + (26 + 25 - 1 - (26 + j))) 50 < 40 := by omega
        unfold wQ; rw [wN_zero_lt25 k this]; simp
    rw [hzero, add_zero]
    push_cast; rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold wQ; ring
  rw [hsum26]
  set al := alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (pkD 313 51 (U a (s - a) E))
  set S26 := ∑ j ∈ range 26, wN k (min (d0 + (50 - j)) 50) ^ 2 * U a (s - a) E (50 - j)
  have hspec : S26 * 2 ^ 21 ≤ (al * beta0Val d0) ^ 2 := alpha0Cell_spec (k := k) (hMass' a (s - a) E) hd0
  have hspecQ : (S26 : ℚ) * 2 ^ 21 ≤ ((al : ℚ) * (beta0Val d0 : ℚ)) ^ 2 := by exact_mod_cast hspec
  have hden : ((2 : ℚ) ^ 99) ^ 2 = (64 ^ 2 * 2 ^ 165) * 2 ^ 21 := by norm_num
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), hden]
  calc (S26 : ℚ) * (64 ^ 2 * 2 ^ 165 * 2 ^ 21) = (S26 * 2 ^ 21) * (64 ^ 2 * 2 ^ 165) := by ring
    _ ≤ ((al : ℚ) * (beta0Val d0 : ℚ)) ^ 2 * (64 ^ 2 * 2 ^ 165) := mul_le_mul_of_nonneg_right hspecQ (by positivity)

/-- From `At1 mB q V`, `alpha0Cell` bounds the `(Th1 × SigL)` second moment of `pathVal1`. -/
theorem bd1_alpha0 {I : Type} [Fintype I] [DecidableEq I] {q k : ℕ} {V : List (List (List ℕ))}
    (hI : Fintype.card I = q) (hAt : At1 mB q V)
    (p1 : I → ℕ) (t1 : ℕ) (hp1 : ∀ i, p1 i < 512) (ht1 : t1 < 512)
    {d0 : ℕ} (hd0 : d0 < 16) (l1 : L16) (π : P512S.Pth 12) :
    umean (Th1 I 12 × (I → PWL.SigL)) (fun x => pathVal1 k p1 t1 d0 l1 π x.1 x.2 ^ 2) ≤
      ((alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1)
        (at3 V (min (cm 512 p1 t1).card 8) ((cm 32 p1 t1).card - min (cm 512 p1 t1).card 8)
          (cm 4 p1 t1 \ cm 32 p1 t1).card) : ℚ) * (beta0Val d0 : ℚ) / 2 ^ 99) ^ 2 := by
  obtain ⟨U, hRep, hMass, hBd⟩ := hAt
  exact bd1_alpha0_gen hI hRep hMass (hBd hI) p1 t1 hp1 ht1 hd0 l1 π

end Part3B

section Part3C
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT chT_nth midW run1 OP12 ON12 ot1 nth_rl bN bN_ok)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

noncomputable def l0bVal (bpk mask288 : ℕ) (K : List (List (List (List ℕ)))) (s1 x1 e1 : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.mul (nth 0 (nth [] (nth [] (nth [] K s1) 0) x1) e1) bpk) 4320) mask288

noncomputable def peTab (K : List (List (List (List ℕ)))) : List (List ℕ) :=
  force (packL 288 beta0L) fun bpk =>
  force (Nat.sub (Nat.shiftLeft 1 288) 1) fun mask288 =>
    rl 28 fun s1 =>
      rl (Nat.succ s1) fun x1 =>
        packL W_E (rl (Nat.succ (Nat.sub s1 x1)) fun e1 => l0bVal bpk mask288 K s1 x1 e1)

noncomputable def bseTab (C : List (List ℕ)) (P : List (List ℕ)) : List (List (List (List ℕ))) :=
  rl 29 fun S =>
    rl 9 fun a1 =>
      rl 9 fun a2 =>
        if Nat.ble a1 a2 then
          rl (Nat.succ S) fun X =>
            if Nat.ble (Nat.add a1 a2) X then
              if cond (Nat.ble a1 7) (cond (Nat.ble a2 7) (Nat.ble (Nat.add a1 a2) X && Nat.ble X (Nat.add a1 a2)) true) true then
                sumv (Nat.sub S 1) fun s1' =>
                  let s1 := Nat.succ s1'
                  let s2 := Nat.sub S s1
                  let cs := nth 0 (nth [] C S) s1
                  let xLo := if Nat.ble a1 7 then a1 else 8
                  let xHi := if Nat.ble a1 7 then a1 else min s1 X
                  if Nat.ble xLo xHi then
                    let term := sumv (Nat.succ (Nat.sub xHi xLo)) fun dx =>
                      let x1 := Nat.add xLo dx
                      let x2 := Nat.sub X x1
                      if Nat.ble x1 s1 && Nat.ble x2 s2 && Nat.beq (min x2 8) a2 then
                        Nat.mul (nth 0 (nth [] P s1) x1) (nth 0 (nth [] P s2) x2)
                      else 0
                    Nat.mul cs term
                  else 0
              else 0
            else 0
        else []

noncomputable def powL (base : ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih cur => force cur fun cur => cur :: ih (Nat.mul cur base)) n

noncomputable def premTab (C : List (List ℕ)) (go : ℕ) : List (List ℕ) :=
  force (Nat.add (Nat.shiftLeft (Nat.sub (Nat.mul 7 go) 6) W_E) (Nat.sub (Nat.mul 24 go) 24)) fun base =>
  force1 (powL base 29 1) fun pwB =>
  force1 (powL (Nat.sub go 2) 29 1) fun pwX =>
    rl 29 fun rem =>
      rl (Nat.succ rem) fun xh =>
        Nat.mul (Nat.mul (nth 0 (nth [] C rem) xh) (nth 0 pwX xh)) (nth 0 pwB (Nat.sub rem xh))

noncomputable def csSumQ (C : List (List ℕ)) (BSe : List (List (List (List ℕ)))) (Pr : List (List ℕ))
    (maskE : ℕ) (q : ℕ) (Al : List (List (List ℕ))) : ℕ :=
  sumv q fun s' =>
    let s := Nat.succ s'
    let am := min s 8
    sumv (Nat.succ am) fun a1 =>
      sumv (Nat.succ (Nat.sub am a1)) fun da =>
        let a2 := Nat.add a1 da
        force (sumv (Nat.sub q 1) fun S' =>
          let S := Nat.add S' 2
          let rem := Nat.sub q S
          let cqs := nth 0 (nth [] C q) S
          let bsRow := nth [] (nth [] (nth [] BSe S) a1) a2
          let xLo := Nat.add a1 a2
          let xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (Nat.add a1 a2) (min S s) else min S s
          if Nat.ble xLo xHi then
            let inner := sumv (Nat.succ (Nat.sub xHi xLo)) fun dx =>
              let X := Nat.add xLo dx
              if Nat.ble (Nat.sub s X) rem then
                force (nth 0 bsRow X) fun b =>
                if Nat.beq b 0 then 0 else Nat.mul b (nth 0 (nth [] Pr rem) (Nat.sub s X))
              else 0
            Nat.mul cqs inner
          else 0) fun polyW =>
        if Nat.beq polyW 0 then 0 else
          let mult := if Nat.beq a1 a2 then 1 else 2
          force1 (unpackW W_E maskE (Nat.succ (Nat.sub q s)) polyW) fun ws =>
          let sRow := nth [] Al s
          let acc := sumv (Nat.succ (Nat.sub q s)) fun E =>
            force (nth 0 ws E) fun w =>
            if Nat.beq w 0 then 0 else
              let eRow := nth [] sRow E
              Nat.mul w (Nat.mul (nth 0 eRow a1) (nth 0 eRow a2))
          Nat.mul mult acc

theorem powL_eq (base : ℕ) : ∀ (n cur : ℕ), powL base n cur = rl n (fun i => cur * base ^ i)
  | 0, _ => rfl
  | n + 1, cur => by
    change force cur (fun cur => cur :: powL base n (Nat.mul cur base)) = _
    rw [force_eq, powL_eq base n, rl_succ]
    congr 1
    · simp
    · refine rl_congr rfl fun i _ => by change cur * base * base ^ i = _; rw [pow_succ']; ring

theorem beta0Val_le (d : ℕ) : beta0Val d ≤ 4278 := by
  by_cases hd : d < 16
  · have h : ∀ i : Fin 16, beta0Val i.val ≤ 4278 := by decide +kernel
    exact h ⟨d, hd⟩
  · have : beta0Val d = 1024 := by
      unfold beta0Val; rw [P512E.nth_out 1024 beta0L (by simp [beta0L]; omega)]
    omega

theorem packL_beta0L : packL 288 beta0L = pack 288 16 beta0Val := by
  have heq : beta0L = rl 16 beta0Val := by decide +kernel
  rw [heq, packL_rl]

/-- Specification of `JA28` from `lw0_ok` and `JA28c`. -/
theorem ja28_spec : ∃ w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    KOK 288 28 (fun _ => 2) JA28 w0 ∧
    ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16),
      g = 1 ∨ g = 2 → ∀ s ≤ 28, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
      lwG dg0 1 (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ w0 s (g - 1) x e d := by
  obtain ⟨K, w0, hK, hKOK, hLaw⟩ := lw0_ok (wA (le_refl 28))
  have hc := JA28c
  rw [← P512E.ot0.1.1, ← P512E.ot0.1.2] at hc
  rw [hK] at hc
  obtain rfl := eq4_ok (bN_ok hc)
  exact ⟨w0, hKOK, hLaw⟩

/-- Exact `beta0`-weighted Round-0 local coefficient `L0B w0 s1 x1 e1`. -/
noncomputable def L0B (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s1 x1 e1 : ℕ) : ℕ :=
  ∑ d ∈ range 16, w0 s1 0 x1 e1 d * beta0Val d

theorem pkD_mul_pack (W : ℕ) (w v : ℕ → ℕ) :
    pkD W 16 w * pack W 16 v = pack W 31 (cv 15 16 w v) := by
  have hpk : pkD W 16 w = ∑ b ∈ range (15 + 1), w b * (2 ^ W) ^ (15 - b) := by
    unfold pkD pack
    rw [← sum_range_reflect]
    refine sum_congr rfl fun b hb => by
      dsimp only
      have hb16 : b < 16 := mem_range.mp hb
      rw [show 16 - 1 - (16 - 1 - b) = b by omega]
  rw [hpk]; exact conv (W := W) 15 16 w v

theorem l0bVal_eq {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0)
    {s1 x1 e1 : ℕ} (hs1 : s1 < 28) (hx1 : x1 ≤ s1) (he1 : e1 ≤ s1 - x1) :
    l0bVal (packL 288 beta0L) (2 ^ 288 - 1) K s1 x1 e1 = L0B w0 s1 x1 e1 := by
  have hs28 : s1 ≤ 28 := Nat.le_of_lt hs1
  have hmass : ∑ x ∈ range (s1 + 1), ∑ e ∈ range (s1 - x + 1), ∑ d ∈ range 16, w0 s1 0 x e d ≤ 16 ^ s1 * 2 ^ 33 :=
    hK.mass s1 hs28 0 (by decide)
  have hsh := hK.sh s1 hs28
  have hconv : pkD 288 16 (w0 s1 0 x1 e1) * pack 288 16 beta0Val =
      pack 288 31 (cv 15 16 (w0 s1 0 x1 e1) beta0Val) := pkD_mul_pack 288 _ _
  have hsum_le : ∑ d ∈ range 16, w0 s1 0 x1 e1 d ≤ 16 ^ s1 * 2 ^ 33 := by
    have h1 : ∑ d ∈ range 16, w0 s1 0 x1 e1 d ≤ ∑ e ∈ range (s1 - x1 + 1), ∑ d ∈ range 16, w0 s1 0 x1 e d :=
      single_le_sum (f := fun e => ∑ d ∈ range 16, w0 s1 0 x1 e d) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le he1))
    have h2 : ∑ e ∈ range (s1 - x1 + 1), ∑ d ∈ range 16, w0 s1 0 x1 e d ≤
        ∑ x ∈ range (s1 + 1), ∑ e ∈ range (s1 - x + 1), ∑ d ∈ range 16, w0 s1 0 x e d :=
      single_le_sum (f := fun x => ∑ e ∈ range (s1 - x + 1), ∑ d ∈ range 16, w0 s1 0 x e d) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hx1))
    exact (h1.trans h2).trans hmass
  have hcv_lt : ∀ i < 31, cv 15 16 (w0 s1 0 x1 e1) beta0Val i < 2 ^ 288 := fun i _ => by
    have h1 := cv_le 15 16 (w0 s1 0 x1 e1) beta0Val (fun d => beta0Val_le d) i
    have h2 : 16 ^ s1 * 2 ^ 33 * 4278 < 2 ^ 288 := by
      have hp : 16 ^ s1 ≤ 16 ^ 28 := Nat.pow_le_pow_right (by decide) hs28
      have hb : 16 ^ 28 * 2 ^ 33 * 4278 < 2 ^ 288 := by
        have h16 : 16 ^ 28 = 2 ^ 112 := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
        have h4 : 4278 < 2 ^ 13 := by decide
        have hlt : 2 ^ 112 * 2 ^ 33 * 4278 < 2 ^ 112 * 2 ^ 33 * 2 ^ 13 :=
          Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        have hle : 2 ^ 112 * 2 ^ 33 * 2 ^ 13 ≤ 2 ^ 288 := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
        rw [h16]; exact lt_of_lt_of_le hlt hle
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)) hb
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ hsum_le)) h2
  have hat : nth 0 (nth [] (nth [] (nth [] K s1) 0) x1) e1 = pkD 288 16 (w0 s1 0 x1 e1) := by
    rw [hsh, nth_rl [] _ (by decide), nth_rl [] _ (Nat.lt_succ_of_le hx1), nth_rl 0 _ (Nat.lt_succ_of_le he1)]
  unfold l0bVal
  rw [hat, packL_beta0L]
  change Nat.land (Nat.shiftRight (pkD 288 16 (w0 s1 0 x1 e1) * pack 288 16 beta0Val) 4320) (2 ^ 288 - 1) = _
  rw [hconv, land_mask, shr_eq, show (4320 : ℕ) = 288 * 15 by decide, pow_mul]
  have hslot : pack 288 31 (cv 15 16 (w0 s1 0 x1 e1) beta0Val) / (2 ^ 288) ^ 15 % 2 ^ 288 =
      cv 15 16 (w0 s1 0 x1 e1) beta0Val 15 :=
    slot_pack hcv_lt (by decide)
  rw [hslot]
  have hmid := cv_mid (D := 15) (n := 16) (l := 0) (by decide) (w0 s1 0 x1 e1) beta0Val
  simpa [L0B] using hmid

theorem L0B_sum_le {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0) {s1 : ℕ} (hs1 : s1 ≤ 28) :
    ∑ x1 ∈ range (s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1), L0B w0 s1 x1 e1 ≤ 16 ^ s1 * 2 ^ 33 * 4278 := by
  have h1 : ∀ x1 e1, L0B w0 s1 x1 e1 ≤ (∑ d ∈ range 16, w0 s1 0 x1 e1 d) * 4278 := fun x1 e1 => by
    unfold L0B; rw [sum_mul]
    exact sum_le_sum fun d _ => Nat.mul_le_mul_left _ (beta0Val_le d)
  have h2 := sum_le_sum fun x1 (_ : x1 ∈ range (s1 + 1)) => sum_le_sum fun e1 (_ : e1 ∈ range (s1 - x1 + 1)) => h1 x1 e1
  simp_rw [← sum_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right _ (hK.mass s1 hs1 0 (by decide)))

theorem peTab_nth {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0)
    {s1 x1 : ℕ} (hs1 : s1 < 28) (hx1 : x1 ≤ s1) :
    nth 0 (nth [] (peTab K) s1) x1 = pack W_E (s1 - x1 + 1) (L0B w0 s1 x1) := by
  unfold peTab
  rw [force_eq, force_eq, nth_rl [] _ hs1, nth_rl 0 _ (by omega), packL_rl]
  refine pack_congr fun e1 he1 => ?_
  have hmask : Nat.sub (Nat.shiftLeft 1 288) 1 = 2 ^ 288 - 1 := by
    change 1 <<< 288 - 1 = _; rw [Nat.shiftLeft_eq, one_mul]
  rw [hmask]
  simp only [Nat.sub_eq, Nat.succ_eq_add_one] at he1
  exact l0bVal_eq hK hs1 hx1 (by omega)

/-- Exact `BSe` polynomial coefficient at `(S, a1, a2, X, E)`. -/
noncomputable def BSeC (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (S a1 a2 X E : ℕ) : ℕ :=
  ∑ s1 ∈ Icc 1 (S - 1), S.choose s1 *
    ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
      if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
        ∑ e1 ∈ range (s1 - x1 + 1),
          if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0
      else 0

theorem BSeC_symm (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (S a1 a2 X E : ℕ) :
    BSeC w0 S a1 a2 X E = BSeC w0 S a2 a1 X E := by
  unfold BSeC
  refine sum_nbij' (fun s1 => S - s1) (fun s2 => S - s2) ?_ ?_ ?_ ?_ ?_
  · intro s1 hs1; simp only [mem_Icc] at hs1 ⊢; omega
  · intro s2 hs2; simp only [mem_Icc] at hs2 ⊢; omega
  · intro s1 hs1; simp only [mem_Icc] at hs1; omega
  · intro s2 hs2; simp only [mem_Icc] at hs2; omega
  · intro s1 hs1
    simp only [mem_Icc] at hs1
    rw [show S - (S - s1) = s1 by omega, Nat.choose_symm (by omega)]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x2 hx2 => sum_congr rfl fun x1 hx1 => ?_
    have hiff : (x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2) ↔ (x2 + x1 = X ∧ min x2 8 = a2 ∧ min x1 8 = a1) := by omega
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [← sum_filter, ← sum_filter]
      refine sum_nbij' (fun e1 => E - e1) (fun e2 => E - e2) ?_ ?_ ?_ ?_ ?_
      · intro e1 he1; simp only [mem_filter, mem_range] at he1 ⊢; omega
      · intro e2 he2; simp only [mem_filter, mem_range] at he2 ⊢; omega
      · intro e1 he1; simp only [mem_filter, mem_range] at he1; omega
      · intro e2 he2; simp only [mem_filter, mem_range] at he2; omega
      · intro e1 he1; simp only [mem_filter, mem_range] at he1
        rw [show E - (E - e1) = e1 by omega, mul_comm]
    · rfl

end Part3C

section Part3D
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT chT_nth midW run1 OP12 ON12 ot1 nth_rl bN bN_ok)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

theorem pack_mul_pack_sum (W n1 n2 : ℕ) (f g : ℕ → ℕ) :
    pack W (n1 + 1) f * pack W (n2 + 1) g =
      pack W (n1 + n2 + 1) (fun E => ∑ e1 ∈ range (n1 + 1), if e1 ≤ E ∧ E - e1 ≤ n2 then f e1 * g (E - e1) else 0) := by
  rw [pack_mul_pack W (n1 + 1) (n2 + 1) f g]
  have hlen : n1 + 1 + (n2 + 1) = (n1 + n2 + 1) + 1 := by omega
  rw [hlen, pack_append (n1 + n2 + 1) 1]
  have htop : pack W 1 (fun i => ∑ e ∈ range (n1 + 1), f e * if e ≤ n1 + n2 + 1 + i ∧ n1 + n2 + 1 + i - e < n2 + 1 then g (n1 + n2 + 1 + i - e) else 0) = 0 := by
    unfold pack; simp only [range_one, sum_singleton, add_zero, pow_zero, mul_one]
    exact sum_eq_zero fun e he => by
      have : e < n1 + 1 := mem_range.mp he
      rw [if_neg (by omega), mul_zero]
  rw [htop, mul_zero, add_zero]
  refine pack_congr fun E _ => sum_congr rfl fun e1 _ => ?_
  by_cases h : e1 ≤ E ∧ E - e1 ≤ n2
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]

private theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))

theorem bseTab_nth {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0)
    {S a1 a2 X : ℕ} (hS2 : 2 ≤ S) (hS28 : S ≤ 28) (ha1 : a1 ≤ a2) (ha2 : a2 ≤ 8) (hXS : X ≤ S) :
    nth 0 (nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2) X =
      pack W_E (S - X + 1) (BSeC w0 S a1 a2 X) := by
  have hS29 : S < 29 := by omega
  unfold bseTab
  rw [nth_rl [] _ hS29, nth_rl [] _ (by omega), nth_rl [] _ (by omega)]
  have hble12 : Nat.ble a1 a2 = true := Nat.ble_eq.mpr ha1
  rw [if_pos hble12, nth_rl 0 _ (by omega)]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one]
  by_cases hXlo : a1 + a2 ≤ X
  · rw [if_pos (Nat.ble_eq.mpr hXlo)]
    by_cases h77 : a1 ≤ 7 ∧ a2 ≤ 7 ∧ X ≠ a1 + a2
    · have hcond : cond (Nat.ble a1 7) (cond (Nat.ble a2 7) (Nat.ble (a1 + a2) X && Nat.ble X (a1 + a2)) true) true = false := by
        rw [Nat.ble_eq.mpr h77.1, Nat.ble_eq.mpr h77.2.1, Nat.ble_eq.mpr hXlo, ble_false (by omega)]; rfl
      rw [hcond, if_neg (by decide)]
      symm; unfold pack; refine sum_eq_zero fun E _ => ?_
      have hz : BSeC w0 S a1 a2 X E = 0 := by
        unfold BSeC; refine sum_eq_zero fun s1 _ => ?_
        rw [mul_eq_zero]; right
        refine sum_eq_zero fun x1 _ => sum_eq_zero fun x2 _ => if_neg ?_
        rintro ⟨h1, h2, h3⟩; omega
      rw [hz, zero_mul]
    · have hcond : cond (Nat.ble a1 7) (cond (Nat.ble a2 7) (Nat.ble (a1 + a2) X && Nat.ble X (a1 + a2)) true) true = true := by
        by_cases h1 : a1 ≤ 7
        · rw [Nat.ble_eq.mpr h1, cond_true]
          by_cases h2 : a2 ≤ 7
          · rw [Nat.ble_eq.mpr h2, cond_true]
            have hXeq : X = a1 + a2 := by omega
            simp [hXeq]
          · rw [ble_false (by omega), cond_false]
        · rw [ble_false (by omega), cond_false]
      rw [hcond, if_pos rfl, sumv_eq]
      have hIcc : ∑ s1 ∈ Icc 1 (S - 1),
          S.choose s1 * (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
            if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
              pack W_E (S - X + 1) (fun E => ∑ e1 ∈ range (s1 - x1 + 1),
                if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0)
            else 0) =
          pack W_E (S - X + 1) (BSeC w0 S a1 a2 X) := by
        unfold BSeC
        rw [← pack_sum]
        refine sum_congr rfl fun s1 _ => ?_
        have hinner : (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
            if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
              pack W_E (S - X + 1) (fun E => ∑ e1 ∈ range (s1 - x1 + 1),
                if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0)
            else 0) =
            pack W_E (S - X + 1) (fun E => ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
              if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                ∑ e1 ∈ range (s1 - x1 + 1),
                  if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0
              else 0) := by
          rw [← pack_sum]
          refine sum_congr rfl fun x1 _ => ?_
          rw [← pack_sum]
          refine sum_congr rfl fun x2 _ => ?_
          split_ifs
          · rfl
          · unfold pack; simp
        rw [hinner, mul_comm, pack_mul]
        exact pack_congr fun E _ => mul_comm _ _
      rw [← hIcc]
      have hbij : ∑ s1' ∈ range (S - 1),
          (let s1 := s1' + 1
           let s2 := S - s1
           let cs := nth 0 (nth [] (chT 28) S) s1
           let xLo := if Nat.ble a1 7 then a1 else 8
           let xHi := if Nat.ble a1 7 then a1 else min s1 X
           if Nat.ble xLo xHi then
             let term := sumv (xHi - xLo + 1) fun dx =>
               let x1 := xLo + dx
               let x2 := X - x1
               if Nat.ble x1 s1 && Nat.ble x2 s2 && Nat.beq (min x2 8) a2 then
                 nth 0 (nth [] (peTab K) s1) x1 * nth 0 (nth [] (peTab K) s2) x2
               else 0
             cs * term
           else 0) =
          ∑ s1 ∈ Icc 1 (S - 1), S.choose s1 * (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
            if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
              pack W_E (S - X + 1) (fun E => ∑ e1 ∈ range (s1 - x1 + 1),
                if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0)
            else 0) := by
        refine sum_nbij' (fun s1' => s1' + 1) (fun s1 => s1 - 1) ?_ ?_ ?_ ?_ ?_
        · intro s1' hs1'; simp only [mem_range, mem_Icc] at hs1' ⊢; omega
        · intro s1 hs1; simp only [mem_range, mem_Icc] at hs1 ⊢; omega
        · intro s1' _; omega
        · intro s1 hs1; simp only [mem_Icc] at hs1; omega
        · intro s1' hs1'
          have hs1'lt : s1' < S - 1 := mem_range.mp hs1'
          set s1 := s1' + 1
          set s2 := S - s1
          have hcs : nth 0 (nth [] (chT 28) S) s1 = S.choose s1 := chT_nth hS28 s1
          dsimp only
          change (if Nat.ble (if Nat.ble a1 7 then a1 else 8) (if Nat.ble a1 7 then a1 else min s1 X) then
            nth 0 (nth [] (chT 28) S) s1 * sumv ((if Nat.ble a1 7 then a1 else min s1 X) - (if Nat.ble a1 7 then a1 else 8) + 1) (fun dx =>
              let x1 := (if Nat.ble a1 7 then a1 else 8) + dx
              let x2 := X - x1
              if Nat.ble x1 s1 && Nat.ble x2 s2 && Nat.beq (min x2 8) a2 then
                nth 0 (nth [] (peTab K) s1) x1 * nth 0 (nth [] (peTab K) s2) x2
              else 0) else 0) = _
          rw [hcs]
          set xLo := if Nat.ble a1 7 then a1 else 8
          set xHi := if Nat.ble a1 7 then a1 else min s1 X
          have hxLoHi : ∀ x1, (x1 ≤ s1 ∧ x1 ≤ X ∧ min x1 8 = a1) ↔ (xLo ≤ x1 ∧ x1 ≤ xHi ∧ x1 ≤ s1) := fun x1 => by
            dsimp only [xLo, xHi]
            by_cases h1 : a1 ≤ 7
            · simp only [Nat.ble_eq.mpr h1, if_true]; omega
            · have hf : Nat.ble a1 7 = false := ble_false (by omega)
              simp only [hf, Bool.false_eq_true, if_false]; omega
          by_cases hle : xLo ≤ xHi
          · rw [if_pos (Nat.ble_eq.mpr hle), sumv_eq]
            congr 1
            have hcol : (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (s2 + 1),
                if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                  pack W_E (S - X + 1) (fun E => ∑ e1 ∈ range (s1 - x1 + 1),
                    if e1 ≤ E ∧ E - e1 ≤ s2 - x2 then L0B w0 s1 x1 e1 * L0B w0 s2 x2 (E - e1) else 0)
                else 0) =
                ∑ x1 ∈ (range (s1 + 1)).filter (fun x1 => x1 ≤ X ∧ X - x1 ≤ s2 ∧ min x1 8 = a1 ∧ min (X - x1) 8 = a2),
                  pack W_E (S - X + 1) (fun E => ∑ e1 ∈ range (s1 - x1 + 1),
                    if e1 ≤ E ∧ E - e1 ≤ s2 - (X - x1) then L0B w0 s1 x1 e1 * L0B w0 s2 (X - x1) (E - e1) else 0) := by
              rw [sum_filter]
              refine sum_congr rfl fun x1 hx1 => ?_
              by_cases hok : x1 ≤ X ∧ X - x1 ≤ s2 ∧ min x1 8 = a1 ∧ min (X - x1) 8 = a2
              · rw [if_pos hok]
                rw [sum_eq_single_of_mem (X - x1) (mem_range.mpr (by omega))
                  (fun x2 _ hne => if_neg (by omega)), if_pos (by omega)]
              · rw [if_neg hok]
                refine sum_eq_zero fun x2 hx2 => if_neg ?_
                have := mem_range.mp hx2; rintro ⟨h1, h2, h3⟩; apply hok; exact ⟨by omega, by omega, h2, by rwa [show X - x1 = x2 by omega]⟩
            rw [hcol]
            dsimp only
            rw [← sum_filter (p := fun dx => (Nat.ble (xLo + dx) s1 && Nat.ble (X - (xLo + dx)) s2 && Nat.beq (min (X - (xLo + dx)) 8) a2) = true)]
            refine sum_nbij' (fun dx => xLo + dx) (fun x1 => x1 - xLo) ?_ ?_ ?_ ?_ ?_
            · intro dx hdx
              simp only [mem_filter, mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hdx ⊢
              have h1 := (hxLoHi (xLo + dx)).mpr ⟨by omega, by omega, hdx.2.1.1⟩
              exact ⟨by omega, h1.2.1, hdx.2.1.2, h1.2.2, hdx.2.2⟩
            · intro x1 hx1
              simp only [mem_filter, mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hx1 ⊢
              have h1 := (hxLoHi x1).mp ⟨by omega, hx1.2.1, hx1.2.2.2.1⟩
              exact ⟨by omega, ⟨⟨by omega, by rw [show xLo + (x1 - xLo) = x1 by omega]; exact hx1.2.2.1⟩,
                by rw [show xLo + (x1 - xLo) = x1 by omega]; exact hx1.2.2.2.2⟩⟩
            · intro dx _; omega
            · intro x1 hx1
              simp only [mem_filter, mem_range] at hx1
              have h1 := (hxLoHi x1).mp ⟨by omega, hx1.2.1, hx1.2.2.2.1⟩; omega
            · intro dx hdx
              simp only [mem_filter, mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hdx
              have hx1le : xLo + dx ≤ s1 := hdx.2.1.1
              have hx2le : X - (xLo + dx) ≤ s2 := hdx.2.1.2
              have h1 := (hxLoHi (xLo + dx)).mpr ⟨by omega, by omega, hx1le⟩
              rw [peTab_nth hK (by omega) hx1le, peTab_nth hK (by omega) hx2le, pack_mul_pack_sum]
              have heqLen : (s1 - (xLo + dx)) + (s2 - (X - (xLo + dx))) + 1 = S - X + 1 := by omega
              rw [heqLen]
          · rw [if_neg (by rw [Nat.ble_eq]; omega)]
            symm; rw [mul_eq_zero]; right
            refine sum_eq_zero fun x1 hx1 => sum_eq_zero fun x2 hx2 => if_neg ?_
            rintro ⟨h1, h2, h3⟩
            have := (hxLoHi x1).mp ⟨by have := mem_range.mp hx1; omega, by omega, h2⟩
            omega
      exact hbij
  · rw [if_neg (by rw [Nat.ble_eq]; omega)]
    symm; unfold pack; refine sum_eq_zero fun E _ => ?_
    have hz : BSeC w0 S a1 a2 X E = 0 := by
      unfold BSeC; refine sum_eq_zero fun s1 _ => ?_
      rw [mul_eq_zero]; right
      refine sum_eq_zero fun x1 _ => sum_eq_zero fun x2 _ => if_neg ?_
      rintro ⟨h1, h2, h3⟩; omega
    rw [hz, zero_mul]

/-- Exact `Prem` polynomial coefficient at `(go, rem, xh, eh)`. -/
def PremC (go rem xh eh : ℕ) : ℕ :=
  rem.choose xh * (rem - xh).choose eh * (go - 2) ^ xh * (7 * go - 6) ^ eh * (24 * go - 24) ^ (rem - xh - eh)

theorem premTab_nth {go rem xh : ℕ} (hrem : rem ≤ 28) (hxh : xh ≤ rem) :
    nth 0 (nth [] (premTab (chT 28) go) rem) xh = pack W_E (rem - xh + 1) (PremC go rem xh) := by
  unfold premTab
  rw [force_eq, force1_eq, force1_eq, nth_rl [] _ (by omega), nth_rl 0 _ (by omega)]
  simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  rw [chT_nth hrem xh, powL_eq, powL_eq, nth_rl 0 _ (by omega), nth_rl 0 _ (by omega)]
  simp only [one_mul]
  change rem.choose xh * (go - 2) ^ xh * (Nat.shiftLeft (7 * go - 6) W_E + (24 * go - 24)) ^ (rem - xh) = _
  rw [shl_eq, add_pow]
  unfold pack
  rw [mul_sum]
  refine sum_congr rfl fun eh heh => ?_
  unfold PremC
  rw [mul_pow, Nat.cast_id]
  ring

end Part3D

section Part3E
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT chT_nth midW run1 OP12 ON12 ot1 nth_rl bN bN_ok)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

/-- Full combined Round-0 weight coefficient for `(q, go, s, a1, a2, E)`. -/
noncomputable def WCoef (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (go q s a1 a2 E : ℕ) : ℕ :=
  ∑ S ∈ Icc 2 q, q.choose S *
    ∑ X ∈ range (min S s + 1),
      if s - X ≤ q - S then
        ∑ eB ∈ range (S - X + 1),
          if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
            BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB)
          else 0
      else 0

theorem WCoef_symm (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (go q s a1 a2 E : ℕ) :
    WCoef w0 go q s a1 a2 E = WCoef w0 go q s a2 a1 E := by
  unfold WCoef
  refine sum_congr rfl fun S _ => congrArg _ (sum_congr rfl fun X _ => ?_)
  split_ifs
  · refine sum_congr rfl fun eB _ => ?_
    split_ifs
    · rw [BSeC_symm]
    · rfl
  · rfl

theorem BSeC_le {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0) {S a1 a2 X E : ℕ} (hS : S ≤ 28) :
    BSeC w0 S a1 a2 X E ≤ 32 ^ S * (2 ^ 33 * 4278) ^ 2 := by
  unfold BSeC
  have hterm : ∀ s1 ∈ Icc 1 (S - 1),
      (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
        if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
          ∑ e1 ∈ range (s1 - x1 + 1),
            if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0
        else 0) ≤ 16 ^ S * (2 ^ 33 * 4278) ^ 2 := fun s1 hs1 => by
    simp only [mem_Icc] at hs1
    have h1 : ∀ x1 ∈ range (s1 + 1), ∀ x2 ∈ range (S - s1 + 1),
        (if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
          ∑ e1 ∈ range (s1 - x1 + 1),
            if e1 ≤ E ∧ E - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (E - e1) else 0
        else 0) ≤
        (∑ e1 ∈ range (s1 - x1 + 1), L0B w0 s1 x1 e1) * (∑ e2 ∈ range (S - s1 - x2 + 1), L0B w0 (S - s1) x2 e2) := fun x1 _ x2 _ => by
      split_ifs
      · rw [sum_mul]
        refine sum_le_sum fun e1 _ => ?_
        split_ifs with he
        · exact Nat.mul_le_mul_left _ (single_le_sum (f := fun e2 => L0B w0 (S - s1) x2 e2) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    refine (sum_le_sum fun x1 hx1 => sum_le_sum fun x2 hx2 => h1 x1 hx1 x2 hx2).trans ?_
    simp_rw [← mul_sum, ← sum_mul]
    have hm1 := L0B_sum_le hK (show s1 ≤ 28 by omega)
    have hm2 := L0B_sum_le hK (show S - s1 ≤ 28 by omega)
    refine (Nat.mul_le_mul hm1 hm2).trans (le_of_eq ?_)
    have hpow : 16 ^ s1 * 16 ^ (S - s1) = 16 ^ S := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc (16 ^ s1 * 2 ^ 33 * 4278) * (16 ^ (S - s1) * 2 ^ 33 * 4278)
        = (16 ^ s1 * 16 ^ (S - s1)) * (2 ^ 33 * 4278) ^ 2 := by ring
      _ = 16 ^ S * (2 ^ 33 * 4278) ^ 2 := by rw [hpow]
  refine (sum_le_sum fun s1 hs1 => Nat.mul_le_mul_left _ (hterm s1 hs1)).trans ?_
  rw [← sum_mul]
  have hch : ∑ s1 ∈ Icc 1 (S - 1), S.choose s1 ≤ 2 ^ S := by
    have hsub : Icc 1 (S - 1) ⊆ range (S + 1) := fun x hx => by simp only [mem_Icc, mem_range] at hx ⊢; omega
    exact (sum_le_sum_of_subset hsub).trans (le_of_eq (Nat.sum_range_choose S))
  refine (Nat.mul_le_mul_right _ hch).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow]; norm_num

theorem PremC_le {go rem xh eh : ℕ} (hgo : go ≤ 16) (hxh : xh ≤ rem) (heh : eh ≤ rem - xh) :
    PremC go rem xh eh ≤ 512 ^ rem := by
  have h1 : PremC go rem xh eh ≤ ∑ eh' ∈ range (rem - xh + 1), PremC go rem xh eh' :=
    single_le_sum (f := fun eh' => PremC go rem xh eh') (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have h2 : ∑ eh' ∈ range (rem - xh + 1), PremC go rem xh eh' =
      rem.choose xh * (go - 2) ^ xh * ((7 * go - 6) + (24 * go - 24)) ^ (rem - xh) := by
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun eh' _ => ?_
    unfold PremC; rw [Nat.cast_id]; ring
  have h3 : rem.choose xh * (go - 2) ^ xh * ((7 * go - 6) + (24 * go - 24)) ^ (rem - xh) ≤
      ∑ xh' ∈ range (rem + 1), rem.choose xh' * (go - 2) ^ xh' * ((7 * go - 6) + (24 * go - 24)) ^ (rem - xh') :=
    single_le_sum (f := fun xh' => rem.choose xh' * (go - 2) ^ xh' * ((7 * go - 6) + (24 * go - 24)) ^ (rem - xh'))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have h4 : ∑ xh' ∈ range (rem + 1), rem.choose xh' * (go - 2) ^ xh' * ((7 * go - 6) + (24 * go - 24)) ^ (rem - xh') =
      ((go - 2) + ((7 * go - 6) + (24 * go - 24))) ^ rem := by
    rw [add_pow]
    refine sum_congr rfl fun xh' _ => by rw [Nat.cast_id]; ring
  refine (h1.trans (h2 ▸ h3)).trans (h4 ▸ Nat.pow_le_pow_left (by omega) rem)

theorem WCoef_lt {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0) {go q s a1 a2 E : ℕ}
    (hgo : go ≤ 16) (hq : q ≤ 28) :
    WCoef w0 go q s a1 a2 E < 2 ^ W_E := by
  unfold WCoef
  have hterm : ∀ S ∈ Icc 2 q,
      (∑ X ∈ range (min S s + 1),
        if s - X ≤ q - S then
          ∑ eB ∈ range (S - X + 1),
            if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
              BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB)
            else 0
        else 0) ≤ 29 * 29 * (32 ^ S * (2 ^ 33 * 4278) ^ 2 * 512 ^ (q - S)) := fun S hS => by
    simp only [mem_Icc] at hS
    have hX : ∀ X ∈ range (min S s + 1),
        (if s - X ≤ q - S then
          ∑ eB ∈ range (S - X + 1),
            if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
              BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB)
            else 0
        else 0) ≤ 29 * (32 ^ S * (2 ^ 33 * 4278) ^ 2 * 512 ^ (q - S)) := fun X _ => by
      split_ifs with hsX
      · have heB : ∀ eB ∈ range (S - X + 1),
            (if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
              BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB)
            else 0) ≤ 32 ^ S * (2 ^ 33 * 4278) ^ 2 * 512 ^ (q - S) := fun eB _ => by
          split_ifs with he
          · exact Nat.mul_le_mul (BSeC_le hK (by omega)) (PremC_le hgo hsX he.2)
          · exact Nat.zero_le _
        refine (sum_le_sum heB).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.zero_le _
    refine (sum_le_sum hX).trans ?_
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine lt_of_le_of_lt (sum_le_sum fun S hS => Nat.mul_le_mul_left _ (hterm S hS)) ?_
  have hre : ∑ S ∈ Icc 2 q, q.choose S * (29 * 29 * (32 ^ S * (2 ^ 33 * 4278) ^ 2 * 512 ^ (q - S))) =
      29 * 29 * (2 ^ 33 * 4278) ^ 2 * ∑ S ∈ Icc 2 q, q.choose S * 32 ^ S * 512 ^ (q - S) := by
    rw [mul_sum]; refine sum_congr rfl fun S _ => by ring
  rw [hre]
  have hbin : ∑ S ∈ Icc 2 q, q.choose S * 32 ^ S * 512 ^ (q - S) ≤ 544 ^ q := by
    have hsub : Icc 2 q ⊆ range (q + 1) := fun S hS => by simp only [mem_Icc, mem_range] at hS ⊢; omega
    refine (sum_le_sum_of_subset hsub).trans (le_of_eq ?_)
    have hadd := add_pow (32 : ℕ) 512 q
    rw [show (32 : ℕ) + 512 = 544 by decide] at hadd
    rw [hadd]
    exact sum_congr rfl fun S _ => by rw [Nat.cast_id]; ring
  have h544 : 544 ^ q ≤ 544 ^ 28 := Nat.pow_le_pow_right (by decide) hq
  have hfin : 29 * 29 * (2 ^ 33 * 4278) ^ 2 * 544 ^ 28 < 2 ^ W_E := by
    have h1 : 29 * 29 < 2 ^ 10 := by decide
    have h2 : 4278 < 2 ^ 13 := by decide
    have h3 : 544 < 2 ^ 10 := by decide
    have h4 : (2 ^ 33 * 4278) ^ 2 < (2 ^ 33 * 2 ^ 13) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left h2 (by positivity)) (by decide)
    have h5 : 544 ^ 28 < (2 ^ 10) ^ 28 := Nat.pow_lt_pow_left h3 (by decide)
    have h6 : 29 * 29 * (2 ^ 33 * 4278) ^ 2 * 544 ^ 28 < 2 ^ 10 * (2 ^ 33 * 2 ^ 13) ^ 2 * (2 ^ 10) ^ 28 := by
      have ha : 29 * 29 * (2 ^ 33 * 4278) ^ 2 < 2 ^ 10 * (2 ^ 33 * 2 ^ 13) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_lt h1 h4
      exact Nat.mul_lt_mul_of_lt_of_lt ha h5
    have h7 : 2 ^ 10 * (2 ^ 33 * 2 ^ 13) ^ 2 * (2 ^ 10) ^ 28 ≤ 2 ^ W_E := by
      rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h6 h7
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hbin.trans h544)) hfin

theorem polyW_eq {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0) {go q s a1 a2 : ℕ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (hs1 : 1 ≤ s) (hsq : s ≤ q) (ha1 : a1 ≤ a2) (ha2 : a2 ≤ min s 8) :
    (sumv (Nat.sub q 1) fun S' =>
      let S := Nat.add S' 2
      let rem := Nat.sub q S
      let cqs := nth 0 (nth [] (chT 28) q) S
      let bsRow := nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2
      let xLo := Nat.add a1 a2
      let xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (Nat.add a1 a2) (min S s) else min S s
      if Nat.ble xLo xHi then
        let inner := sumv (Nat.succ (Nat.sub xHi xLo)) fun dx =>
          let X := Nat.add xLo dx
          if Nat.ble (Nat.sub s X) rem then
            force (nth 0 bsRow X) fun b =>
            if Nat.beq b 0 then 0 else Nat.mul b (nth 0 (nth [] (premTab (chT 28) go) rem) (Nat.sub s X))
          else 0
        Nat.mul cqs inner
      else 0) =
    pack W_E (q - s + 1) (WCoef w0 go q s a1 a2) := by
  rw [sumv_eq]
  -- Rewrite RHS pack W_E (q - s + 1) (WCoef ...) as sum over S ∈ Icc 2 q
  have hRHS : pack W_E (q - s + 1) (WCoef w0 go q s a1 a2) =
      ∑ S ∈ Icc 2 q, q.choose S *
        ∑ X ∈ range (min S s + 1),
          if s - X ≤ q - S then
            pack W_E (q - s + 1) (fun E => ∑ eB ∈ range (S - X + 1),
              if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0)
          else 0 := by
    unfold WCoef
    rw [← pack_sum]
    refine sum_congr rfl fun S _ => ?_
    have hinner : (∑ X ∈ range (min S s + 1),
        if s - X ≤ q - S then
          pack W_E (q - s + 1) (fun E => ∑ eB ∈ range (S - X + 1),
            if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0)
        else 0) =
        pack W_E (q - s + 1) (fun E => ∑ X ∈ range (min S s + 1),
          if s - X ≤ q - S then
            ∑ eB ∈ range (S - X + 1),
              if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0
          else 0) := by
      rw [← pack_sum]
      refine sum_congr rfl fun X _ => ?_
      split_ifs
      · rfl
      · unfold pack; simp
    rw [hinner, mul_comm, pack_mul]
    exact pack_congr fun E _ => mul_comm _ _
  rw [hRHS]
  refine sum_nbij' (fun S' => S' + 2) (fun S => S - 2) ?_ ?_ ?_ ?_ ?_
  · intro S' hS'; simp only [mem_range, mem_Icc, Nat.sub_eq] at hS' ⊢; omega
  · intro S hS; simp only [mem_range, mem_Icc, Nat.sub_eq] at hS ⊢; omega
  · intro S' _; omega
  · intro S hS; simp only [mem_Icc] at hS; omega
  · intro S' hS'
    simp only [mem_range, Nat.sub_eq] at hS'
    set S := S' + 2
    have hS2 : 2 ≤ S := by omega
    have hSq : S ≤ q := by omega
    have hS28 : S ≤ 28 := by omega
    have hrem : q - S ≤ 28 := by omega
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    change (let cqs := nth 0 (nth [] (chT 28) q) S
      let bsRow := nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2
      let xLo := a1 + a2
      let xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (a1 + a2) (min S s) else min S s
      if Nat.ble xLo xHi then
        cqs * sumv (xHi - xLo + 1) (fun dx =>
          let X := xLo + dx
          if Nat.ble (s - X) (q - S) then
            force (nth 0 bsRow X) fun b =>
            if Nat.beq b 0 then 0 else b * nth 0 (nth [] (premTab (chT 28) go) (q - S)) (s - X)
          else 0)
      else 0) = _
    dsimp only
    rw [chT_nth hq28 S]
    set xLo := a1 + a2
    set xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (a1 + a2) (min S s) else min S s
    have hzeroX : ∀ X ∈ range (min S s + 1), ¬ (xLo ≤ X ∧ X ≤ xHi) →
        ∀ E, BSeC w0 S a1 a2 X E = 0 := fun X hX hnot E => by
      have hXle : X ≤ min S s := by have := mem_range.mp hX; omega
      unfold BSeC; refine sum_eq_zero fun s1 _ => ?_
      rw [mul_eq_zero]; right
      refine sum_eq_zero fun x1 _ => sum_eq_zero fun x2 _ => if_neg ?_
      rintro ⟨h1, h2, h3⟩
      apply hnot
      dsimp only [xLo, xHi]
      by_cases ha : a1 ≤ 7 ∧ a2 ≤ 7
      · rw [Nat.ble_eq.mpr ha.1, Nat.ble_eq.mpr ha.2, cond_true, if_pos rfl]; omega
      · have hc : cond (Nat.ble a1 7) (Nat.ble a2 7) false = false := by
          by_cases h1' : a1 ≤ 7
          · rw [Nat.ble_eq.mpr h1', cond_true, ble_false (by omega)]
          · rw [ble_false (by omega), cond_false]
        rw [hc, if_neg (by decide)]; omega
    by_cases hle : xLo ≤ xHi
    · rw [if_pos (Nat.ble_eq.mpr hle), sumv_eq]
      congr 1
      have hsub : (∑ X ∈ range (min S s + 1),
          if s - X ≤ q - S then
            pack W_E (q - s + 1) (fun E => ∑ eB ∈ range (S - X + 1),
              if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0)
          else 0) =
          ∑ X ∈ (range (min S s + 1)).filter (fun X => xLo ≤ X ∧ X ≤ xHi),
            if s - X ≤ q - S then
              pack W_E (q - s + 1) (fun E => ∑ eB ∈ range (S - X + 1),
                if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0)
            else 0 := by
        rw [← sum_filter_add_sum_filter_not (range (min S s + 1)) (fun X => xLo ≤ X ∧ X ≤ xHi)]
        rw [add_eq_left.mpr (sum_eq_zero fun X hX => ?_)]
        simp only [mem_filter] at hX
        split_ifs
        · unfold pack; refine sum_eq_zero fun E _ => ?_
          dsimp only
          rw [sum_eq_zero fun eB _ => by split_ifs; exacts [by rw [hzeroX X hX.1 hX.2 eB, zero_mul], rfl], zero_mul]
        · rfl
      rw [hsub]
      have hxHi_le : xHi ≤ min S s := by
        dsimp only [xHi]; split_ifs
        · exact min_le_right _ _
        · exact le_rfl
      refine sum_nbij' (fun dx => xLo + dx) (fun X => X - xLo) ?_ ?_ ?_ ?_ ?_
      · intro dx hdx; simp only [mem_filter, mem_range] at hdx ⊢; omega
      · intro X hX; simp only [mem_filter, mem_range] at hX ⊢; omega
      · intro dx _; omega
      · intro X hX; simp only [mem_filter] at hX; omega
      · intro dx hdx
        have hdx' : dx < xHi - xLo + 1 := mem_range.mp hdx
        set X := xLo + dx
        have hXS : X ≤ S := by omega
        have hXs : X ≤ s := by omega
        by_cases hsX : s - X ≤ q - S
        · rw [if_pos (Nat.ble_eq.mpr hsX), if_pos hsX, force_eq]
          have hbse := bseTab_nth hK hS2 hS28 ha1 (ha2.trans (min_le_right _ _)) hXS
          have hprem := premTab_nth (go := go) hrem hsX
          by_cases hb0 : Nat.beq (nth 0 (nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2) X) 0 = true
          · rw [if_pos hb0]
            have hbz : pack W_E (S - X + 1) (BSeC w0 S a1 a2 X) = 0 := by
              rw [← hbse, Nat.eq_of_beq_eq_true hb0]
            have hmul0 : pack W_E (S - X + 1) (BSeC w0 S a1 a2 X) * pack W_E ((q - S) - (s - X) + 1) (PremC go (q - S) (s - X)) = 0 := by
              rw [hbz, zero_mul]
            rw [pack_mul_pack_sum] at hmul0
            have hlen : (S - X) + ((q - S) - (s - X)) + 1 = q - s + 1 := by omega
            rw [hlen] at hmul0
            exact hmul0.symm
          · rw [if_neg hb0, hbse, hprem, pack_mul_pack_sum]
            have hlen : (S - X) + ((q - S) - (s - X)) + 1 = q - s + 1 := by omega
            rw [hlen]
        · rw [if_neg (by rw [Nat.ble_eq]; omega), if_neg hsX]
    · rw [if_neg (by rw [Nat.ble_eq]; omega)]
      symm; rw [mul_eq_zero]; right
      refine sum_eq_zero fun X hX => ?_
      split_ifs
      · unfold pack; refine sum_eq_zero fun E _ => ?_
        dsimp only
        rw [sum_eq_zero fun eB _ => by split_ifs; exacts [by rw [hzeroX X hX (by omega) eB, zero_mul], rfl], zero_mul]
      · rfl

theorem csSumQ_eq {K : List (List (List (List ℕ)))} {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hK : KOK 288 28 (fun _ => 2) K w0) {go q : ℕ}
    (hgo : go ≤ 16) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {Al : List (List (List ℕ))} {al : ℕ → ℕ → ℕ → ℕ}
    (hAl : ∀ s ∈ Icc 1 q, ∀ E < q - s + 1, ∀ a < min s 8 + 1, nth 0 (nth [] (nth [] Al s) E) a = al s E a) :
    csSumQ (chT 28) (bseTab (chT 28) (peTab K)) (premTab (chT 28) go) (2 ^ W_E - 1) q Al =
      ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
        WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2 := by
  unfold csSumQ
  rw [sumv_eq]
  refine sum_nbij' (fun s' => s' + 1) (fun s => s - 1)
    (fun s' hs' => by simp only [mem_range, mem_Icc] at hs' ⊢; omega)
    (fun s hs => by simp only [mem_range, mem_Icc] at hs ⊢; omega)
    (fun s' _ => by omega)
    (fun s hs => by simp only [mem_Icc] at hs; omega) ?_
  intro s' hs'
  have hs'lt : s' < q := mem_range.mp hs'
  set s := s' + 1
  have hsIcc : s ∈ Icc 1 q := mem_Icc.mpr ⟨by omega, by omega⟩
  set am := min s 8
  change sumv (am + 1) (fun a1 => sumv (am - a1 + 1) fun da => _) = _
  rw [sumv_eq]
  have hinner : ∀ a1 ∈ range (am + 1),
      (sumv (am - a1 + 1) fun da =>
        let a2 := Nat.add a1 da
        force (sumv (Nat.sub q 1) fun S' =>
          let S := Nat.add S' 2
          let rem := Nat.sub q S
          let cqs := nth 0 (nth [] (chT 28) q) S
          let bsRow := nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2
          let xLo := Nat.add a1 a2
          let xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (Nat.add a1 a2) (min S s) else min S s
          if Nat.ble xLo xHi then
            let inner := sumv (Nat.succ (Nat.sub xHi xLo)) fun dx =>
              let X := Nat.add xLo dx
              if Nat.ble (Nat.sub s X) rem then
                force (nth 0 bsRow X) fun b =>
                if Nat.beq b 0 then 0 else Nat.mul b (nth 0 (nth [] (premTab (chT 28) go) rem) (Nat.sub s X))
              else 0
            Nat.mul cqs inner
          else 0) fun polyW =>
        if Nat.beq polyW 0 then 0 else
          let mult := if Nat.beq a1 a2 then 1 else 2
          force1 (unpackW W_E (2 ^ W_E - 1) (Nat.succ (Nat.sub q s)) polyW) fun ws =>
          let sRow := nth [] Al s
          let acc := sumv (Nat.succ (Nat.sub q s)) fun E =>
            force (nth 0 ws E) fun w =>
            if Nat.beq w 0 then 0 else
              let eRow := nth [] sRow E
              Nat.mul w (Nat.mul (nth 0 eRow a1) (nth 0 eRow a2))
          Nat.mul mult acc) =
      ∑ a2 ∈ Icc a1 am, (if a1 = a2 then 1 else 2) *
        ∑ E ∈ range (q - s + 1), WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2 := fun a1 ha1 => by
    have ha1lt : a1 < am + 1 := mem_range.mp ha1
    rw [sumv_eq]
    refine sum_nbij' (fun da => a1 + da) (fun a2 => a2 - a1)
      (fun da hda => by simp only [mem_range, mem_Icc] at hda ⊢; omega)
      (fun a2 ha2 => by simp only [mem_range, mem_Icc] at ha2 ⊢; omega)
      (fun da _ => by omega)
      (fun a2 ha2 => by simp only [mem_Icc] at ha2; omega) ?_
    intro da hda
    have hdalt : da < am - a1 + 1 := mem_range.mp hda
    set a2 := a1 + da
    have ha12 : a1 ≤ a2 := by omega
    have ha2le : a2 ≤ min s 8 := by omega
    rw [force_eq]
    have hpw : (sumv (Nat.sub q 1) fun S' =>
        let S := Nat.add S' 2
        let rem := Nat.sub q S
        let cqs := nth 0 (nth [] (chT 28) q) S
        let bsRow := nth [] (nth [] (nth [] (bseTab (chT 28) (peTab K)) S) a1) a2
        let xLo := Nat.add a1 a2
        let xHi := if cond (Nat.ble a1 7) (Nat.ble a2 7) false then min (Nat.add a1 a2) (min S s) else min S s
        if Nat.ble xLo xHi then
          let inner := sumv (Nat.succ (Nat.sub xHi xLo)) fun dx =>
            let X := Nat.add xLo dx
            if Nat.ble (Nat.sub s X) rem then
              force (nth 0 bsRow X) fun b =>
              if Nat.beq b 0 then 0 else Nat.mul b (nth 0 (nth [] (premTab (chT 28) go) rem) (Nat.sub s X))
            else 0
          Nat.mul cqs inner
        else 0) = pack W_E (q - s + 1) (WCoef w0 go q s a1 a2) :=
      polyW_eq hK hq2 hq28 (by omega) (by omega) ha12 ha2le
    have ha2eq : Nat.add a1 da = a2 := rfl
    rw [ha2eq]
    rw [hpw]
    by_cases hpz : Nat.beq (pack W_E (q - s + 1) (WCoef w0 go q s a1 a2)) 0 = true
    · rw [if_pos hpz]
      have hpk0 : pack W_E (q - s + 1) (WCoef w0 go q s a1 a2) = 0 := Nat.eq_of_beq_eq_true hpz
      have hwc0 : ∀ E ∈ range (q - s + 1), WCoef w0 go q s a1 a2 E = 0 := fun E hE => by
        have hlt : ∀ j < q - s + 1, WCoef w0 go q s a1 a2 j < 2 ^ W_E := fun j _ => WCoef_lt hK hgo hq28
        have hsl := slot_pack hlt (mem_range.mp hE)
        rw [hpk0] at hsl; unfold slot at hsl; rw [Nat.zero_div, Nat.zero_mod] at hsl
        exact hsl.symm
      symm; rw [mul_eq_zero]; right
      exact sum_eq_zero fun E hE => by rw [hwc0 E hE, zero_mul, zero_mul]
    · rw [if_neg hpz, force1_eq]
      dsimp only
      rw [sumv_eq]
      have hmult : (if Nat.beq a1 a2 = true then 1 else 2) = if a1 = a2 then 1 else 2 := by
        by_cases h : a1 = a2 <;> simp [h]
      change (if Nat.beq a1 a2 = true then 1 else 2) * _ = _
      rw [hmult]; congr 1
      refine sum_congr rfl fun E hE => ?_
      have hElt : E < q - s + 1 := mem_range.mp hE
      rw [force_eq]
      have hunp : nth 0 (unpackW W_E (2 ^ W_E - 1) (q - s + 1) (pack W_E (q - s + 1) (WCoef w0 go q s a1 a2))) E =
          WCoef w0 go q s a1 a2 E := by
        rw [unpackW_eq, nth_rl 0 _ hElt]
        exact slot_pack (fun j _ => WCoef_lt hK hgo hq28) hElt
      change (if Nat.beq (nth 0 (unpackW W_E (2 ^ W_E - 1) (Nat.succ (Nat.sub q s)) (pack W_E (q - s + 1) (WCoef w0 go q s a1 a2))) E) 0 then 0 else _) = _
      simp only [Nat.sub_eq, Nat.succ_eq_add_one, Nat.mul_eq]
      rw [hunp]
      by_cases hw0 : Nat.beq (WCoef w0 go q s a1 a2 E) 0 = true
      · rw [if_pos hw0, Nat.eq_of_beq_eq_true hw0, zero_mul, zero_mul]
      · rw [if_neg hw0, hAl s hsIcc E hElt a1 (by omega), hAl s hsIcc E hElt a2 (by omega), mul_assoc]
  rw [sum_congr rfl hinner]
  -- Symmetrize triangular sum over `a1 ≤ a2 ≤ am` into full square `range (am + 1) × range (am + 1)`
  have hsym : ∀ F : ℕ → ℕ → ℕ, (∀ a1 a2, F a1 a2 = F a2 a1) →
      (∑ a1 ∈ range (am + 1), ∑ a2 ∈ Icc a1 am, (if a1 = a2 then 1 else 2) * F a1 a2) =
      ∑ a1 ∈ range (am + 1), ∑ a2 ∈ range (am + 1), F a1 a2 := fun F hF => by
    have hsplit : ∀ a1 ∈ range (am + 1),
        (∑ a2 ∈ range (am + 1), F a1 a2) =
          (∑ a2 ∈ range a1, F a1 a2) + F a1 a1 + ∑ a2 ∈ Ioc a1 am, F a1 a2 := fun a1 ha1 => by
      have ha1' : a1 < am + 1 := mem_range.mp ha1
      have h1 : range (am + 1) = range a1 ∪ Icc a1 am := by
        ext x; simp only [mem_union, mem_range, mem_Icc]; omega
      have hd1 : Disjoint (range a1) (Icc a1 am) := disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_range, mem_Icc] at hx1 hx2; omega
      have h2 : Icc a1 am = insert a1 (Ioc a1 am) := by
        ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
      have hni : a1 ∉ Ioc a1 am := by simp
      rw [h1, sum_union hd1, h2, sum_insert hni, add_assoc]
    have htri : ∀ a1 ∈ range (am + 1),
        (∑ a2 ∈ Icc a1 am, (if a1 = a2 then 1 else 2) * F a1 a2) =
          F a1 a1 + 2 * ∑ a2 ∈ Ioc a1 am, F a1 a2 := fun a1 ha1 => by
      have ha1' : a1 < am + 1 := mem_range.mp ha1
      have h2 : Icc a1 am = insert a1 (Ioc a1 am) := by
        ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
      have hni : a1 ∉ Ioc a1 am := by simp
      rw [h2, sum_insert hni, if_pos rfl, one_mul, mul_sum]
      congr 1; refine sum_congr rfl fun a2 ha2 => ?_
      simp only [mem_Ioc] at ha2; rw [if_neg (by omega)]
    have hlow : (∑ a1 ∈ range (am + 1), ∑ a2 ∈ range a1, F a1 a2) =
        ∑ a1 ∈ range (am + 1), ∑ a2 ∈ Ioc a1 am, F a1 a2 := by
      have hs1 := Finset.sum_sigma' (range (am + 1)) (fun a1 => range a1) F
      have hs2 := Finset.sum_sigma' (range (am + 1)) (fun a1 => Ioc a1 am) F
      rw [hs1, hs2]
      refine sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [mem_sigma, mem_range, mem_Ioc] at hp ⊢; omega
      · intro p hp; simp only [mem_sigma, mem_range, mem_Ioc] at hp ⊢; omega
      · intro _ _; rfl
      · intro _ _; rfl
      · intro p _; exact hF p.1 p.2
    rw [sum_congr rfl htri, sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, hlow]
    ring
  rw [hsym (fun a1 a2 => ∑ E ∈ range (q - s + 1), WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2)
    (fun a1 a2 => sum_congr rfl fun E _ => by rw [WCoef_symm]; ring)]
  -- Swap `E` to the outside
  calc (∑ a1 ∈ range (am + 1), ∑ a2 ∈ range (am + 1), ∑ E ∈ range (q - s + 1), WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2)
      = ∑ a1 ∈ range (am + 1), ∑ E ∈ range (q - s + 1), ∑ a2 ∈ range (am + 1), WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2 :=
        sum_congr rfl fun a1 _ => sum_comm
    _ = ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (am + 1), ∑ a2 ∈ range (am + 1), WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2 :=
        sum_comm

end Part3E

section Part3F
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT chT_nth midW run1 OP12 ON12 ot1 nth_rl bN bN_ok)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

theorem sc8_scE_lt16 (a : ℕ) (f : ℚ) : sc8 (scE 255) a f < 16 := by
  unfold sc8 scE; split_ifs <;> omega

theorem lw0_beta_bound {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hLaw : ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16),
      g = 1 ∨ g = 2 → ∀ s ≤ 28, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
      lwG dg0 1 (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ w0 s (g - 1) x e d)
    {Z : Type} [Fintype Z] [DecidableEq Z] {s1 x1 e1 : ℕ}
    (hs1 : s1 ≤ 28) (hZ : Fintype.card Z = s1) (hxe : x1 + e1 ≤ s1) (l0 : L16) :
    (umean (Z → L16) fun r => umean (↥(univ : Finset Z) → Om0) fun v =>
      if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 then
        fr4 dg0 univ l0 r v * (beta0Val (sc8 (scE 255) (Fintype.card Z) (fr4 dg0 univ l0 r v)) : ℚ)
      else 0) * (16 ^ s1 * 2 ^ 32) ≤ (L0B w0 s1 x1 e1 : ℚ) := by
  have hpart : ∀ (r : Z → L16) (v : ↥(univ : Finset Z) → Om0),
      (if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 then
        fr4 dg0 univ l0 r v * (beta0Val (sc8 (scE 255) (Fintype.card Z) (fr4 dg0 univ l0 r v)) : ℚ)
      else 0) ≤
      ∑ d ∈ range 16, (beta0Val d : ℚ) *
        (if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 ∧ sc8 (scE 255) (univ : Finset Z).card (fr4 dg0 univ l0 r v) = d
         then fa8 dg0 1 univ l0 r v else 0) := fun r v => by
    set d' := sc8 (scE 255) (Fintype.card Z) (fr4 dg0 univ l0 r v)
    have hd' : d' < 16 := sc8_scE_lt16 _ _
    rw [sum_eq_single_of_mem d' (mem_range.mpr hd') (fun d _ hne => by
      have : sc8 (scE 255) (univ : Finset Z).card (fr4 dg0 univ l0 r v) = d' := by rw [card_univ]
      rw [this, if_neg (by tauto), mul_zero])]
    have hcu : sc8 (scE 255) (univ : Finset Z).card (fr4 dg0 univ l0 r v) = d' := by rw [card_univ]
    rw [hcu]
    by_cases hcond : hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1
    · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2, rfl⟩, mul_comm]
      have hge := (fa8_ge dg0 1 (univ : Finset Z) l0 r v).1
      rw [pow_one] at hge
      exact mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
    · rw [if_neg hcond, if_neg (by tauto), mul_zero]
  have h1 : (umean (Z → L16) fun r => umean (↥(univ : Finset Z) → Om0) fun v =>
      if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 then
        fr4 dg0 univ l0 r v * (beta0Val (sc8 (scE 255) (Fintype.card Z) (fr4 dg0 univ l0 r v)) : ℚ)
      else 0) ≤
      ∑ d ∈ range 16, (beta0Val d : ℚ) * lwG dg0 1 (scE 255) 4 (0 : Fin 1) Z l0 x1 e1 d := by
    refine (umean_mono fun r => umean_mono fun v => hpart r v).trans (le_of_eq ?_)
    have hsum1 : ∀ r, umean (↥(univ : Finset Z) → Om0) (fun v => ∑ d ∈ range 16, (beta0Val d : ℚ) *
        (if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 ∧ sc8 (scE 255) (univ : Finset Z).card (fr4 dg0 univ l0 r v) = d
         then fa8 dg0 1 univ l0 r v else 0)) =
        ∑ d ∈ range 16, (beta0Val d : ℚ) * umean (↥(univ : Finset Z) → Om0) (fun v =>
          if hs univ {l0} r = x1 ∧ hs univ (Ex 4 l0) r = e1 ∧ sc8 (scE 255) (univ : Finset Z).card (fr4 dg0 univ l0 r v) = d
          then fa8 dg0 1 univ l0 r v else 0) := fun r => by
      rw [umean_sum]; exact sum_congr rfl fun d _ => umean_mul_left _ _
    simp_rw [hsum1]
    rw [umean_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [umean_mul_left]; congr 1
    unfold lwG lwU
    have huniq : ∀ c : Z → Fin 1, (univ.filter fun i : Z => c i = 0) = univ := fun c => by
      ext i; simp [Fin.eq_zero (c i)]
    symm
    refine (umean_congr fun c => ?_).trans (umean_const _ _)
    have hM := huniq c
    generalize (univ.filter fun i : Z => c i = 0) = M at hM ⊢
    subst hM; rfl
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [sum_mul]; unfold L0B; push_cast
  refine sum_le_sum fun d _ => ?_
  have hl := hLaw (0 : Fin 1) Z l0 (Or.inl rfl) s1 hs1 hZ x1 e1 hxe d
  rw [show (1 : ℕ) - 1 = 0 by decide] at hl
  calc (beta0Val d : ℚ) * lwG dg0 1 (scE 255) 4 (0 : Fin 1) Z l0 x1 e1 d * (16 ^ s1 * 2 ^ 32)
      = (lwG dg0 1 (scE 255) 4 (0 : Fin 1) Z l0 x1 e1 d * (16 ^ s1 * 2 ^ 32)) * (beta0Val d : ℚ) := by ring
    _ ≤ (w0 s1 0 x1 e1 d : ℚ) * (beta0Val d : ℚ) := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)

/-- Multinomial 3-class count on `S : Finset I`. -/
theorem card_three_class {I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
    (P1 P2 : Finset A) (hdisj : Disjoint P1 P2) :
    ∀ (S : Finset I) (c1 c2 : ℕ),
      (univ.filter fun f : S → A =>
        (univ.filter fun i : S => f i ∈ P1).card = c1 ∧
        (univ.filter fun i : S => f i ∈ P2).card = c2).card =
      if c1 + c2 ≤ S.card then
        S.card.choose c1 * (S.card - c1).choose c2 * P1.card ^ c1 * P2.card ^ c2 * (Fintype.card A - P1.card - P2.card) ^ (S.card - c1 - c2)
      else 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c1 c2
    have hcard : (∅ : Finset I).card = 0 := card_empty
    by_cases h0 : c1 = 0 ∧ c2 = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [if_neg (by omega)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f _ ⟨h1, h2⟩
      have : (univ.filter fun i : (∅ : Finset I) => f i ∈ P1).card = 0 := by simp
      have : (univ.filter fun i : (∅ : Finset I) => f i ∈ P2).card = 0 := by simp
      omega
  | @insert a S ha ih =>
    intro c1 c2
    let e : (↥(insert a S) → A) ≃ A × (↥S → A) :=
      { toFun := fun f => (f ⟨a, mem_insert_self a S⟩, fun i => f ⟨i.val, mem_insert_of_mem i.prop⟩)
        invFun := fun p i => if h : i.val = a then p.1 else p.2 ⟨i.val, (mem_insert.mp i.prop).resolve_left h⟩
        left_inv := fun f => by funext ⟨x, hx⟩; by_cases h : x = a <;> simp [h]
        right_inv := fun ⟨x, g⟩ => by
          refine Prod.ext (by simp) (funext fun ⟨y, hy⟩ => ?_)
          have hne : y ≠ a := fun h => ha (h ▸ hy); simp [hne] }
    have hcnt : ∀ (P : Finset A) (f : ↥(insert a S) → A),
        (univ.filter fun i : ↥(insert a S) => f i ∈ P).card =
          (if (e f).1 ∈ P then 1 else 0) + (univ.filter fun i : ↥S => (e f).2 i ∈ P).card := fun P f => by
      let a0 : ↥(insert a S) := ⟨a, mem_insert_self a S⟩
      have hsplit : (univ : Finset ↥(insert a S)) =
          insert a0 (univ.map ⟨fun i : ↥S => ⟨i.val, mem_insert_of_mem i.prop⟩, fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
        ext ⟨x, hx⟩; simp only [mem_univ, mem_insert, mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
        rcases mem_insert.mp hx with rfl | hS
        · left; rfl
        · right; exact ⟨⟨x, hS⟩, rfl⟩
      have hna : a0 ∉ univ.map ⟨fun i : ↥S => ⟨i.val, mem_insert_of_mem i.prop⟩, fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩ := by
        simp only [mem_map, mem_univ, true_and, not_exists]
        intro ⟨x, hx⟩ heq
        have hx' : x = a := congrArg Subtype.val heq
        exact ha (hx' ▸ hx)
      rw [hsplit, filter_insert]
      have hm : (univ.map ⟨fun i : ↥S => ⟨i.val, mem_insert_of_mem i.prop⟩, fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩).filter (fun i => f i ∈ P) =
          (univ.filter fun i : ↥S => (e f).2 i ∈ P).map ⟨fun i : ↥S => ⟨i.val, mem_insert_of_mem i.prop⟩, fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩ := by
        ext ⟨x, hx⟩
        simp only [mem_filter, mem_map, mem_univ, true_and, e, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨⟨y, hy⟩, heq⟩, hfx⟩
          have hyx : y = x := congrArg Subtype.val heq
          subst hyx; exact ⟨⟨y, hy⟩, hfx, heq⟩
        · rintro ⟨⟨y, hy⟩, hfy, heq⟩
          have hyx : y = x := congrArg Subtype.val heq
          subst hyx; exact ⟨⟨⟨y, hy⟩, heq⟩, hfy⟩
      by_cases hmem : f a0 ∈ P
      · rw [if_pos hmem, card_insert_of_notMem (fun h => hna (mem_filter.mp h).1), hm, card_map]
        change _ = (if f a0 ∈ P then 1 else 0) + _; rw [if_pos hmem]; omega
      · rw [if_neg hmem, hm, card_map]
        change _ = (if f a0 ∈ P then 1 else 0) + _; rw [if_neg hmem]; omega
    have hbij : (univ.filter fun f : ↥(insert a S) → A =>
          (univ.filter fun i : ↥(insert a S) => f i ∈ P1).card = c1 ∧
          (univ.filter fun i : ↥(insert a S) => f i ∈ P2).card = c2).card =
        (univ.filter fun p : A × (↥S → A) =>
          (if p.1 ∈ P1 then 1 else 0) + (univ.filter fun i : ↥S => p.2 i ∈ P1).card = c1 ∧
          (if p.1 ∈ P2 then 1 else 0) + (univ.filter fun i : ↥S => p.2 i ∈ P2).card = c2).card := by
      refine Finset.card_bij (fun f _ => e f) (fun f hf => ?_) (fun f g _ _ h => e.injective h) (fun p hp => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hf ⊢
        rw [← hcnt P1 f, ← hcnt P2 f]; exact hf
      · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        rw [hcnt P1, hcnt P2, e.apply_symm_apply]; exact hp
    rw [hbij]
    set P3 : Finset A := (P1 ∪ P2)ᶜ
    have hP3 : P3.card = Fintype.card A - P1.card - P2.card := by
      rw [card_compl, card_union_of_disjoint hdisj]; omega
    have hpartA : ∀ x : A, (x ∈ P1) ∨ (x ∈ P2) ∨ (x ∈ P3) := fun x => by
      by_cases h1 : x ∈ P1
      · exact Or.inl h1
      · by_cases h2 : x ∈ P2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by simp [P3, h1, h2]))
    have hsum : (univ.filter fun p : A × (S → A) =>
          (if p.1 ∈ P1 then 1 else 0) + (univ.filter fun i : S => p.2 i ∈ P1).card = c1 ∧
          (if p.1 ∈ P2 then 1 else 0) + (univ.filter fun i : S => p.2 i ∈ P2).card = c2).card =
        (if 1 ≤ c1 then P1.card * (univ.filter fun g : S → A =>
          (univ.filter fun i : S => g i ∈ P1).card = c1 - 1 ∧
          (univ.filter fun i : S => g i ∈ P2).card = c2).card else 0) +
        (if 1 ≤ c2 then P2.card * (univ.filter fun g : S → A =>
          (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
          (univ.filter fun i : S => g i ∈ P2).card = c2 - 1).card else 0) +
        P3.card * (univ.filter fun g : S → A =>
          (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
          (univ.filter fun i : S => g i ∈ P2).card = c2).card := by
      have hF : (univ.filter fun p : A × (S → A) =>
            (if p.1 ∈ P1 then 1 else 0) + (univ.filter fun i : S => p.2 i ∈ P1).card = c1 ∧
            (if p.1 ∈ P2 then 1 else 0) + (univ.filter fun i : S => p.2 i ∈ P2).card = c2).card =
          ∑ x : A, (univ.filter fun g : S → A =>
            (if x ∈ P1 then 1 else 0) + (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
            (if x ∈ P2 then 1 else 0) + (univ.filter fun i : S => g i ∈ P2).card = c2).card := by
        rw [card_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => (card_filter _ _).symm
      rw [hF]
      have huniv : (univ : Finset A) = P1 ∪ P2 ∪ P3 := by
        ext x; simp only [mem_univ, mem_union, true_iff]; rcases hpartA x with h | h | h <;> tauto
      have hd12 : Disjoint P1 P2 := hdisj
      have hd123 : Disjoint (P1 ∪ P2) P3 := disjoint_compl_right
      rw [huniv, sum_union hd123, sum_union hd12]
      congr 1; congr 1
      · have h1 : ∀ x ∈ P1, (univ.filter fun g : S → A =>
            (if x ∈ P1 then 1 else 0) + (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
            (if x ∈ P2 then 1 else 0) + (univ.filter fun i : S => g i ∈ P2).card = c2).card =
            if 1 ≤ c1 then (univ.filter fun g : S → A =>
              (univ.filter fun i : S => g i ∈ P1).card = c1 - 1 ∧
              (univ.filter fun i : S => g i ∈ P2).card = c2).card else 0 := fun x hx => by
          have hx2 : x ∉ P2 := disjoint_left.mp hdisj hx
          simp only [hx, hx2, ↓reduceIte, zero_add]
          by_cases hc1 : 1 ≤ c1
          · rw [if_pos hc1]; congr 1; ext g; simp only [mem_filter, mem_univ, true_and]; omega
          · rw [if_neg hc1, card_eq_zero, filter_eq_empty_iff]; intro g _; omega
        rw [sum_congr rfl h1, sum_const, smul_eq_mul]; split_ifs <;> simp
      · have h2 : ∀ x ∈ P2, (univ.filter fun g : S → A =>
            (if x ∈ P1 then 1 else 0) + (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
            (if x ∈ P2 then 1 else 0) + (univ.filter fun i : S => g i ∈ P2).card = c2).card =
            if 1 ≤ c2 then (univ.filter fun g : S → A =>
              (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
              (univ.filter fun i : S => g i ∈ P2).card = c2 - 1).card else 0 := fun x hx => by
          have hx1 : x ∉ P1 := disjoint_right.mp hdisj hx
          simp only [hx, hx1, ↓reduceIte, zero_add]
          by_cases hc2 : 1 ≤ c2
          · rw [if_pos hc2]; congr 1; ext g; simp only [mem_filter, mem_univ, true_and]; omega
          · rw [if_neg hc2, card_eq_zero, filter_eq_empty_iff]; intro g _; omega
        rw [sum_congr rfl h2, sum_const, smul_eq_mul]; split_ifs <;> simp
      · have h3 : ∀ x ∈ P3, (univ.filter fun g : S → A =>
            (if x ∈ P1 then 1 else 0) + (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
            (if x ∈ P2 then 1 else 0) + (univ.filter fun i : S => g i ∈ P2).card = c2).card =
            (univ.filter fun g : S → A =>
              (univ.filter fun i : S => g i ∈ P1).card = c1 ∧
              (univ.filter fun i : S => g i ∈ P2).card = c2).card := fun x hx => by
          have hx1 : x ∉ P1 := fun h => by simp [P3, h] at hx
          have hx2 : x ∉ P2 := fun h => by simp [P3, h] at hx
          simp only [hx1, hx2, ↓reduceIte, zero_add]
        rw [sum_congr rfl h3, sum_const, smul_eq_mul]
    rw [hsum, card_insert_of_notMem ha, hP3]
    set n := S.card
    set p1 := P1.card; set p2 := P2.card; set p3 := Fintype.card A - P1.card - P2.card
    rw [ih (c1 - 1) c2, ih c1 (c2 - 1), ih c1 c2]
    -- Pascal identity for multinomial coefficients: (n+1)! / (c1! c2! c3!)
    by_cases hle : c1 + c2 ≤ n + 1
    · rw [if_pos hle]
      -- Case split on c1 = 0, c2 = 0, c1 + c2 = n + 1
      have hpas : ∀ m k, (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := fun m k => Nat.choose_succ_succ m k
      have hId : ∀ (a b c : ℕ), a + b + c = n + 1 →
          (if 1 ≤ a then p1 * (if a - 1 + b ≤ n then n.choose (a - 1) * (n - (a - 1)).choose b * p1 ^ (a - 1) * p2 ^ b * p3 ^ (n - (a - 1) - b) else 0) else 0) +
          (if 1 ≤ b then p2 * (if a + (b - 1) ≤ n then n.choose a * (n - a).choose (b - 1) * p1 ^ a * p2 ^ (b - 1) * p3 ^ (n - a - (b - 1)) else 0) else 0) +
          p3 * (if a + b ≤ n then n.choose a * (n - a).choose b * p1 ^ a * p2 ^ b * p3 ^ (n - a - b) else 0) =
          (n + 1).choose a * (n + 1 - a).choose b * p1 ^ a * p2 ^ b * p3 ^ c := fun a b c habc => by
        cases a with
        | zero =>
          simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, zero_add, Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_zero]
          cases b with
          | zero =>
            simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, zero_add, Nat.zero_le, Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_zero]
            have hc : c = n + 1 := by omega
            rw [hc, pow_succ']
          | succ b' =>
            simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, mul_one]
            have hle1 : b' ≤ n := by omega
            rw [if_pos hle1]
            by_cases hle2 : b' + 1 ≤ n
            · rw [if_pos hle2, hpas n b']
              have he1 : n - b' = c := by omega
              have he2 : n - (b' + 1) + 1 = c := by omega
              rw [he1, show p3 * (n.choose (b' + 1) * p2 ^ (b' + 1) * p3 ^ (n - (b' + 1))) = n.choose (b' + 1) * p2 ^ (b' + 1) * (p3 * p3 ^ (n - (b' + 1))) by ring,
                ← pow_succ', he2, show p2 * (n.choose b' * p2 ^ b' * p3 ^ c) = n.choose b' * (p2 * p2 ^ b') * p3 ^ c by ring, ← pow_succ']
              ring
            · rw [if_neg hle2, mul_zero, add_zero]
              have hb : b' = n := by omega
              have hc : c = 0 := by omega
              rw [hb, hc, Nat.choose_self, Nat.choose_self, Nat.sub_self, pow_zero, pow_succ']; ring
        | succ a' =>
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
          have hleA : a' + b ≤ n := by omega
          rw [if_pos hleA]
          cases b with
          | zero =>
            simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, add_zero, Nat.choose_zero_right, mul_one, pow_zero, Nat.sub_zero]
            by_cases hleC : a' + 1 ≤ n
            · rw [if_pos hleC, hpas n a']
              have he1 : n - a' = c := by omega
              have he2 : n - (a' + 1) + 1 = c := by omega
              rw [he1, show p3 * (n.choose (a' + 1) * p1 ^ (a' + 1) * p3 ^ (n - (a' + 1))) = n.choose (a' + 1) * p1 ^ (a' + 1) * (p3 * p3 ^ (n - (a' + 1))) by ring,
                ← pow_succ', he2, show p1 * (n.choose a' * p1 ^ a' * p3 ^ c) = n.choose a' * (p1 * p1 ^ a') * p3 ^ c by ring, ← pow_succ']
              ring
            · rw [if_neg hleC, mul_zero, add_zero]
              have ha' : a' = n := by omega
              have hc : c = 0 := by omega
              rw [ha', hc, Nat.choose_self, Nat.choose_self, Nat.sub_self, pow_zero, pow_succ']; ring
          | succ b' =>
            simp only [Nat.succ_pos, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
            have hleB : a' + 1 + b' ≤ n := by omega
            rw [if_pos hleB]
            have h1 : n - a' - (b' + 1) = c := by omega
            have h2 : n - (a' + 1) - b' = c := by omega
            have hchoose : n.choose a' * (n - a').choose (b' + 1) + n.choose (a' + 1) * (n - (a' + 1)).choose b' +
                (if a' + 1 + (b' + 1) ≤ n then n.choose (a' + 1) * (n - (a' + 1)).choose (b' + 1) else 0) =
                (n + 1).choose (a' + 1) * (n + 1 - (a' + 1)).choose (b' + 1) := by
              have hrem : n + 1 - (a' + 1) = n - a' := by omega
              rw [hrem, hpas n a', add_mul, add_assoc]
              congr 1
              by_cases hC : a' + 1 + (b' + 1) ≤ n
              · rw [if_pos hC, ← mul_add]
                congr 1
                have hn : n - a' = (n - (a' + 1)) + 1 := by omega
                rw [hn, hpas]
              · rw [if_neg hC, add_zero]
                have hn : n - a' = b' + 1 := by omega
                have hn2 : n - (a' + 1) = b' := by omega
                rw [hn, hn2, Nat.choose_self, Nat.choose_self]
            by_cases hC : a' + 1 + (b' + 1) ≤ n
            · rw [if_pos hC] at hchoose ⊢
              have h3 : n - (a' + 1) - (b' + 1) + 1 = c := by omega
              rw [h1, h2]
              calc p1 * (n.choose a' * (n - a').choose (b' + 1) * p1 ^ a' * p2 ^ (b' + 1) * p3 ^ c) +
                    p2 * (n.choose (a' + 1) * (n - (a' + 1)).choose b' * p1 ^ (a' + 1) * p2 ^ b' * p3 ^ c) +
                    p3 * (n.choose (a' + 1) * (n - (a' + 1)).choose (b' + 1) * p1 ^ (a' + 1) * p2 ^ (b' + 1) * p3 ^ (n - (a' + 1) - (b' + 1)))
                  = n.choose a' * (n - a').choose (b' + 1) * (p1 * p1 ^ a') * p2 ^ (b' + 1) * p3 ^ c +
                    n.choose (a' + 1) * (n - (a' + 1)).choose b' * p1 ^ (a' + 1) * (p2 * p2 ^ b') * p3 ^ c +
                    n.choose (a' + 1) * (n - (a' + 1)).choose (b' + 1) * p1 ^ (a' + 1) * p2 ^ (b' + 1) * (p3 * p3 ^ (n - (a' + 1) - (b' + 1))) := by ring
                _ = (n.choose a' * (n - a').choose (b' + 1) + n.choose (a' + 1) * (n - (a' + 1)).choose b' +
                      n.choose (a' + 1) * (n - (a' + 1)).choose (b' + 1)) * p1 ^ (a' + 1) * p2 ^ (b' + 1) * p3 ^ c := by
                    rw [← pow_succ', ← pow_succ', ← pow_succ', h3]; ring
                _ = (n + 1).choose (a' + 1) * (n + 1 - (a' + 1)).choose (b' + 1) * p1 ^ (a' + 1) * p2 ^ (b' + 1) * p3 ^ c := by rw [hchoose]
            · rw [if_neg hC] at hchoose ⊢
              rw [h1, h2, mul_zero, add_zero]
              calc p1 * (n.choose a' * (n - a').choose (b' + 1) * p1 ^ a' * p2 ^ (b' + 1) * p3 ^ c) +
                    p2 * (n.choose (a' + 1) * (n - (a' + 1)).choose b' * p1 ^ (a' + 1) * p2 ^ b' * p3 ^ c)
                  = n.choose a' * (n - a').choose (b' + 1) * (p1 * p1 ^ a') * p2 ^ (b' + 1) * p3 ^ c +
                    n.choose (a' + 1) * (n - (a' + 1)).choose b' * p1 ^ (a' + 1) * (p2 * p2 ^ b') * p3 ^ c := by ring
                _ = (n.choose a' * (n - a').choose (b' + 1) + n.choose (a' + 1) * (n - (a' + 1)).choose b') * p1 ^ (a' + 1) * p2 ^ (b' + 1) * p3 ^ c := by
                    rw [← pow_succ', ← pow_succ']; ring
                _ = (n + 1).choose (a' + 1) * (n + 1 - (a' + 1)).choose (b' + 1) * p1 ^ (a' + 1) * p2 ^ (b' + 1) * p3 ^ c := by
                    rw [← add_zero (n.choose a' * _ + _), hchoose]
      exact hId c1 c2 (n + 1 - c1 - c2) (by omega)
    · rw [if_neg hle]
      have h1 : ¬ (c1 - 1 + c2 ≤ n) ∨ ¬ (1 ≤ c1) := by omega
      have h2 : ¬ (c1 + (c2 - 1) ≤ n) ∨ ¬ (1 ≤ c2) := by omega
      have h3 : ¬ (c1 + c2 ≤ n) := by omega
      rw [if_neg h3, mul_zero, add_zero]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Count of disjoint `(G1, G2)` pairs of sizes `(s1, s2)` in `I`. -/
theorem card_disjoint_pairs {I : Type} [Fintype I] [DecidableEq I] {q s1 s2 : ℕ}
    (hI : Fintype.card I = q) (hS : s1 + s2 ≤ q) :
    ((univ : Finset (Finset I × Finset I)).filter fun p =>
      Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = s2).card =
    q.choose (s1 + s2) * (s1 + s2).choose s1 := by
  have h1 : ((univ : Finset (Finset I × Finset I)).filter fun p =>
        Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = s2).card =
      (((univ : Finset I).powersetCard (s1 + s2)).sigma fun U => U.powersetCard s1).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_) (fun x hx => ?_)
    · simp only [mem_filter, mem_univ, true_and, mem_sigma, mem_powersetCard] at hp ⊢
      exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint hp.1, hp.2.1, hp.2.2]⟩, subset_union_left, hp.2.1⟩
    · simp only [mem_filter, mem_univ, true_and] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hu, h1⟩ := heq
      have h2 : p1.2 = p2.2 := by
        rw [← union_sdiff_cancel_left hp1.1, ← union_sdiff_cancel_left hp2.1, hu, h1]
      exact Prod.ext h1 h2
    · simp only [mem_sigma, mem_powersetCard] at hx
      refine ⟨(x.2, x.1 \ x.2), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨disjoint_sdiff_self_right, hx.2.2, by rw [card_sdiff_of_subset hx.2.1, hx.1.2, hx.2.2]; omega⟩
      · exact Sigma.ext (union_sdiff_of_subset hx.2.1) (heq_of_eq rfl)
  rw [h1, card_sigma]
  have hcon : ∀ U ∈ (univ : Finset I).powersetCard (s1 + s2), (U.powersetCard s1).card = (s1 + s2).choose s1 := fun U hU => by
    rw [card_powersetCard, (mem_powersetCard.mp hU).2]
  rw [sum_congr rfl hcon, sum_const, smul_eq_mul, card_powersetCard, card_univ, hI]

end Part3F

section Part3G
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset funProdEquiv)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum cv cv_mid cv_le conv)
open P512S (sc8 cdv le_cdv slot slot_pack rl rl_congr rl_succ at3 force3_eq)
open PWS (scQ)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  sumv sumv_eq force4 force4_eq chT chT_nth midW run1 OP12 ON12 ot1 nth_rl bN bN_ok)
open PWE (mB okB KB28 KB28c JA28 JA28c lw1_ex lw0_ex eq4_ok wVal T0_0 T0_1 BS0 BS1 D_FRAC At1
  midW_ok run1_ok at2_0 rk1 Th1 S1 X1 X1_nn X2_nn
  NB17 NB17a NB18 NB18a NB19 NB19a NB20 NB20a NB21 NB21a NB22 NB22a NB23 NB23a NB24 NB24a
  NB25 NB25a NB26 NB26a NB27 NB27a NB28 NB28a)

attribute [local instance 10] Classical.propDecidable

/-- Split `I → A` across disjoint `G1`, `G2`, and `R = (G1 ∪ G2)ᶜ`. -/
def e3_split {I A : Type} [Fintype I] [DecidableEq I] {G1 G2 : Finset I} (hdisj : Disjoint G1 G2) :
    (I → A) ≃ (↥G1 → A) × (↥G2 → A) × (↥(G1 ∪ G2)ᶜ → A) where
  toFun f := (fun i => f i.val, fun i => f i.val, fun i => f i.val)
  invFun p i :=
    if h1 : i ∈ G1 then p.1 ⟨i, h1⟩
    else if h2 : i ∈ G2 then p.2.1 ⟨i, h2⟩
    else p.2.2 ⟨i, mem_compl.mpr (by simp [h1, h2])⟩
  left_inv f := by funext i; by_cases h1 : i ∈ G1 <;> by_cases h2 : i ∈ G2 <;> simp [h1, h2]
  right_inv := fun ⟨f1, f2, f3⟩ => by
    refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi]) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_))
    · have h1 : i ∉ G1 := disjoint_right.mp hdisj hi
      simp [h1, hi]
    · have h12 := mem_compl.mp hi
      have h1 : i ∉ G1 := fun h => h12 (mem_union_left _ h)
      have h2 : i ∉ G2 := fun h => h12 (mem_union_right _ h)
      simp [h1, h2]

theorem card_mod4_L16 (l0 : L16) : (univ.filter fun l : L16 => l.val % 4 = l0.val % 4).card = 4 := by
  revert l0; decide +kernel

theorem card_par_fin16 : ∀ (tw tw' : Fin 16), tw ≠ tw' → tw.val % 2 = tw'.val % 2 →
    (univ.filter fun x : Fin 16 => x ≠ tw ∧ x ≠ tw' ∧ x.val % 2 = tw.val % 2).card = 6 := by
  decide +kernel

theorem card_par_fin32 : ∀ (tw tw' : Fin 32), tw ≠ tw' → tw.val % 2 = tw'.val % 2 →
    (univ.filter fun x : Fin 32 => x ≠ tw ∧ x ≠ tw' ∧ x.val % 2 = tw.val % 2).card = 14 := by
  decide +kernel

theorem card_rem_classes {go : ℕ} (hgo : go = 8 ∨ go = 16) (tw tw' : Fin (2 * go))
    (hne : tw ≠ tw') (hpar : tw.val % 2 = tw'.val % 2) (l0 : L16) :
    let A := {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'} × L16
    let P1 : Finset A := univ.filter fun p => p.1.val.val % 2 = tw.val % 2 ∧ p.2 = l0
    let P2 : Finset A := univ.filter fun p => p.2.val % 4 = l0.val % 4 ∧ ¬(p.1.val.val % 2 = tw.val % 2 ∧ p.2 = l0)
    Disjoint P1 P2 ∧ P1.card = go - 2 ∧ P2.card = 7 * go - 6 ∧ Fintype.card A - P1.card - P2.card = 24 * go - 24 := by
  intro A P1 P2
  have hdisj : Disjoint P1 P2 := disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have hcardW : Fintype.card {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'} = 2 * go - 2 := by
    rw [Fintype.card_subtype]
    have hsub : (univ.filter fun x : Fin (2 * go) => x ≠ tw ∧ x ≠ tw') = (univ.erase tw).erase tw' := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hcardA : Fintype.card A = (2 * go - 2) * 16 := by
    rw [Fintype.card_prod, hcardW, Fintype.card_fin]
  have hWpar : (univ.filter fun x : {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'} => x.val.val % 2 = tw.val % 2).card = go - 2 := by
    have hbij : (univ.filter fun x : {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'} => x.val.val % 2 = tw.val % 2).card =
        (univ.filter fun x : Fin (2 * go) => x ≠ tw ∧ x ≠ tw' ∧ x.val % 2 = tw.val % 2).card := by
      refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ h => Subtype.ext h) (fun x hx => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨x.prop.1, x.prop.2, hx⟩
      · simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨⟨x, hx.1, hx.2.1⟩, by simp [hx.2.2], rfl⟩
    rw [hbij]
    rcases hgo with rfl | rfl
    · exact card_par_fin16 tw tw' hne hpar
    · exact card_par_fin32 tw tw' hne hpar
  have hP1 : P1.card = go - 2 := by
    rw [← hWpar]
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun a ha b hb h => ?_) (fun x hx => ?_)
    · simp only [P1, mem_filter, mem_univ, true_and] at hp ⊢; exact hp.1
    · simp only [P1, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.2.trans hb.2.symm)
    · simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨(x, l0), by simp [P1, hx], rfl⟩
  have hMod4 : (univ.filter fun p : A => p.2.val % 4 = l0.val % 4).card = (2 * go - 2) * 4 := by
    have h1 : (univ.filter fun p : A => p.2.val % 4 = l0.val % 4) =
        (univ : Finset {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'}) ×ˢ (univ.filter fun l : L16 => l.val % 4 = l0.val % 4) := by
      ext ⟨x, l⟩; rw [mem_filter, Finset.mem_product, mem_filter]; simp
    rw [h1, card_product, card_univ, hcardW, card_mod4_L16]
  have hP1sub : P1 ⊆ univ.filter fun p : A => p.2.val % 4 = l0.val % 4 := fun p hp => by
    simp only [P1, mem_filter, mem_univ, true_and] at hp ⊢; rw [hp.2]
  have hP2eq : P2 = (univ.filter fun p : A => p.2.val % 4 = l0.val % 4) \ P1 := by
    ext p; simp only [P1, P2, mem_filter, mem_sdiff, mem_univ, true_and]
  have hP2 : P2.card = 7 * go - 6 := by
    rw [hP2eq, card_sdiff_of_subset hP1sub, hMod4, hP1]; rcases hgo with rfl | rfl <;> omega
  refine ⟨hdisj, hP1, hP2, ?_⟩
  rw [hcardA, hP1, hP2]; rcases hgo with rfl | rfl <;> omega

/-- Model-space weighted path value from Round 0 through Round 14 (with `g = 1`). -/
noncomputable def pathVal0 {I : Type} [Fintype I] [DecidableEq I] {ng : ℕ}
    (k : ℕ) (w : I → Fin ng) (r : I → L16) (v0 : I → Om0) (θ : Th1 I 12) (sig : I → PWL.SigL)
    (tw : Fin ng) (l0 l1 : L16) (π : P512S.Pth 12) : ℚ :=
  let G := cm 32 (fun i => (w i).val) tw.val
  let f0 := fr4 dg0 univ l0 (fun i : ↥G => r i.val) (fun i => v0 i.val.val)
  let d0 := sc8 (scE 255) G.card f0
  f0 * pathVal1 k (fun i => P512E.nx (w i).val (r i)) (P512E.nx tw.val l0) d0 l1 π θ sig

/-- Nonnegativity of `fr4 dg0`. -/
theorem fr4_nn {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : ↥M → Om0) :
    0 ≤ fr4 dg0 M l r v := by
  unfold fr4; exact umean_nonneg fun _ => by split_ifs <;> norm_num

/-- Pure ℕ re-indexing identity matching `WCoef` + `BSeC` to the `(S, s1, x1, e1, x2, e2, xh, eh)` sum. -/
theorem wcoef_sum_eq (w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (go q : ℕ) (al : ℕ → ℕ → ℕ → ℕ) :
    (∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
      WCoef w0 go q s a1 a2 E * al s E a1 * al s E a2) =
    ∑ S ∈ Icc 2 q, ∑ s1 ∈ Icc 1 (S - 1), q.choose S * S.choose s1 *
      ∑ x1 ∈ range (s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
      ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
      ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
        if 1 ≤ x1 + x2 + xh then
          L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 e2 * PremC go (q - S) xh eh *
          al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) * al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8)
        else 0 := by
  have hInner : ∀ S ∈ Icc 2 q, ∀ s1 ∈ Icc 1 (S - 1),
      (∑ x1 ∈ range (s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
      ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
      ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
        if 1 ≤ x1 + x2 + xh then
          L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 e2 * PremC go (q - S) xh eh *
          al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) * al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8)
        else 0) =
      ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
        (∑ X ∈ range (min S s + 1), if s - X ≤ q - S then
          ∑ eB ∈ range (S - X + 1), if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
            (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
              if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                ∑ e1 ∈ range (s1 - x1 + 1), if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) else 0
              else 0) * PremC go (q - S) (s - X) (E - eB)
          else 0 else 0) * al s E a1 * al s E a2 := fun S hS s1 hs1 => by
    simp only [mem_Icc] at hS hs1
    have hrhs : ∀ (s E a1 a2 : ℕ),
        (∑ X ∈ range (min S s + 1), if s - X ≤ q - S then
          ∑ eB ∈ range (S - X + 1), if eB ≤ E ∧ E - eB ≤ (q - S) - (s - X) then
            (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
              if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                ∑ e1 ∈ range (s1 - x1 + 1), if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) else 0
              else 0) * PremC go (q - S) (s - X) (E - eB)
          else 0 else 0) * al s E a1 * al s E a2 =
        ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
          if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
            ∑ eB ∈ range (S - (x1 + x2) + 1),
              if eB ≤ E ∧ E - eB ≤ (q - S) - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E a1 * al s E a2
              else 0
          else 0 := fun s E a1 a2 => by
      rw [sum_mul, sum_mul]
      trans (∑ X ∈ range (min S s + 1), ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
          ∑ eB ∈ range (S - X + 1), ∑ e1 ∈ range (s1 - x1 + 1),
          (if s - X ≤ q - S then if eB ≤ E ∧ E - eB ≤ q - S - (s - X) then
            (if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
              (if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) else 0)
            else 0) * PremC go (q - S) (s - X) (E - eB) else 0 else 0) * al s E a1 * al s E a2)
      · refine sum_congr rfl fun X _ => ?_
        by_cases h1 : s - X ≤ q - S
        · rw [if_pos h1]; simp only [if_pos h1, sum_mul]
          trans (∑ eB ∈ range (S - X + 1), ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
            (if eB ≤ E ∧ E - eB ≤ q - S - (s - X) then
              (if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                (if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) else 0)
              else 0) * PremC go (q - S) (s - X) (E - eB) else 0) * al s E a1 * al s E a2)
          · refine sum_congr rfl fun eB _ => ?_
            by_cases h2 : eB ≤ E ∧ E - eB ≤ q - S - (s - X)
            · rw [if_pos h2]; simp only [if_pos h2, sum_mul]
              refine sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => ?_
              by_cases h3 : x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2
              · rw [if_pos h3]; simp only [if_pos h3, sum_mul]
              · rw [if_neg h3]; simp only [if_neg h3, zero_mul, sum_const_zero]
            · rw [if_neg h2]; simp only [if_neg h2, zero_mul, sum_const_zero]
          · rw [sum_comm]; refine sum_congr rfl fun x1 _ => sum_comm
        · rw [if_neg h1]; simp only [if_neg h1, zero_mul, sum_const_zero]
      · rw [sum_comm]; refine sum_congr rfl fun x1 hx1 => ?_
        have hx1' := mem_range.mp hx1
        rw [sum_comm]; refine sum_congr rfl fun x2 hx2 => ?_
        have hx2' := mem_range.mp hx2
        by_cases hcond : x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S ∧ min x1 8 = a1 ∧ min x2 8 = a2
        · simp_rw [if_pos hcond]
          rw [sum_eq_single_of_mem (x1 + x2) (mem_range.mpr (by omega)) (fun X _ hne => by
            refine sum_eq_zero fun eB _ => sum_eq_zero fun e1 _ => by
              split_ifs <;> simp_all)]
          rw [sum_comm]; refine sum_congr rfl fun e1 _ => sum_congr rfl fun eB _ => by
            split_ifs <;> simp_all
        · simp_rw [if_neg hcond, sum_const_zero]
          refine sum_eq_zero fun X hX => sum_eq_zero fun eB _ => sum_eq_zero fun e1 _ => ?_
          have := mem_range.mp hX
          split_ifs <;> omega
    simp_rw [hrhs]
    trans (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
      ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
        if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
          ∑ eB ∈ range (S - (x1 + x2) + 1),
            if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
              L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E a1 * al s E a2
            else 0
        else 0)
    · refine sum_congr rfl fun x1 hx1 => ?_
      rw [sum_comm]; refine sum_congr rfl fun x2 hx2 => ?_
      have hx1' := mem_range.mp hx1; have hx2' := mem_range.mp hx2
      refine sum_congr rfl fun e1 he1 => ?_
      have he1' := mem_range.mp he1
      have hcolA : ∀ s ∈ Icc 1 q, ∀ E ∈ range (q - s + 1),
          (∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
            if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
              ∑ eB ∈ range (S - (x1 + x2) + 1),
                if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E a1 * al s E a2
                else 0
            else 0) =
          if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S then
            ∑ eB ∈ range (S - (x1 + x2) + 1),
              if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E (min x1 8) * al s E (min x2 8)
              else 0
          else 0 := fun s hs E _ => by
        by_cases hc : x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S
        · rw [if_pos hc]
          rw [sum_eq_single_of_mem (min x1 8) (mem_range.mpr (by omega)) (fun a1 _ hne =>
            sum_eq_zero fun a2 _ => if_neg (by tauto))]
          rw [sum_eq_single_of_mem (min x2 8) (mem_range.mpr (by omega)) (fun a2 _ hne =>
            if_neg (by tauto)), if_pos ⟨hc.1, hc.2, rfl, rfl⟩]
        · rw [if_neg hc]; exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (by tauto)
      rw [sum_congr rfl fun s hs => sum_congr rfl fun E hE => hcolA s hs E hE]
      rw [sum_comm]
      trans (∑ xh ∈ range (q - S + 1), if 1 ≤ x1 + x2 + xh then
        ∑ e2 ∈ range (S - s1 - x2 + 1), ∑ eh ∈ range (q - S - xh + 1),
          L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 e2 * PremC go (q - S) xh eh *
          al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) * al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8)
        else 0)
      · refine sum_congr rfl fun xh _ => ?_
        by_cases h1 : 1 ≤ x1 + x2 + xh
        · rw [if_pos h1]; refine sum_congr rfl fun e2 _ => sum_congr rfl fun eh _ => if_pos h1
        · rw [if_neg h1]; refine sum_eq_zero fun e2 _ => sum_eq_zero fun eh _ => if_neg h1
      · have hpull : ∀ s : ℕ,
            (∑ E ∈ range (q - s + 1), if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S then
              ∑ eB ∈ range (S - (x1 + x2) + 1),
                if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E (min x1 8) * al s E (min x2 8)
                else 0 else 0) =
            if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S then
              ∑ E ∈ range (q - s + 1), ∑ eB ∈ range (S - (x1 + x2) + 1),
                if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E (min x1 8) * al s E (min x2 8)
                else 0 else 0 := fun s => by split_ifs <;> simp
        simp_rw [hpull]
        rw [← sum_filter (p := fun xh => 1 ≤ x1 + x2 + xh),
            ← sum_filter (p := fun s => x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S)]
        refine sum_nbij' (fun xh => x1 + x2 + xh) (fun s => s - (x1 + x2))
          (fun xh hxh => by simp only [mem_filter, mem_range, mem_Icc] at hxh ⊢; omega)
          (fun s hs => by simp only [mem_filter, mem_range, mem_Icc] at hs ⊢; omega)
          (fun xh _ => by omega)
          (fun s hs => by simp only [mem_filter] at hs; omega) ?_
        intro xh hxh
        simp only [mem_filter, mem_range] at hxh
        set s := x1 + x2 + xh
        have hsx : s - (x1 + x2) = xh := by omega
        rw [hsx]
        rw [sum_comm (s := range (q - s + 1))]
        have hpull2 : ∀ eB : ℕ,
            (∑ E ∈ range (q - s + 1),
              if eB ≤ E ∧ E - eB ≤ q - S - xh ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) xh (E - eB) * al s E (min x1 8) * al s E (min x2 8)
              else 0) =
            if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
              ∑ E ∈ range (q - s + 1),
                if eB ≤ E ∧ E - eB ≤ q - S - xh then
                  L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) xh (E - eB) * al s E (min x1 8) * al s E (min x2 8)
                else 0
            else 0 := fun eB => by
          by_cases hc : e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2
          · rw [if_pos hc]; refine sum_congr rfl fun E _ => if_congr (by tauto) rfl rfl
          · rw [if_neg hc]; exact sum_eq_zero fun E _ => if_neg (by tauto)
        simp_rw [hpull2]
        rw [← sum_filter (s := range (S - (x1 + x2) + 1)) (p := fun eB => e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2)]
        refine sum_nbij' (fun e2 => e1 + e2) (fun eB => eB - e1)
          (fun e2 he2 => by simp only [mem_filter, mem_range] at he2 ⊢; omega)
          (fun eB heB => by simp only [mem_filter, mem_range] at heB ⊢; omega)
          (fun e2 _ => by omega)
          (fun eB heB => by simp only [mem_filter] at heB; omega) ?_
        intro e2 he2
        have he2' := mem_range.mp he2
        rw [show e1 + e2 - e1 = e2 by omega,
            ← sum_filter (p := fun E => e1 + e2 ≤ E ∧ E - (e1 + e2) ≤ q - S - xh)]
        refine sum_nbij' (fun eh => e1 + e2 + eh) (fun E => E - (e1 + e2))
          (fun eh heh => by simp only [mem_filter, mem_range] at heh ⊢; omega)
          (fun E hE => by simp only [mem_filter, mem_range] at hE ⊢; omega)
          (fun eh _ => by omega)
          (fun E hE => by simp only [mem_filter] at hE; omega) ?_
        intro eh _; rw [show e1 + e2 + eh - (e1 + e2) = eh by omega]
    · let T := fun (s E a1 a2 x1 x2 e1 : ℕ) =>
        if x1 + x2 ≤ s ∧ s - (x1 + x2) ≤ q - S ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
          ∑ eB ∈ range (S - (x1 + x2) + 1),
            if eB ≤ E ∧ E - eB ≤ q - S - (s - (x1 + x2)) ∧ e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
              L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) * PremC go (q - S) (s - (x1 + x2)) (E - eB) * al s E a1 * al s E a2
            else 0
        else 0
      change (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
          ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1), T s E a1 a2 x1 x2 e1) =
          ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
          ∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1), T s E a1 a2 x1 x2 e1
      have hsw1 : ∀ (x1 x2 : ℕ),
          (∑ e1 ∈ range (s1 - x1 + 1), ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1), T s E a1 a2 x1 x2 e1) =
          ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1), ∑ e1 ∈ range (s1 - x1 + 1), T s E a1 a2 x1 x2 e1 := fun x1 x2 => by
        rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun E _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun a1 _ => ?_
        exact sum_comm
      have hsw2 : ∀ x1 : ℕ,
          (∑ x2 ∈ range (S - s1 + 1), ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1), ∑ e1 ∈ range (s1 - x1 + 1), T s E a1 a2 x1 x2 e1) =
          ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1), ∑ x2 ∈ range (S - s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1), T s E a1 a2 x1 x2 e1 := fun x1 => by
        rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun E _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun a1 _ => ?_
        exact sum_comm
      simp_rw [hsw1, hsw2]
      rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun E _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun a1 _ => ?_
      exact sum_comm
  symm
  rw [sum_congr rfl fun S hS => sum_congr rfl fun s1 hs1 => congrArg _ (hInner S hS s1 hs1)]
  have hswS : ∀ S ∈ Icc 2 q,
      (∑ s1 ∈ Icc 1 (S - 1), q.choose S * S.choose s1 *
        ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
          (∑ X ∈ range (min S s + 1), if s - X ≤ q - S then
            ∑ eB ∈ range (S - X + 1), if eB ≤ E ∧ E - eB ≤ q - S - (s - X) then
              (∑ x1 ∈ range (s1 + 1), ∑ x2 ∈ range (S - s1 + 1),
                if x1 + x2 = X ∧ min x1 8 = a1 ∧ min x2 8 = a2 then
                  ∑ e1 ∈ range (s1 - x1 + 1), if e1 ≤ eB ∧ eB - e1 ≤ S - s1 - x2 then
                    L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 (eB - e1) else 0
                else 0) * PremC go (q - S) (s - X) (E - eB)
            else 0 else 0) * al s E a1 * al s E a2) =
      ∑ s ∈ Icc 1 q, ∑ E ∈ range (q - s + 1), ∑ a1 ∈ range (min s 8 + 1), ∑ a2 ∈ range (min s 8 + 1),
        (q.choose S * ∑ X ∈ range (min S s + 1), if s - X ≤ q - S then
          ∑ eB ∈ range (S - X + 1), if eB ≤ E ∧ E - eB ≤ q - S - (s - X) then
            BSeC w0 S a1 a2 X eB * PremC go (q - S) (s - X) (E - eB) else 0 else 0) * al s E a1 * al s E a2 := fun S _ => by
    simp_rw [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a1 _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a2 _ => ?_
    unfold BSeC
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun X _ => ?_
    by_cases h1 : s - X ≤ q - S
    · rw [if_pos h1]; simp only [if_pos h1]
      simp_rw [sum_mul, mul_sum]; rw [sum_mul, sum_mul]
      rw [sum_comm]; refine sum_congr rfl fun eB _ => ?_
      by_cases h2 : eB ≤ E ∧ E - eB ≤ q - S - (s - X)
      · rw [if_pos h2]; simp only [if_pos h2, sum_mul, mul_sum]
        refine sum_congr rfl fun s1 _ => sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => by ring
      · rw [if_neg h2]; simp only [if_neg h2, mul_zero, zero_mul, sum_const_zero]
    · rw [if_neg h1]; simp only [if_neg h1, mul_zero, zero_mul, sum_const_zero]
  rw [sum_congr rfl hswS]
  rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun E _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a1 _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a2 _ => ?_
  unfold WCoef; simp_rw [sum_mul]

set_option maxHeartbeats 1200000 in
/-- Main CS pair bound for any fixed `(tw, tw', l0, l1, π)` with `tw ≠ tw', tw % 2 = tw' % 2`,
given `At1 mB q V` and the verified `csSumQ` inequality. -/
theorem same2Pair_bound_of_At1 {I : Type} [Fintype I] [DecidableEq I] {q k go csB : ℕ} {V : List (List (List ℕ))}
    (h13 : 13 ≤ q) (hq : q ≤ 28) (_hk : k < 2) (hI : Fintype.card I = q)
    (hgo : go = 8 ∨ go = 16)
    (hAt : At1 mB q V)
    (hchk : ((go - 1) * csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q
      (rl (q + 1) fun s => rl (q - s + 1) fun E => rl (min s 8 + 1) fun a =>
        alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (at3 V a (s - a) E))) * 2 ^ 58 ≤
      csB * (32 * go) ^ q)
    (tw tw' : Fin (2 * go)) (hne : tw ≠ tw') (hpar : tw.val % 2 = tw'.val % 2)
    (l0 l1 : L16) (π : P512S.Pth 12) :
    umean (I → Fin (2 * go)) (fun w => umean (I → L16) fun r => umean (I → Om0) fun v0 =>
      umean (Th1 I 12 × (I → PWL.SigL)) fun x =>
        pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) ≤
      (csB : ℚ) / ((go - 1 : ℕ) * 2 ^ 320) := by
  obtain ⟨w0, hKOK, hLaw⟩ := ja28_spec
  generalize hal : (fun s E a =>
    alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (at3 V a (s - a) E)) = al at hchk ⊢
  set Al := rl (q + 1) fun s => rl (q - s + 1) fun E => rl (min s 8 + 1) fun a => al s E a
  have hAl : ∀ s ∈ Icc 1 q, ∀ E < q - s + 1, ∀ a < min s 8 + 1,
      nth 0 (nth [] (nth [] Al s) E) a = al s E a := fun s hs E hE a ha => by
    simp only [mem_Icc] at hs
    simp only [Al, nth_rl [] _ (by omega : s < q + 1), nth_rl [] _ hE, nth_rl 0 _ ha]
  have hgo16 : go ≤ 16 := by rcases hgo with rfl | rfl <;> omega
  have hgo2 : 2 ≤ go := by rcases hgo with rfl | rfl <;> omega
  have hsum_eq := csSumQ_eq hKOK hgo16 (by omega) hq hAl
  -- Step 1: Bound the inner `(v0, θ, sig)` expectation for each fixed `(w, r)`
  let G1of : (I → Fin (2 * go)) → Finset I := fun w => univ.filter fun i => w i = tw
  let G2of : (I → Fin (2 * go)) → Finset I := fun w => univ.filter fun i => w i = tw'
  have hcm1 : ∀ w : I → Fin (2 * go), cm 32 (fun i => (w i).val) tw.val = G1of w := fun w => by
    ext i; simp only [cm, G1of, mem_filter, mem_univ, true_and, Fin.ext_iff]
    have h1 := (w i).isLt; have h2 := tw.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcm2 : ∀ w : I → Fin (2 * go), cm 32 (fun i => (w i).val) tw'.val = G2of w := fun w => by
    ext i; simp only [cm, G2of, mem_filter, mem_univ, true_and, Fin.ext_iff]
    have h1 := (w i).isLt; have h2 := tw'.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdisjG : ∀ w : I → Fin (2 * go), Disjoint (G1of w) (G2of w) := fun w =>
    disjoint_left.mpr fun i h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hcm32_eq : ∀ (w : I → Fin (2 * go)) (r : I → L16),
      cm 32 (fun i => P512E.nx (w i).val (r i)) (P512E.nx tw.val l0) =
      cm 32 (fun i => P512E.nx (w i).val (r i)) (P512E.nx tw'.val l0) := fun w r => by
    ext i; unfold cm; simp only [mem_filter, mem_univ, true_and, P512E.nx, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 512)]
    have h1 := (w i).isLt; have h2 := tw.isLt; have h3 := tw'.isLt; have h4 := (r i).isLt; have h5 := l0.isLt
    omega
  have hcm4_eq : ∀ (w : I → Fin (2 * go)) (r : I → L16),
      cm 4 (fun i => P512E.nx (w i).val (r i)) (P512E.nx tw.val l0) =
      cm 4 (fun i => P512E.nx (w i).val (r i)) (P512E.nx tw'.val l0) := fun w r => by
    ext i; unfold cm; simp only [mem_filter, mem_univ, true_and, P512E.nx, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 512)]
    have h1 := (w i).isLt; have h2 := tw.isLt; have h3 := tw'.isLt; have h4 := (r i).isLt; have h5 := l0.isLt
    omega
  have hinner : ∀ (w : I → Fin (2 * go)) (r : I → L16),
      (umean (I → Om0) fun v0 => umean (Th1 I 12 × (I → PWL.SigL)) fun x =>
        pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) ≤
      let p1 := fun i => P512E.nx (w i).val (r i)
      let t1 := P512E.nx tw.val l0
      let t1' := P512E.nx tw'.val l0
      let s := (cm 32 p1 t1).card
      let E := (cm 4 p1 t1 \ cm 32 p1 t1).card
      let a1 := min (cm 512 p1 t1).card 8
      let a2 := min (cm 512 p1 t1').card 8
      if 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card ∧ 1 ≤ s then
        (umean (↥(G1of w) → Om0) fun v1 =>
          fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val) *
            (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val))) : ℚ)) *
        (umean (↥(G2of w) → Om0) fun v2 =>
          fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val) *
            (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val))) : ℚ)) *
        ((al s E a1 : ℚ) * (al s E a2 : ℚ) / 2 ^ 198)
      else 0 := fun w r => by
    dsimp only
    set p1 := fun i => P512E.nx (w i).val (r i)
    set t1 := P512E.nx tw.val l0
    set t1' := P512E.nx tw'.val l0
    set s := (cm 32 p1 t1).card
    set E := (cm 4 p1 t1 \ cm 32 p1 t1).card
    set a1 := min (cm 512 p1 t1).card 8
    set a2 := min (cm 512 p1 t1').card 8
    by_cases hpos : 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card ∧ 1 ≤ s
    · rw [if_pos hpos]
      have hstep : ∀ v0 : I → Om0,
          (umean (Th1 I 12 × (I → PWL.SigL)) fun x =>
            pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) ≤
          (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v0 i.val.val) *
            (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v0 i.val.val))) : ℚ)) *
          (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v0 i.val.val) *
            (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v0 i.val.val))) : ℚ)) *
          ((al s E a1 : ℚ) * (al s E a2 : ℚ) / 2 ^ 198) := fun v0 => by
        have h1 : ∀ x : Th1 I 12 × (I → PWL.SigL),
            pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π =
            (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v0 i.val.val) *
             fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v0 i.val.val)) *
            (pathVal1 k p1 t1 (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v0 i.val.val))) l1 π x.1 x.2 *
             pathVal1 k p1 t1' (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v0 i.val.val))) l1 π x.1 x.2) := fun x => by
          unfold pathVal0
          have hg1 := hcm1 w; have hg2 := hcm2 w
          generalize hG1 : cm 32 (fun i => (w i).val) tw.val = G1 at hg1 ⊢
          generalize hG2 : cm 32 (fun i => (w i).val) tw'.val = G2 at hg2 ⊢
          subst hg1; subst hg2; ring
        rw [umean_congr h1, umean_mul_left]
        set d0 := sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v0 i.val.val))
        set d0' := sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v0 i.val.val))
        have hbd1 : umean (Th1 I 12 × (I → PWL.SigL)) (fun x => pathVal1 k p1 t1 d0 l1 π x.1 x.2 ^ 2) ≤
            ((al s E a1 : ℚ) * (beta0Val d0 : ℚ) / 2 ^ 99) ^ 2 := by
          rw [← hal]; exact bd1_alpha0 (k := k) hI hAt p1 t1 (fun _ => nx_lt _ _) (nx_lt _ _) (sc8_scE_lt16 _ _) l1 π (d0 := d0)
        have hbd2 : umean (Th1 I 12 × (I → PWL.SigL)) (fun x => pathVal1 k p1 t1' d0' l1 π x.1 x.2 ^ 2) ≤
            ((al s E a2 : ℚ) * (beta0Val d0' : ℚ) / 2 ^ 99) ^ 2 := by
          rw [← hal]
          have hb := bd1_alpha0 (k := k) hI hAt p1 t1' (fun _ => nx_lt _ _) (nx_lt _ _) (sc8_scE_lt16 _ _) l1 π (d0 := d0')
          rwa [← hcm32_eq w r, ← hcm4_eq w r] at hb
        have hcs := umean_mul_le_of_sq_le
          (fun x : Th1 I 12 × (I → PWL.SigL) => pathVal1 k p1 t1 d0 l1 π x.1 x.2)
          (fun x : Th1 I 12 × (I → PWL.SigL) => pathVal1 k p1 t1' d0' l1 π x.1 x.2)
          (by positivity) (by positivity) hbd1 hbd2
        refine (mul_le_mul_of_nonneg_left hcs (mul_nonneg (fr4_nn _ _ _ _) (fr4_nn _ _ _ _))).trans (le_of_eq ?_)
        have h198 : (2 : ℚ) ^ 99 * (2 : ℚ) ^ 99 = (2 : ℚ) ^ 198 := by rw [← pow_add]
        rw [div_mul_div_comm, h198]; ring
      refine (umean_mono hstep).trans (le_of_eq ?_)
      rw [umean_mul_right]
      congr 1
      rw [← umean_equiv (e3_split (A := Om0) (hdisjG w)).symm, umean_prod]
      have hfactor : ∀ v1 : ↥(G1of w) → Om0,
          (umean ((↥(G2of w) → Om0) × (↥(G1of w ∪ G2of w)ᶜ → Om0)) fun p =>
            (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, p) i.val.val) *
              (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, p) i.val.val))) : ℚ)) *
            (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, p) i.val.val) *
              (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, p) i.val.val))) : ℚ))) =
          (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val) *
            (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val))) : ℚ)) *
          (umean (↥(G2of w) → Om0) fun v2 =>
            fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val) *
              (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val))) : ℚ)) := fun v1 => by
        rw [umean_prod]
        have heq1 : ∀ (v2 : ↥(G2of w) → Om0) (v3 : ↥(G1of w ∪ G2of w)ᶜ → Om0),
            (fun i : ↥(univ : Finset ↥(G1of w)) => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val) = (fun i => v1 i.val) ∧
            (fun i : ↥(univ : Finset ↥(G2of w)) => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val) = (fun i => v2 i.val) := fun v2 v3 => by
          constructor
          · funext ⟨⟨i, hi⟩, _⟩; simp [e3_split, hi]
          · funext ⟨⟨i, hi⟩, _⟩; have h1 : i ∉ G1of w := disjoint_right.mp (hdisjG w) hi; simp [e3_split, h1, hi]
        have hconst : ∀ v2 : ↥(G2of w) → Om0,
            umean (↥(G1of w ∪ G2of w)ᶜ → Om0) (fun v3 =>
              (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val) *
                (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val))) : ℚ)) *
              (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val) *
                (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => (e3_split (hdisjG w)).symm (v1, v2, v3) i.val.val))) : ℚ))) =
            (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val) *
              (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val))) : ℚ)) *
            (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val) *
              (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val))) : ℚ)) := fun v2 => by
          refine (umean_congr fun v3 => ?_).trans (umean_const _ _)
          rw [(heq1 v2 v3).1, (heq1 v2 v3).2]
        rw [umean_congr hconst, umean_mul_left]
      rw [umean_congr hfactor, umean_mul_right]
    · rw [if_neg hpos]
      have hz : ∀ (v0 : I → Om0) (x : Th1 I 12 × (I → PWL.SigL)),
          pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π = 0 := fun v0 x => by
        by_cases h1 : (G1of w).card = 0
        · have he : G1of w = ∅ := card_eq_zero.mp h1
          have hfr0 : fr4 dg0 univ l0 (fun i : ↥(cm 32 (fun i => (w i).val) tw.val) => r i.val)
              (fun i => v0 i.val.val) = 0 := by
            have hge := (hcm1 w).trans he
            generalize hG1 : cm 32 (fun i => (w i).val) tw.val = G1 at hge ⊢
            subst hge
            have hu : (univ : Finset ↥(∅ : Finset I)) = ∅ := by ext ⟨x, hx⟩; exact absurd hx (notMem_empty x)
            exact fr4_empty dg0 (univ : Finset ↥(∅ : Finset I)) l0 _ _
          unfold pathVal0; dsimp only; rw [hfr0, zero_mul, zero_mul]
        · by_cases h2 : (G2of w).card = 0
          · have he : G2of w = ∅ := card_eq_zero.mp h2
            have hfr0 : fr4 dg0 univ l0 (fun i : ↥(cm 32 (fun i => (w i).val) tw'.val) => r i.val)
                (fun i => v0 i.val.val) = 0 := by
              have hge := (hcm2 w).trans he
              generalize hG2 : cm 32 (fun i => (w i).val) tw'.val = G2 at hge ⊢
              subst hge
              exact fr4_empty dg0 (univ : Finset ↥(∅ : Finset I)) l0 _ _
            unfold pathVal0; dsimp only; rw [hfr0, zero_mul, mul_zero]
          · have hs0 : s = 0 := by omega
            have hp0 := pathVal1_zero_of_s0 (k := k) (p1 := p1) (t1 := t1)
              (d0 := sc8 (scE 255) (cm 32 (fun i => (w i).val) tw.val).card
                (fr4 dg0 univ l0 (fun i : ↥(cm 32 (fun i => (w i).val) tw.val) => r i.val) (fun i => v0 i.val.val)))
              (l1 := l1) (π := π) (θ := x.1) (sig := x.2) hs0
            unfold pathVal0; dsimp only; rw [hp0, mul_zero, zero_mul]
      have hz0 : umean (I → Om0) (fun v0 => umean (Th1 I 12 × (I → PWL.SigL)) fun x =>
          pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) = 0 := by
        rw [umean_congr fun v0 => (umean_congr (hz v0)).trans (umean_const _ 0), umean_const]
      rw [hz0]
  -- Step 2: Sum over `(w, r)` grouped by disjoint `(G1, G2)` and `(x1, e1, x2, e2, xh, eh)`
  refine (umean_mono fun w => umean_mono fun r => hinner w r).trans ?_
  -- Convert outer double `umean` over `(w, r)` into sum divided by `(32 * go)^q`
  let Fwr : (I → Fin (2 * go)) → (I → L16) → ℚ := fun w r =>
    let p1 := fun i => P512E.nx (w i).val (r i)
    let t1 := P512E.nx tw.val l0
    let t1' := P512E.nx tw'.val l0
    let s := (cm 32 p1 t1).card
    let E := (cm 4 p1 t1 \ cm 32 p1 t1).card
    let a1 := min (cm 512 p1 t1).card 8
    let a2 := min (cm 512 p1 t1').card 8
    if 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card ∧ 1 ≤ s then
      (umean (↥(G1of w) → Om0) fun v1 =>
        fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val) *
          (beta0Val (sc8 (scE 255) (G1of w).card (fr4 dg0 univ l0 (fun i : ↥(G1of w) => r i.val) (fun i => v1 i.val))) : ℚ)) *
      (umean (↥(G2of w) → Om0) fun v2 =>
        fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val) *
          (beta0Val (sc8 (scE 255) (G2of w).card (fr4 dg0 univ l0 (fun i : ↥(G2of w) => r i.val) (fun i => v2 i.val))) : ℚ)) *
      ((al s E a1 : ℚ) * (al s E a2 : ℚ) / 2 ^ 198)
    else 0
  have hum : umean (I → Fin (2 * go)) (fun w => umean (I → L16) fun r => Fwr w r) =
      (∑ w : I → Fin (2 * go), ∑ r : I → L16, Fwr w r) / ((32 * go : ℚ) ^ q) := by
    unfold umean
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hI]
    push_cast
    rw [← sum_div, div_div, ← mul_pow]
    congr 2; ring
  rw [hum]
  -- Partition `w` by `(G1of w, G2of w)` over disjoint pairs `(G1, G2)` with `1 ≤ G1.card, 1 ≤ G2.card`
  have hpartW : (∑ w : I → Fin (2 * go), ∑ r : I → L16, Fwr w r) =
      ∑ S ∈ Icc 2 q, ∑ s1 ∈ Icc 1 (S - 1),
        ∑ gp ∈ (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = S - s1),
          ∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = gp.1 ∧ G2of w = gp.2), ∑ r : I → L16, Fwr w r := by
    have h1 : ∀ w : I → Fin (2 * go),
        (∑ r : I → L16, Fwr w r) =
          if 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card then ∑ r : I → L16, Fwr w r else 0 := fun w => by
      by_cases h : 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card
      · rw [if_pos h]
      · rw [if_neg h]; exact sum_eq_zero fun r _ => if_neg (by tauto)
    rw [sum_congr rfl (fun w _ => h1 w), ← sum_filter]
    have hdisj_bound : ∀ w : I → Fin (2 * go), (G1of w).card + (G2of w).card ≤ q := fun w => by
      rw [← card_union_of_disjoint (hdisjG w), ← hI]; exact card_le_univ _
    -- Partition filtered `w` by `(G1of w, G2of w)` via fiberwise sum
    have hfib : (∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => 1 ≤ (G1of w).card ∧ 1 ≤ (G2of w).card), ∑ r : I → L16, Fwr w r) =
        ∑ gp ∈ (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card),
          ∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = gp.1 ∧ G2of w = gp.2), ∑ r : I → L16, Fwr w r := by
      rw [← sum_fiberwise_of_maps_to (g := fun w => (G1of w, G2of w))
        (t := (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card))]
      · refine sum_congr rfl fun gp hgp => sum_congr ?_ fun _ _ => rfl
        ext w; simp only [mem_filter, mem_univ, true_and] at hgp ⊢
        constructor
        · rintro ⟨_, h1'⟩; exact Prod.mk.inj h1'
        · rintro ⟨h1', h2'⟩; exact ⟨⟨h1' ▸ hgp.2.1, h2' ▸ hgp.2.2⟩, Prod.ext h1' h2'⟩
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact ⟨hdisjG w, hw.1, hw.2⟩
    rw [hfib]
    -- Partition `gp` by `S = gp.1.card + gp.2.card ∈ Icc 2 q` and `s1 = gp.1.card ∈ Icc 1 (S - 1)`
    rw [← sum_fiberwise_of_maps_to (g := fun gp : Finset I × Finset I => gp.1.card + gp.2.card) (t := Icc 2 q)]
    · refine sum_congr rfl fun S hS => ?_
      simp only [mem_Icc] at hS
      rw [← sum_fiberwise_of_maps_to (g := fun gp : Finset I × Finset I => gp.1.card) (t := Icc 1 (S - 1))]
      · refine sum_congr rfl fun s1 hs1 => sum_congr ?_ fun _ _ => rfl
        simp only [mem_Icc] at hs1
        ext gp; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨hd, h1, h2⟩, hS'⟩, hs1'⟩; exact ⟨hd, hs1', by omega⟩
        · rintro ⟨hd, hs1', h2⟩; exact ⟨⟨⟨hd, by omega, by omega⟩, by omega⟩, hs1'⟩
      · intro gp hgp; simp only [mem_filter, mem_univ, true_and, mem_Icc] at hgp ⊢
        have hc : gp.1.card + gp.2.card ≤ S := by omega
        exact ⟨hgp.1.2.1, by omega⟩
    · intro gp hgp; simp only [mem_filter, mem_univ, true_and, mem_Icc] at hgp ⊢
      have hc : gp.1.card + gp.2.card ≤ q := by rw [← card_union_of_disjoint hgp.1, ← hI]; exact card_le_univ _
      exact ⟨by omega, hc⟩
  rw [hpartW]
  -- Step 3: Bound each fixed `(G1, G2)` fiber by the `L0B * L0B * PremC * al * al` sum!
  have hgp_bound : ∀ S ∈ Icc 2 q, ∀ s1 ∈ Icc 1 (S - 1),
      ∀ gp ∈ (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = S - s1),
      (∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = gp.1 ∧ G2of w = gp.2), ∑ r : I → L16, Fwr w r) ≤
      ∑ x1 ∈ range (s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
      ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
      ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
        if 1 ≤ x1 + x2 + xh then
          ((L0B w0 s1 x1 e1 : ℚ) / 2 ^ 32) * ((L0B w0 (S - s1) x2 e2 : ℚ) / 2 ^ 32) *
          (PremC go (q - S) xh eh : ℚ) *
          ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
        else 0 := by
    intro S hS s1 hs1 gp hgp
    simp only [mem_Icc] at hS hs1
    simp only [mem_filter, mem_univ, true_and] at hgp
    rcases gp with ⟨G1, G2⟩
    dsimp only at hgp
    obtain ⟨hdisj, hG1, hG2⟩ := hgp
    set R := (G1 ∪ G2)ᶜ
    have hRcard : R.card = q - S := by
      rw [card_compl, card_union_of_disjoint hdisj, hG1, hG2, hI]; omega
    let A := {x : Fin (2 * go) // x ≠ tw ∧ x ≠ tw'} × L16
    let P1 : Finset A := univ.filter fun p => p.1.val.val % 2 = tw.val % 2 ∧ p.2 = l0
    let P2 : Finset A := univ.filter fun p => p.2.val % 4 = l0.val % 4 ∧ ¬(p.1.val.val % 2 = tw.val % 2 ∧ p.2 = l0)
    -- Biject `(w, r)` with `G1of w = G1 ∧ G2of w = G2` onto `(r1, r2, fR) : (↥G1 → L16) × (↥G2 → L16) × (↥R → A)`
    let mkW : (↥R → A) → (I → Fin (2 * go)) := fun fR i =>
      if h1 : i ∈ G1 then tw
      else if h2 : i ∈ G2 then tw'
      else (fR ⟨i, mem_compl.mpr (by simp [h1, h2])⟩).1.val
    let mkR : (↥G1 → L16) → (↥G2 → L16) → (↥R → A) → (I → L16) := fun r1 r2 fR i =>
      if h1 : i ∈ G1 then r1 ⟨i, h1⟩
      else if h2 : i ∈ G2 then r2 ⟨i, h2⟩
      else (fR ⟨i, mem_compl.mpr (by simp [h1, h2])⟩).2
    have hmkG : ∀ fR : ↥R → A, G1of (mkW fR) = G1 ∧ G2of (mkW fR) = G2 := fun fR => by
      constructor
      · ext i; simp only [G1of, mkW, mem_filter, mem_univ, true_and]
        by_cases h1 : i ∈ G1
        · simp [h1]
        · by_cases h2 : i ∈ G2
          · simp [h1, h2, hne.symm]
          · simp [h1, h2, (fR ⟨i, mem_compl.mpr (by simp [h1, h2])⟩).1.prop.1]
      · ext i; simp only [G2of, mkW, mem_filter, mem_univ, true_and]
        by_cases h1 : i ∈ G1
        · have h2 : i ∉ G2 := disjoint_left.mp hdisj h1
          simp [h1, h2, hne]
        · by_cases h2 : i ∈ G2
          · simp [h1, h2]
          · simp [h1, h2, (fR ⟨i, mem_compl.mpr (by simp [h1, h2])⟩).1.prop.2]
    have hsum_bij : (∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = G1 ∧ G2of w = G2), ∑ r : I → L16, Fwr w r) =
        ∑ r1 : ↥G1 → L16, ∑ r2 : ↥G2 → L16, ∑ fR : ↥R → A, Fwr (mkW fR) (mkR r1 r2 fR) := by
      rw [← sum_product', ← sum_product', ← sum_product']
      symm
      refine Finset.sum_bij (fun p _ => (mkW p.2, mkR p.1.1 p.1.2 p.2)) ?_ ?_ ?_ ?_
      · intro p _
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
        exact hmkG p.2
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hw, hr⟩ := heq
        have h1 : p1.1.1 = p2.1.1 := funext fun ⟨i, hi⟩ => by
          have := congrFun hr i; simpa [mkR, hi] using this
        have h2 : p1.1.2 = p2.1.2 := funext fun ⟨i, hi⟩ => by
          have h1n : i ∉ G1 := disjoint_right.mp hdisj hi
          have := congrFun hr i; simpa [mkR, h1n, hi] using this
        have h3 : p1.2 = p2.2 := funext fun ⟨i, hi⟩ => by
          have h12 := mem_compl.mp hi
          have h1n : i ∉ G1 := fun h => h12 (mem_union_left _ h)
          have h2n : i ∉ G2 := fun h => h12 (mem_union_right _ h)
          have hw' := congrFun hw i
          have hr' := congrFun hr i
          simp only [mkW, mkR, h1n, h2n, ↓reduceDIte] at hw' hr'
          exact Prod.ext (Subtype.ext hw') hr'
        exact Prod.ext (Prod.ext h1 h2) h3
      · intro q' hq'
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hq'
        obtain ⟨hG1q, hG2q⟩ := hq'
        refine ⟨(((fun i : ↥G1 => q'.2 i.val), (fun i : ↥G2 => q'.2 i.val)),
          fun i : ↥R => (⟨q'.1 i.val, by
            have h12 := mem_compl.mp i.prop
            have h1n : i.val ∉ G1 := fun h => h12 (mem_union_left _ h)
            have h2n : i.val ∉ G2 := fun h => h12 (mem_union_right _ h)
            constructor
            · intro he; apply h1n; rw [← hG1q]; exact mem_filter.mpr ⟨mem_univ _, he⟩
            · intro he; apply h2n; rw [← hG2q]; exact mem_filter.mpr ⟨mem_univ _, he⟩⟩, q'.2 i.val)),
          mem_univ _, ?_⟩
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [mkW]
          by_cases h1 : i ∈ G1
          · rw [dif_pos h1, ← hG1q] at *; exact (mem_filter.mp h1).2.symm
          · rw [dif_neg h1]
            by_cases h2 : i ∈ G2
            · rw [dif_pos h2]; rw [← hG2q] at h2; exact (mem_filter.mp h2).2.symm
            · rw [dif_neg h2]
        · simp only [mkR]
          by_cases h1 : i ∈ G1
          · rw [dif_pos h1]
          · rw [dif_neg h1]; by_cases h2 : i ∈ G2 <;> simp [h2]
      · intro _ _; rfl
    rw [hsum_bij]
    -- Relate `cm 512`, `cm 32`, `cm 4 \ cm 32` of `(mkW fR, mkR r1 r2 fR)` to `(x1, e1, x2, e2, xh, eh)`
    have hstats : ∀ (r1 : ↥G1 → L16) (r2 : ↥G2 → L16) (fR : ↥R → A),
        let p1 := fun i => P512E.nx (mkW fR i).val (mkR r1 r2 fR i)
        let t1 := P512E.nx tw.val l0
        let t1' := P512E.nx tw'.val l0
        (cm 512 p1 t1).card = hs univ {l0} r1 ∧
        (cm 512 p1 t1').card = hs univ {l0} r2 ∧
        (cm 32 p1 t1).card = hs univ {l0} r1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card ∧
        (cm 4 p1 t1 \ cm 32 p1 t1).card = hs univ (Ex 4 l0) r1 + hs univ (Ex 4 l0) r2 + (univ.filter fun i : ↥R => fR i ∈ P2).card := by
      intro r1 r2 fR
      dsimp only
      set p1 := fun i => P512E.nx (mkW fR i).val (mkR r1 r2 fR i)
      set t1 := P512E.nx tw.val l0
      set t1' := P512E.nx tw'.val l0
      have hcard_split : ∀ S : Finset I,
          S.card = (univ.filter fun i : ↥G1 => i.val ∈ S).card +
            (univ.filter fun i : ↥G2 => i.val ∈ S).card +
            (univ.filter fun i : ↥R => i.val ∈ S).card := fun S => by
        have hun : S = (S ∩ G1) ∪ (S ∩ G2) ∪ (S ∩ R) := by
          ext i; simp only [R, mem_union, mem_inter, mem_compl]
          by_cases h1 : i ∈ G1 <;> by_cases h2 : i ∈ G2 <;> tauto
        have hd1 : Disjoint (S ∩ G1) (S ∩ G2) := disjoint_left.mpr fun i h1 h2 =>
          disjoint_left.mp hdisj (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hd2 : Disjoint ((S ∩ G1) ∪ (S ∩ G2)) (S ∩ R) := disjoint_left.mpr fun i h1 h2 => by
          have hR := mem_compl.mp (mem_inter.mp h2).2
          rcases mem_union.mp h1 with h | h
          · exact hR (mem_union_left _ (mem_inter.mp h).2)
          · exact hR (mem_union_right _ (mem_inter.mp h).2)
        have hsub : ∀ T : Finset I, (S ∩ T).card = (univ.filter fun i : ↥T => i.val ∈ S).card := fun T =>
          Finset.card_bij (fun i hi => ⟨i, (mem_inter.mp hi).2⟩)
            (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hi).1⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ hmem => ⟨i, mem_inter.mpr ⟨(mem_filter.mp hmem).2, hi⟩, rfl⟩)
        conv_lhs => rw [hun]
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hsub G1, hsub G2, hsub R]
      have h512_iff : ∀ (i : I) (t : Fin (2 * go)),
          i ∈ cm 512 p1 (P512E.nx t.val l0) ↔ mkW fR i = t ∧ mkR r1 r2 fR i = l0 := fun i t => by
        unfold cm; rw [mem_filter]; simp only [mem_univ, true_and, p1, P512E.nx, Fin.ext_iff]
        have h1 := (mkW fR i).isLt; have h2 := t.isLt; have h3 := (mkR r1 r2 fR i).isLt; have h4 := l0.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have h32_iff : ∀ i : I,
          i ∈ cm 32 p1 t1 ↔ (mkW fR i).val % 2 = tw.val % 2 ∧ mkR r1 r2 fR i = l0 := fun i => by
        unfold cm; simp only [mem_filter, mem_univ, true_and, p1, t1, P512E.nx, Fin.ext_iff, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 512)]
        have h1 := (mkW fR i).isLt; have h2 := tw.isLt; have h3 := (mkR r1 r2 fR i).isLt; have h4 := l0.isLt
        omega
      have h4_iff : ∀ i : I,
          i ∈ cm 4 p1 t1 \ cm 32 p1 t1 ↔
            (mkR r1 r2 fR i).val % 4 = l0.val % 4 ∧ ¬((mkW fR i).val % 2 = tw.val % 2 ∧ mkR r1 r2 fR i = l0) := fun i => by
        rw [mem_sdiff, h32_iff]
        unfold cm; simp only [mem_filter, mem_univ, true_and, p1, t1, P512E.nx, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 512)]
        have h3 := (mkR r1 r2 fR i).isLt; have h4 := l0.isLt
        constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨by omega, hB⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcard_split]
        have c1 : (univ.filter fun i : ↥G1 => i.val ∈ cm 512 p1 t1).card = hs univ {l0} r1 := by
          unfold hs; congr 1; ext ⟨i, hi⟩; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          dsimp only [t1]; rw [h512_iff]; simp [mkW, mkR, hi]
        have c2 : (univ.filter fun i : ↥G2 => i.val ∈ cm 512 p1 t1).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro ⟨i, hi⟩ _
          have h1n : i ∉ G1 := disjoint_right.mp hdisj hi
          dsimp only [t1]; rw [h512_iff]; simp [mkW, h1n, hi, hne.symm]
        have c3 : (univ.filter fun i : ↥R => i.val ∈ cm 512 p1 t1).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro ⟨i, hi⟩ _
          have h12 := mem_compl.mp hi
          have h1n : i ∉ G1 := fun h => h12 (mem_union_left _ h)
          have h2n : i ∉ G2 := fun h => h12 (mem_union_right _ h)
          dsimp only [t1]; rw [h512_iff]; simp [mkW, h1n, h2n, (fR ⟨i, hi⟩).1.prop.1]
        rw [c1, c2, c3, add_zero, add_zero]
      · rw [hcard_split]
        have c1 : (univ.filter fun i : ↥G1 => i.val ∈ cm 512 p1 t1').card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro ⟨i, hi⟩ _
          dsimp only [t1']; rw [h512_iff]; simp [mkW, hi, hne]
        have c2 : (univ.filter fun i : ↥G2 => i.val ∈ cm 512 p1 t1').card = hs univ {l0} r2 := by
          unfold hs; congr 1; ext ⟨i, hi⟩; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          have h1n : i ∉ G1 := disjoint_right.mp hdisj hi
          dsimp only [t1']; rw [h512_iff]; simp [mkW, mkR, h1n, hi]
        have c3 : (univ.filter fun i : ↥R => i.val ∈ cm 512 p1 t1').card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro ⟨i, hi⟩ _
          have h12 := mem_compl.mp hi
          have h1n : i ∉ G1 := fun h => h12 (mem_union_left _ h)
          have h2n : i ∉ G2 := fun h => h12 (mem_union_right _ h)
          dsimp only [t1']; rw [h512_iff]; simp [mkW, h1n, h2n, (fR ⟨i, hi⟩).1.prop.2]
        rw [c1, c2, c3, zero_add, add_zero]
      · rw [hcard_split]
        congr 1; congr 1
        · unfold hs; congr 1; ext ⟨i, hi⟩; simp [h32_iff, mkW, mkR, hi]
        · unfold hs; congr 1; ext ⟨i, hi⟩
          have h1n : i ∉ G1 := disjoint_right.mp hdisj hi
          simp [h32_iff, mkW, mkR, h1n, hi, hpar]
        · congr 1; ext ⟨i, hi⟩
          have h12 := mem_compl.mp hi
          have h1n : i ∉ G1 := fun h => h12 (mem_union_left _ h)
          have h2n : i ∉ G2 := fun h => h12 (mem_union_right _ h)
          simp [h32_iff, mkW, mkR, h1n, h2n, P1]
      · rw [hcard_split]
        congr 1; congr 1
        · unfold hs; congr 1; ext ⟨i, hi⟩; simp [h4_iff, Ex, mkW, mkR, hi]; tauto
        · unfold hs; congr 1; ext ⟨i, hi⟩
          have h1n : i ∉ G1 := disjoint_right.mp hdisj hi
          simp [h4_iff, Ex, mkW, mkR, h1n, hi, hpar]; tauto
        · congr 1; ext ⟨i, hi⟩
          have h12 := mem_compl.mp hi
          have h1n : i ∉ G1 := fun h => h12 (mem_union_left _ h)
          have h2n : i ∉ G2 := fun h => h12 (mem_union_right _ h)
          simp [h4_iff, mkW, mkR, h1n, h2n, P2]
    -- Rewrite `Fwr (mkW fR) (mkR r1 r2 fR)` cleanly in terms of `(r1, r2, fR)`
    have hFwr_eq : ∀ (r1 : ↥G1 → L16) (r2 : ↥G2 → L16) (fR : ↥R → A),
        Fwr (mkW fR) (mkR r1 r2 fR) =
        let x1 := hs univ {l0} r1; let e1 := hs univ (Ex 4 l0) r1
        let x2 := hs univ {l0} r2; let e2 := hs univ (Ex 4 l0) r2
        let xh := (univ.filter fun i : ↥R => fR i ∈ P1).card
        let eh := (univ.filter fun i : ↥R => fR i ∈ P2).card
        if 1 ≤ x1 + x2 + xh then
          (umean (↥(univ : Finset ↥G1) → Om0) fun v1 =>
            fr4 dg0 univ l0 r1 v1 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G1) (fr4 dg0 univ l0 r1 v1)) : ℚ)) *
          (umean (↥(univ : Finset ↥G2) → Om0) fun v2 =>
            fr4 dg0 univ l0 r2 v2 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G2) (fr4 dg0 univ l0 r2 v2)) : ℚ)) *
          ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
        else 0 := fun r1 r2 fR => by
      have ⟨hs1, hs2, hs3, hs4⟩ := hstats r1 r2 fR
      have ⟨hG1m, hG2m⟩ := hmkG fR
      dsimp only [Fwr]
      rw [hs1, hs2, hs3, hs4]
      have h1 : ∀ (G : Finset I) (rG : ↥G → L16) (r : I → L16) (hGe : ∀ i : ↥G, r i.val = rG i),
          (umean (↥G → Om0) fun v => fr4 dg0 univ l0 (fun i : ↥G => r i.val) (fun i => v i.val) *
            (beta0Val (sc8 (scE 255) G.card (fr4 dg0 univ l0 (fun i : ↥G => r i.val) (fun i => v i.val))) : ℚ)) =
          (umean (↥(univ : Finset ↥G) → Om0) fun v => fr4 dg0 univ l0 rG v *
            (beta0Val (sc8 (scE 255) (Fintype.card ↥G) (fr4 dg0 univ l0 rG v)) : ℚ)) := fun G rG r hGe => by
        have hreq : (fun i : ↥G => r i.val) = rG := funext hGe
        rw [hreq, Fintype.card_coe]
        let eU : (↥G → Om0) ≃ (↥(univ : Finset ↥G) → Om0) :=
          { toFun := fun v i => v i.val, invFun := fun v i => v ⟨i, mem_univ i⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact umean_equiv eU (fun v => fr4 dg0 univ l0 rG v *
          (beta0Val (sc8 (scE 255) G.card (fr4 dg0 univ l0 rG v)) : ℚ))
      have hpos12 : 1 ≤ G1.card ∧ 1 ≤ G2.card := by omega
      generalize hG1' : G1of (mkW fR) = G1'
      generalize hG2' : G2of (mkW fR) = G2'
      have he1 : G1' = G1 := hG1'.symm.trans hG1m
      have he2 : G2' = G2 := hG2'.symm.trans hG2m
      clear hG1' hG2'
      subst G1'; subst G2'
      split_ifs with hA hB
      · rw [h1 G1 r1 (mkR r1 r2 fR) (fun ⟨i, hi⟩ => by simp [mkR, hi]),
            h1 G2 r2 (mkR r1 r2 fR) (fun ⟨i, hi⟩ => by have h1n : i ∉ G1 := disjoint_right.mp hdisj hi; simp [mkR, h1n, hi])]
      · exfalso; exact hB hA.2.2
      · exfalso; exact hA ⟨hpos12.1, hpos12.2, by omega⟩
      · rfl
    simp_rw [hFwr_eq]
    -- Partition `r1` by `(x1, e1)`, `r2` by `(x2, e2)`, `fR` by `(xh, eh)`
    let g1 : (↥G1 → L16) → ℚ := fun r1 => umean (↥(univ : Finset ↥G1) → Om0) fun v1 =>
      fr4 dg0 univ l0 r1 v1 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G1) (fr4 dg0 univ l0 r1 v1)) : ℚ)
    let g2 : (↥G2 → L16) → ℚ := fun r2 => umean (↥(univ : Finset ↥G2) → Om0) fun v2 =>
      fr4 dg0 univ l0 r2 v2 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G2) (fr4 dg0 univ l0 r2 v2)) : ℚ)
    have hsplit1 : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] {n : ℕ} (hZ : Fintype.card Z = n) (F : (Z → L16) → ℕ → ℕ → ℚ),
        (∑ r : Z → L16, F r (hs univ {l0} r) (hs univ (Ex 4 l0) r)) =
        ∑ x ∈ range (n + 1), ∑ e ∈ range (n - x + 1),
          ∑ r ∈ univ.filter (fun r : Z → L16 => hs univ {l0} r = x ∧ hs univ (Ex 4 l0) r = e), F r x e := by
      intro Z _ _ n hZ F
      have hxe : ∀ r : Z → L16, hs univ {l0} r + hs univ (Ex 4 l0) r ≤ n := fun r => by
        unfold hs
        rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 =>
          disjoint_left.mp (not_Ex 4 l0) (mem_filter.mp h1).2 (mem_filter.mp h2).2), ← hZ]
        exact card_le_univ _
      rw [← sum_fiberwise_of_maps_to (g := fun r : Z → L16 => hs univ {l0} r) (t := range (n + 1))]
      · refine sum_congr rfl fun x hx => ?_
        rw [← sum_fiberwise_of_maps_to (g := fun r : Z → L16 => hs univ (Ex 4 l0) r) (t := range (n - x + 1))]
        · refine sum_congr rfl fun e he => ?_
          have hfeq : ((univ.filter fun r : Z → L16 => hs univ {l0} r = x).filter fun r => hs univ (Ex 4 l0) r = e) =
              univ.filter fun r : Z → L16 => hs univ {l0} r = x ∧ hs univ (Ex 4 l0) r = e := by
            ext r; simp [and_assoc]
          rw [hfeq]; exact sum_congr rfl fun r hr => by
            simp only [mem_filter] at hr; rw [hr.2.1, hr.2.2]
        · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; have := hxe r; omega
      · intro r _; simp only [mem_range]; have := hxe r; omega
    have hsplitR : ∀ F : ℕ → ℕ → ℚ,
        (∑ fR : ↥R → A, F (univ.filter fun i : ↥R => fR i ∈ P1).card (univ.filter fun i : ↥R => fR i ∈ P2).card) =
        ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1), (PremC go (q - S) xh eh : ℚ) * F xh eh := fun F => by
      obtain ⟨hdP, hP1, hP2, hP3⟩ := card_rem_classes hgo tw tw' hne hpar l0
      have hxe : ∀ fR : ↥R → A,
          (univ.filter fun i : ↥R => fR i ∈ P1).card + (univ.filter fun i : ↥R => fR i ∈ P2).card ≤ q - S := fun fR => by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 =>
          disjoint_left.mp hdP (mem_filter.mp h1).2 (mem_filter.mp h2).2), ← hRcard, ← Fintype.card_coe R]
        exact card_le_univ _
      rw [← sum_fiberwise_of_maps_to (g := fun fR : ↥R → A => (univ.filter fun i : ↥R => fR i ∈ P1).card) (t := range (q - S + 1))]
      · refine sum_congr rfl fun xh hxh => ?_
        rw [← sum_fiberwise_of_maps_to (g := fun fR : ↥R → A => (univ.filter fun i : ↥R => fR i ∈ P2).card) (t := range (q - S - xh + 1))]
        · refine sum_congr rfl fun eh heh => ?_
          have hfeq : ((univ.filter fun fR : ↥R → A => (univ.filter fun i : ↥R => fR i ∈ P1).card = xh).filter
              fun fR => (univ.filter fun i : ↥R => fR i ∈ P2).card = eh) =
              univ.filter fun fR : ↥R → A => (univ.filter fun i : ↥R => fR i ∈ P1).card = xh ∧
                (univ.filter fun i : ↥R => fR i ∈ P2).card = eh := by
            ext fR; simp only [mem_filter, mem_univ, true_and]
          rw [hfeq]
          have hcon : ∀ fR ∈ univ.filter (fun fR : ↥R → A => (univ.filter fun i : ↥R => fR i ∈ P1).card = xh ∧
              (univ.filter fun i : ↥R => fR i ∈ P2).card = eh),
              F (univ.filter fun i : ↥R => fR i ∈ P1).card (univ.filter fun i : ↥R => fR i ∈ P2).card = F xh eh := fun fR hfR => by
            simp only [mem_filter] at hfR; rw [hfR.2.1, hfR.2.2]
          rw [sum_congr rfl hcon, sum_const, nsmul_eq_mul]
          congr 1
          have hcc := card_three_class P1 P2 hdP R xh eh
          rw [hRcard, hP3, hP1, hP2, if_pos (by have := mem_range.mp hxh; have := mem_range.mp heh; omega)] at hcc
          unfold PremC; exact_mod_cast hcc
        · intro fR hfR; simp only [mem_filter, mem_range] at hfR ⊢; have := hxe fR; omega
      · intro fR _; simp only [mem_range]; have := hxe fR; omega
    -- Apply `hsplit1` on `r1`, `r2` and `hsplitR` on `fR`!
    have hstep1 := hsplit1 (Z := ↥G1) (Fintype.card_coe G1 ▸ hG1) (fun r1 x1 e1 =>
      ∑ r2 : ↥G2 → L16, ∑ fR : ↥R → A,
        let x2 := hs univ {l0} r2; let e2 := hs univ (Ex 4 l0) r2
        let xh := (univ.filter fun i : ↥R => fR i ∈ P1).card
        let eh := (univ.filter fun i : ↥R => fR i ∈ P2).card
        if 1 ≤ x1 + x2 + xh then
          g1 r1 * g2 r2 * ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
        else 0)
    change (∑ r1 : ↥G1 → L16, ∑ r2 : ↥G2 → L16, ∑ fR : ↥R → A, _) = _ at hstep1
    rw [hstep1]
    refine sum_le_sum fun x1 hx1 => sum_le_sum fun e1 he1 => ?_
    -- Pull `∑ r1` inside `∑ r2` and apply `hsplit1` on `r2` + `hsplitR` on `fR`
    have h1n : ∀ r1 : ↥G1 → L16, 0 ≤ g1 r1 := fun r1 => umean_nonneg fun v1 => mul_nonneg (fr4_nn _ _ _ _) (Nat.cast_nonneg _)
    have h2n : ∀ r2 : ↥G2 → L16, 0 ≤ g2 r2 := fun r2 => umean_nonneg fun v2 => mul_nonneg (fr4_nn _ _ _ _) (Nat.cast_nonneg _)
    have hr1_bd : (∑ r1 ∈ univ.filter (fun r1 : ↥G1 → L16 => hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1), g1 r1) ≤
        (L0B w0 s1 x1 e1 : ℚ) / 2 ^ 32 := by
      have hl := lw0_beta_bound hLaw (Z := ↥G1) (s1 := s1) (x1 := x1) (e1 := e1) (by omega) (Fintype.card_coe G1 ▸ hG1)
        (by have := mem_range.mp hx1; have := mem_range.mp he1; omega) l0
      have hcard : (Fintype.card (↥G1 → L16) : ℚ) = (16 : ℚ) ^ s1 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hG1]; push_cast; rfl
      have hsum_eq' : (∑ r1 ∈ univ.filter (fun r1 : ↥G1 → L16 => hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1), g1 r1) =
          (umean (↥G1 → L16) fun r1 => umean (↥(univ : Finset ↥G1) → Om0) fun v1 =>
            if hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1 then
              fr4 dg0 univ l0 r1 v1 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G1) (fr4 dg0 univ l0 r1 v1)) : ℚ)
            else 0) * (16 : ℚ) ^ s1 := by
        unfold umean; rw [hcard, div_mul_cancel₀ _ (by positivity)]
        rw [sum_filter]
        refine sum_congr rfl fun r1 _ => ?_
        by_cases hc : hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1
        · rw [if_pos hc]; exact umean_congr fun v1 => (if_pos hc).symm
        · rw [if_neg hc]; exact ((umean_congr fun v1 => if_neg hc).trans (umean_const _ 0)).symm
      rw [hsum_eq', le_div_iff₀ (by positivity), mul_assoc]
      exact hl
    have hr2_bd : ∀ x2 ∈ range (S - s1 + 1), ∀ e2 ∈ range (S - s1 - x2 + 1),
        (∑ r2 ∈ univ.filter (fun r2 : ↥G2 → L16 => hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2), g2 r2) ≤
        (L0B w0 (S - s1) x2 e2 : ℚ) / 2 ^ 32 := fun x2 hx2 e2 he2 => by
      have hl := lw0_beta_bound hLaw (Z := ↥G2) (s1 := S - s1) (x1 := x2) (e1 := e2) (by omega) (Fintype.card_coe G2 ▸ hG2)
        (by have := mem_range.mp hx2; have := mem_range.mp he2; omega) l0
      have hcard : (Fintype.card (↥G2 → L16) : ℚ) = (16 : ℚ) ^ (S - s1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hG2]; push_cast; rfl
      have hsum_eq' : (∑ r2 ∈ univ.filter (fun r2 : ↥G2 → L16 => hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2), g2 r2) =
          (umean (↥G2 → L16) fun r2 => umean (↥(univ : Finset ↥G2) → Om0) fun v2 =>
            if hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2 then
              fr4 dg0 univ l0 r2 v2 * (beta0Val (sc8 (scE 255) (Fintype.card ↥G2) (fr4 dg0 univ l0 r2 v2)) : ℚ)
            else 0) * (16 : ℚ) ^ (S - s1) := by
        unfold umean; rw [hcard, div_mul_cancel₀ _ (by positivity)]
        rw [sum_filter]
        refine sum_congr rfl fun r2 _ => ?_
        by_cases hc : hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2
        · rw [if_pos hc]; exact umean_congr fun v2 => (if_pos hc).symm
        · rw [if_neg hc]; exact ((umean_congr fun v2 => if_neg hc).trans (umean_const _ 0)).symm
      rw [hsum_eq', le_div_iff₀ (by positivity), mul_assoc]
      exact hl
    -- Factor out `g1 r1`, then `g2 r2`, then `hsplitR`
    have hfac1 : (∑ r1 ∈ univ.filter (fun r1 : ↥G1 → L16 => hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1),
        ∑ r2 : ↥G2 → L16, ∑ fR : ↥R → A,
          if 1 ≤ x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card then
            g1 r1 * g2 r2 * ((al (x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
              (e1 + hs univ (Ex 4 l0) r2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x1 8) : ℚ) *
              (al (x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
              (e1 + hs univ (Ex 4 l0) r2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min (hs univ {l0} r2) 8) : ℚ) / 2 ^ 198)
          else 0) =
        (∑ r1 ∈ univ.filter (fun r1 : ↥G1 → L16 => hs univ {l0} r1 = x1 ∧ hs univ (Ex 4 l0) r1 = e1), g1 r1) *
        (∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
          (∑ r2 ∈ univ.filter (fun r2 : ↥G2 → L16 => hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2), g2 r2) *
          ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
            (PremC go (q - S) xh eh : ℚ) *
            (if 1 ≤ x1 + x2 + xh then
              ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
            else 0)) := by
      have hinner1 : ∀ r1 : ↥G1 → L16,
          (∑ r2 : ↥G2 → L16, ∑ fR : ↥R → A,
            if 1 ≤ x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card then
              g1 r1 * g2 r2 * ((al (x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
                (e1 + hs univ (Ex 4 l0) r2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x1 8) : ℚ) *
                (al (x1 + hs univ {l0} r2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
                (e1 + hs univ (Ex 4 l0) r2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min (hs univ {l0} r2) 8) : ℚ) / 2 ^ 198)
            else 0) =
          g1 r1 * ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
            (∑ r2 ∈ univ.filter (fun r2 : ↥G2 → L16 => hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2), g2 r2) *
            ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
              (PremC go (q - S) xh eh : ℚ) *
              (if 1 ≤ x1 + x2 + xh then
                ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
              else 0) := fun r1 => by
        rw [hsplit1 (Z := ↥G2) (Fintype.card_coe G2 ▸ hG2) (fun r2 x2 e2 => ∑ fR : ↥R → A,
          if 1 ≤ x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card then
            g1 r1 * g2 r2 * ((al (x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
              (e1 + e2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x1 8) : ℚ) *
              (al (x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
              (e1 + e2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x2 8) : ℚ) / 2 ^ 198)
          else 0)]
        rw [mul_sum]
        refine sum_congr rfl fun x2 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e2 _ => ?_
        have hstep2 : ∀ r2 : ↥G2 → L16,
            (∑ fR : ↥R → A,
              if 1 ≤ x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card then
                g1 r1 * g2 r2 * ((al (x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
                  (e1 + e2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x1 8) : ℚ) *
                  (al (x1 + x2 + (univ.filter fun i : ↥R => fR i ∈ P1).card)
                  (e1 + e2 + (univ.filter fun i : ↥R => fR i ∈ P2).card) (min x2 8) : ℚ) / 2 ^ 198)
              else 0) =
            g1 r1 * g2 r2 * ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
              (PremC go (q - S) xh eh : ℚ) *
              (if 1 ≤ x1 + x2 + xh then
                ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
              else 0) := fun r2 => by
          rw [← hsplitR (fun xh eh => if 1 ≤ x1 + x2 + xh then
            ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
            else 0), mul_sum]
          refine sum_congr rfl fun fR _ => by split_ifs <;> ring
        simp_rw [hstep2, ← sum_mul, ← mul_sum, mul_assoc]
      simp_rw [hinner1, ← sum_mul]
    rw [hfac1]
    have hnnR : ∀ x2 e2, 0 ≤ ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
        (PremC go (q - S) xh eh : ℚ) *
        (if 1 ≤ x1 + x2 + xh then
          ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
        else 0) := fun x2 e2 => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (by split_ifs; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _); exact le_rfl)
    have hnn2 : 0 ≤ ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
        (∑ r2 ∈ univ.filter (fun r2 : ↥G2 → L16 => hs univ {l0} r2 = x2 ∧ hs univ (Ex 4 l0) r2 = e2), g2 r2) *
        ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
          (PremC go (q - S) xh eh : ℚ) *
          (if 1 ≤ x1 + x2 + xh then
            ((al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) : ℚ) * (al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8) : ℚ) / 2 ^ 198)
          else 0) := sum_nonneg fun x2 _ => sum_nonneg fun e2 _ => mul_nonneg (sum_nonneg fun r2 _ => h2n r2) (hnnR x2 e2)
    refine (mul_le_mul hr1_bd (sum_le_sum fun x2 hx2 => sum_le_sum fun e2 he2 =>
      mul_le_mul_of_nonneg_right (hr2_bd x2 hx2 e2 he2) (hnnR x2 e2)) hnn2
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))).trans (le_of_eq ?_)
    rw [mul_sum]; refine sum_congr rfl fun x2 _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun e2 _ => ?_
    rw [← mul_assoc, mul_sum]; refine sum_congr rfl fun xh _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun eh _ => by split_ifs <;> ring
  -- Step 4: Sum `hgp_bound` over `S`, `s1`, `gp` (multiplies by `q.choose S * S.choose s1`), collapse to `csSumQ`, and apply `hchk`!
  have htot : (∑ S ∈ Icc 2 q, ∑ s1 ∈ Icc 1 (S - 1),
      ∑ gp ∈ (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = S - s1),
        ∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = gp.1 ∧ G2of w = gp.2), ∑ r : I → L16, Fwr w r) ≤
      (csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q Al : ℚ) / 2 ^ 262 := by
    have h1 : (∑ S ∈ Icc 2 q, ∑ s1 ∈ Icc 1 (S - 1),
        ∑ gp ∈ (univ : Finset (Finset I × Finset I)).filter (fun p => Disjoint p.1 p.2 ∧ p.1.card = s1 ∧ p.2.card = S - s1),
          ∑ w ∈ univ.filter (fun w : I → Fin (2 * go) => G1of w = gp.1 ∧ G2of w = gp.2), ∑ r : I → L16, Fwr w r) ≤
        ((∑ S ∈ Icc 2 q, ∑ s1 ∈ Icc 1 (S - 1),
          q.choose S * S.choose s1 *
          ∑ x1 ∈ range (s1 + 1), ∑ e1 ∈ range (s1 - x1 + 1),
          ∑ x2 ∈ range (S - s1 + 1), ∑ e2 ∈ range (S - s1 - x2 + 1),
          ∑ xh ∈ range (q - S + 1), ∑ eh ∈ range (q - S - xh + 1),
            if 1 ≤ x1 + x2 + xh then
              L0B w0 s1 x1 e1 * L0B w0 (S - s1) x2 e2 * PremC go (q - S) xh eh *
              al (x1 + x2 + xh) (e1 + e2 + eh) (min x1 8) * al (x1 + x2 + xh) (e1 + e2 + eh) (min x2 8)
            else 0 : ℕ) : ℚ) / 2 ^ 262 := by
      refine (sum_le_sum fun S hS => sum_le_sum fun s1 hs1 => sum_le_sum fun gp hgp => hgp_bound S hS s1 hs1 gp hgp).trans (le_of_eq ?_)
      rw [Nat.cast_sum, sum_div]
      refine sum_congr rfl fun S hS => ?_
      rw [Nat.cast_sum, sum_div]
      refine sum_congr rfl fun s1 hs1 => ?_
      simp only [mem_Icc] at hS hs1
      rw [sum_const, nsmul_eq_mul, card_disjoint_pairs hI (show s1 + (S - s1) ≤ q by omega),
        show s1 + (S - s1) = S by omega]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_div_assoc]
      congr 1
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun x1 _ => ?_
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun e1 _ => ?_
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun x2 _ => ?_
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun e2 _ => ?_
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun xh _ => ?_
      rw [Nat.cast_sum, sum_div]; refine sum_congr rfl fun eh _ => ?_
      split_ifs
      · simp only [Nat.cast_mul]
        rw [show (2 : ℚ) ^ 262 = 2 ^ 32 * 2 ^ 32 * 2 ^ 198 by rw [← pow_add, ← pow_add]]
        ring
      · rw [Nat.cast_zero, zero_div]
    refine h1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_eq ?_)) (by positivity))
    rw [hsum_eq]
    exact (wcoef_sum_eq w0 go q al).symm
  -- Final step: apply `hchk`!
  refine (div_le_div_of_nonneg_right htot (by positivity)).trans ?_
  rw [div_div]
  have hgo1 : (0 : ℚ) < ((go - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < go - 1 by omega)
  have hchkQ : (((go - 1 : ℕ) : ℚ) * (csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q Al : ℚ)) * 2 ^ 58 ≤
      (csB : ℚ) * (32 * go : ℚ) ^ q := by
    have h := Nat.cast_le (α := ℚ).mpr hchk
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    have hAl_eq : (rl (q + 1) fun s => rl (q - s + 1) fun E => rl (min s 8 + 1) fun a =>
        alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (at3 V a (s - a) E)) = Al := by
      dsimp only [Al]; rw [← hal]
    rwa [hAl_eq] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow320 : (2 : ℚ) ^ 320 = 2 ^ 58 * 2 ^ 262 := by rw [← pow_add]
  rw [hpow320]
  calc (csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q Al : ℚ) * (((go - 1 : ℕ) : ℚ) * (2 ^ 58 * 2 ^ 262))
      = (((go - 1 : ℕ) : ℚ) * (csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q Al : ℚ) * 2 ^ 58) * 2 ^ 262 := by ring
    _ ≤ ((csB : ℚ) * (32 * go : ℚ) ^ q) * 2 ^ 262 := mul_le_mul_of_nonneg_right hchkQ (by positivity)
    _ = (csB : ℚ) * (2 ^ 262 * (32 * go : ℚ) ^ q) := by ring

/-- `KB28` satisfies `KOK 313 28` and the Round-1 law for all `s ≤ 28`. -/
theorem kb28_spec : ∃ w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    KOK 313 28 (fun s => min s 8 + 1) KB28 w ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16),
      ∀ s ≤ 28, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
        lwU dg1 2 (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ) := by
  obtain ⟨K, w, hK, hKOK, hLaw⟩ := lw1_ok (wB (q := 28) le_rfl)
  have hKB := KB28c
  rw [← P512E.ot1.2.1, ← P512E.ot1.2.2, hK] at hKB
  have hEq : K = KB28 := eq4_ok (P512E.bN_ok hKB)
  subst hEq
  exact ⟨w, hKOK, hLaw⟩

/-- Generic `rk1` soundness: if `K` satisfies `KOK W 28` and the Round-1 law for `s ≤ 28`,
then `rk1` on an `At2w μ q` table produces an `At1 μ q` table for any `q ≤ 28`. -/
theorem rk1_at1_gen {μ : P512E.Mo2} {q : ℕ} (H : PWE.MOK μ) (hq : q ≤ 28)
    {K : List (List (List (List ℕ)))} {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hKOK : KOK μ.W 28 (fun s => min s 8 + 1) K w)
    (hLaw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16),
      ∀ s ≤ 28, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
        lwU dg1 (μ.p + 1) (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ))
    {V : List (List (List ℕ))} (hV : P512E.At2w μ q V) :
    ∃ V', At1 μ q V' ∧ ∀ k, rk1 μ.p μ.W 50 q K V k = k V' := by
  have hW : 0 < μ.W := by have := (H.wd q hq).wd; omega
  have hM : 2 ^ (4 * q + 33) * P512S.mN (50 + μ.p) μ.E 12 + 2 ^ (4 * q + 32) < 2 ^ μ.W :=
    P512E.le4 hq (by omega) H.m1
  have hU := PWE.U2_mass H hq
  have hsh : P512E.KSh q (fun s => min s 8 + 1) K (fun s c x e => pkD μ.W 16 (w s c x e)) :=
    fun s hs => hKOK.sh s (hs.trans hq)
  have N : ∀ s c h o, s + h + o = q → c < min s 8 + 1 → _ := fun s c h o hs hc =>
    P512E.newE_eq (t := 1) (c := c) (p := μ.p) (W := μ.W) (J := 50) H.hp hW (by norm_num) hs hM
      (hKOK.mass s (by omega) c hc) (κ := fun s c x e => pkD μ.W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h =>
      pkD μ.W (50 + μ.p) (P512E.U1G 50 (50 + μ.p) q w (P512E.U2G μ q) c b h),
    ⟨P512E.U1G 50 (50 + μ.p) q w (P512E.U2G μ q), rfl, fun c b h => ?_, fun {I} _ _ hI => ?_⟩, fun k => ?_⟩
  · unfold P512E.U1G
    split_ifs with hr
    · exact (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).2
    · simp
  · intro p' t hp' ht l π i hi
    have hB : PWS.Bd I scQ ls μ.L (μ.p + 1) 50 (50 + μ.p) μ.E 12 (P512E.U2G μ q) := fun p t l i hi => by
      refine (PWS.rounds_ok (I := I) hI (by have := H.hp; omega) H.L0 (H.law.mono hq)
        (fun s x hs => H.r8 s x (hs.trans hq)) (fun s c x e hs => H.top s c x e (hs.trans hq))
        (T := fun c => slot μ.W0 (nth 0 μ.T c)) (fun a ha => H.last a (ha.trans hq)) 12 p t l i hi).trans (le_of_eq ?_)
      have h1 := card_le_card (P512S.clA_sub p t)
      have h2 := card_le_card (P512S.clG_sub p t)
      have h3 : (P512S.clL p t).card ≤ q := hI ▸ card_le_univ _
      unfold P512E.U2G; rw [if_pos (by omega)]; rfl
    refine (PWE.bd1_ok hI (by have := H.hp; omega) H.L0 (fun M l s hs => hLaw M l s (hs.trans hq))
      hKOK.top hB p' t hp' ht l π i hi).trans (le_of_eq ?_)
    have e1 := card3 (sub32 (c := 4) (by norm_num) p' t)
    have e2 := card_oM hp' ht
    have e3 : (oM p' t).card ≤ (cm 32 p' t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
    unfold P512E.U1G; rw [if_pos (by omega)]
  · unfold rk1
    rw [P512E.rdE_eq]
    refine (P512E.rndE_eq hsh _ 1 hV _).trans ((force3_eq _ _).trans (congrArg k ?_))
    refine (P512E.arr_rep (q := q) fun s c h o => P512E.newE (P512E.rdF μ.p μ.W 50 (4 * q + 32)) 1
      (fun s c x e => pkD μ.W 16 (w s c x e)) (fun c b k => pkD μ.W (50 + μ.p) (P512E.U2G μ q c b k)) s c h o).trans ?_
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    refine (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).1.trans ?_
    refine pkD_congr fun i _ => ?_
    unfold P512E.U1G; rw [if_pos (by omega)]; rfl

/-- Running `rk1 1 313 50 q KB28` on an `At2w mB q` table produces an `At1 mB q` table for any `q ≤ 28`. -/
theorem rk1_at1 {q : ℕ} (hq : q ≤ 28) {V : List (List (List ℕ))} (hV : P512E.At2w mB q V) :
    ∃ V', At1 mB q V' ∧ ∀ k, rk1 1 313 50 q KB28 V k = k V' := by
  obtain ⟨w, hKOK, hLaw⟩ := kb28_spec
  exact rk1_at1_gen okB hq hKOK hLaw hV

def CS1B : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55708842857266935766280818817214055220885773455720449, 126777158276365344889636822347961620222028517845499905, 278027801076389743861268130887819345759142172021489665, 589916619584669490731606634894537820935447568728457217, 1213951358435327547774790997178332465000101169907700958, 2433864527841511478649442528282540301760285762636952481, 4760519139577698001452438626158519530572673971275393907, 9102853398140279094785717762830177158013800574076510266, 17047781449974990151471207820034647940952110039582482663, 31313013129529523826797115839693767278800549472171340744, 56485701414374039536698258248106691277009640722726271380, 100190677990485819139645622999536613874679779737123764083, 174953202433586141571201863179590247381982196356931687209, 301068966888016279137885960575007743540327361093762648207, 510941257957889995660779752938953932854262886527679543979, 855809845752568811957550683505564084342113857955907379297],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10976872194223835055540986405622829217768163879419905, 24587464729662639297395605465748816106932623200223233, 53205704286883962064315038438513168213614898800754689, 111626945362791711653456856132714254478653687880220673, 227514589095098096452448547334386671166206267535635770, 452522106645785477490512041506968863454285339016801543, 879178378214325746116300792671071810338082352020107150, 1671599128009173111539184149275388822393616387211689904, 3115355046580329086910837126484002338937412052474266805, 5700372935963313208563126217144643775042985402540193136, 10252654734498510380643747373871131617112691255091205707, 18144864174418682246287900616864582604468162146680110441, 31628765740132351473468778233407824716906162365491391774, 54358623326683969906146308550321474191969452645848475647, 92189011907833650811616203119470011176410217621112745189, 154373238694202387719765087250610790494111078562389564937]]

noncomputable def cs1B (k q : ℕ) : ℕ := nth 0 (nth [] CS1B k) q

noncomputable def csCheckOne (C : List (List ℕ)) (BSe : List (List (List (List ℕ)))) (Pr8 Pr16 : List (List ℕ))
    (maskE mask313 mask26 wP0 wP1 : ℕ) (bSq : List ℕ) (q : ℕ) (V : List (List (List ℕ))) : ℕ :=
  force3 (rl (Nat.succ q) fun s => rl (Nat.succ (Nat.sub q s)) fun E => rl (Nat.succ (min s 8)) fun a =>
    alpha0Cell wP0 bSq mask313 mask26 (at3 V a (Nat.sub s a) E)) fun a0 =>
  force3 (rl (Nat.succ q) fun s => rl (Nat.succ (Nat.sub q s)) fun E => rl (Nat.succ (min s 8)) fun a =>
    alpha0Cell wP1 bSq mask313 mask26 (at3 V a (Nat.sub s a) E)) fun a1 =>
  let s0 := csSumQ C BSe Pr8 maskE q a0
  let s1 := csSumQ C BSe Pr16 maskE q a1
  let ok0 := Nat.ble (Nat.shiftLeft (Nat.mul 7 s0) 58) (Nat.mul (cs1B 0 q) (Nat.pow 256 q))
  let ok1 := Nat.ble (Nat.shiftLeft (Nat.mul 15 s1) 58) (Nat.mul (cs1B 1 q) (Nat.pow 512 q))
  if ok0 && ok1 then 1 else 0

noncomputable def csCheckAll (K : List (List (List (List ℕ)))) : ℕ :=
  force2 (chT 28) fun C =>
  force2 (peTab K) fun P =>
  force4 (bseTab C P) fun BSe =>
  force2 (premTab C 8) fun Pr8 =>
  force2 (premTab C 16) fun Pr16 =>
  force (Nat.sub (Nat.shiftLeft 1 W_E) 1) fun maskE =>
  force (Nat.sub (Nat.shiftLeft 1 313) 1) fun mask313 =>
  force (Nat.sub (Nat.shiftLeft 1 8138) 1) fun mask26 =>
  force (wPoly 0) fun wP0 =>
  force (wPoly 1) fun wP1 =>
  force1 beta0SqL fun bSq =>
    let chk := csCheckOne C BSe Pr8 Pr16 maskE mask313 mask26 wP0 wP1 bSq
    let chk13 := midW mB 13 12 (P512.init 13 mB.T) (fun V => rk1 1 313 50 13 KB28 V (chk 13))
    let chk14 := midW mB 14 12 (P512.init 14 mB.T) (fun V => rk1 1 313 50 14 KB28 V (chk 14))
    let chk15 := midW mB 15 12 (P512.init 15 mB.T) (fun V => rk1 1 313 50 15 KB28 V (chk 15))
    let chk16 := midW mB 16 12 (P512.init 16 mB.T) (fun V => rk1 1 313 50 16 KB28 V (chk 16))
    if Nat.beq chk13 1 && Nat.beq chk14 1 && Nat.beq chk15 1 && Nat.beq chk16 1 &&
      Nat.beq (chk 17 NB17) 1 &&
      Nat.beq (chk 18 NB18) 1 &&
      Nat.beq (chk 19 NB19) 1 &&
      Nat.beq (chk 20 NB20) 1 &&
      Nat.beq (chk 21 NB21) 1 &&
      Nat.beq (chk 22 NB22) 1 &&
      Nat.beq (chk 23 NB23) 1 &&
      Nat.beq (chk 24 NB24) 1 &&
      Nat.beq (chk 25 NB25) 1 &&
      Nat.beq (chk 26 NB26) 1 &&
      Nat.beq (chk 27 NB27) 1 &&
      Nat.beq (chk 28 NB28) 1
    then 1 else 0

theorem bool_of_ite_one {b : Bool} (h : (if b = true then (1 : ℕ) else 0) = 1) : b = true := by
  cases b <;> simp at h ⊢

/-- Extract the arithmetic check from `csCheckOne ... q V = 1`. -/
theorem csCheckOne_ok {q k : ℕ} {V : List (List (List ℕ))} (hk : k < 2)
    (h1 : csCheckOne (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) 8) (premTab (chT 28) 16)
      (2 ^ W_E - 1) (2 ^ 313 - 1) (2 ^ 8138 - 1) (wPoly 0) (wPoly 1) beta0SqL q V = 1) :
    let go := if k = 0 then 8 else 16
    ((go - 1) * csSumQ (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) go) (2 ^ W_E - 1) q
      (rl (q + 1) fun s => rl (q - s + 1) fun E => rl (min s 8 + 1) fun a =>
        alpha0Cell (wPoly k) beta0SqL (2 ^ 313 - 1) (2 ^ 8138 - 1) (at3 V a (s - a) E))) * 2 ^ 58 ≤
      cs1B k q * (32 * go) ^ q := by
  unfold csCheckOne at h1
  simp only [force3_eq] at h1
  have hb := Bool.and_eq_true _ _ |>.mp (bool_of_ite_one h1)
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · have hle := Nat.le_of_ble_eq_true hb.1
    simpa [Nat.shiftLeft_eq] using hle
  · have hle := Nat.le_of_ble_eq_true hb.2
    simpa [Nat.shiftLeft_eq] using hle

/-- Unpack `csCheckAll JA28 = 1` into `∃ V, At1 mB q V ∧ csCheckOne ... q V = 1` for every `13 ≤ q ≤ 28`. -/
theorem csCheckAll_at {q : ℕ} (hAll : csCheckAll JA28 = 1) (h13 : 13 ≤ q) (hq : q ≤ 28) :
    ∃ V, At1 mB q V ∧ csCheckOne (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) 8) (premTab (chT 28) 16)
      (2 ^ W_E - 1) (2 ^ 313 - 1) (2 ^ 8138 - 1) (wPoly 0) (wPoly 1) beta0SqL q V = 1 := by
  unfold csCheckAll at hAll
  rw [force2_eq, force2_eq, force4_eq, force2_eq, force2_eq, force_eq, force_eq, force_eq,
      force_eq, force_eq, force1_eq] at hAll
  have hshE : Nat.sub (Nat.shiftLeft 1 W_E) 1 = 2 ^ W_E - 1 := by simp [Nat.shiftLeft_eq]
  have hsh313 : Nat.sub (Nat.shiftLeft 1 313) 1 = 2 ^ 313 - 1 := by simp [Nat.shiftLeft_eq]
  have hsh8138 : Nat.sub (Nat.shiftLeft 1 8138) 1 = 2 ^ 8138 - 1 := by simp [Nat.shiftLeft_eq]
  rw [hshE, hsh313, hsh8138] at hAll
  generalize hchkDef : csCheckOne (chT 28) (bseTab (chT 28) (peTab JA28)) (premTab (chT 28) 8) (premTab (chT 28) 16)
    (2 ^ W_E - 1) (2 ^ 313 - 1) (2 ^ 8138 - 1) (wPoly 0) (wPoly 1) beta0SqL = chk at hAll ⊢
  have hall := bool_of_ite_one hAll
  simp only [Bool.and_eq_true, Nat.beq_eq] at hall
  have hmid : ∀ {q' : ℕ}, q' ≤ 28 →
      midW mB q' 12 (P512.init q' mB.T) (fun V => rk1 1 313 50 q' KB28 V (chk q')) = 1 →
      ∃ V, At1 mB q' V ∧ chk q' V = 1 := fun {q'} hq' hc => by
    obtain ⟨V0, hV0, hM⟩ := midW_ok okB hq' (j := 0) (n := 12) rfl (at2_0 okB)
    obtain ⟨V1, hV1, hR⟩ := rk1_at1 hq' hV0
    rw [hM, hR] at hc
    exact ⟨V1, hV1, hc⟩
  have hcases : q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨
      q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmid (by decide) hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact hmid (by decide) hall.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hmid (by decide) hall.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact hmid (by decide) hall.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact ⟨NB17, NB17a, hall.1.1.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨NB18, NB18a, hall.1.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨NB19, NB19a, hall.1.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨NB20, NB20a, hall.1.1.1.1.1.1.1.1.2⟩
  · exact ⟨NB21, NB21a, hall.1.1.1.1.1.1.1.2⟩
  · exact ⟨NB22, NB22a, hall.1.1.1.1.1.1.2⟩
  · exact ⟨NB23, NB23a, hall.1.1.1.1.1.2⟩
  · exact ⟨NB24, NB24a, hall.1.1.1.1.2⟩
  · exact ⟨NB25, NB25a, hall.1.1.1.2⟩
  · exact ⟨NB26, NB26a, hall.1.1.2⟩
  · exact ⟨NB27, NB27a, hall.1.2⟩
  · exact ⟨NB28, NB28a, hall.2⟩

/-- Master CS bound for all `13 ≤ q ≤ 28` and `k ∈ {0, 1}`, given `csCheckAll JA28 = 1`. -/
theorem same2Pair_bound_of_csCheckAll {I : Type} [Fintype I] [DecidableEq I] {q k : ℕ}
    (hAll : csCheckAll JA28 = 1) (h13 : 13 ≤ q) (hq : q ≤ 28) (hk : k < 2) (hI : Fintype.card I = q)
    (tw tw' : Fin (2 * (if k = 0 then 8 else 16))) (hne : tw ≠ tw') (hpar : tw.val % 2 = tw'.val % 2)
    (l0 l1 : L16) (π : P512S.Pth 12) :
    umean (I → Fin (2 * (if k = 0 then 8 else 16))) (fun w => umean (I → L16) fun r => umean (I → Om0) fun v0 =>
      umean (Th1 I 12 × (I → PWL.SigL)) fun x =>
        pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) ≤
      (cs1B k q : ℚ) / (((if k = 0 then 8 else 16) - 1 : ℕ) * 2 ^ 320) := by
  obtain ⟨V, hAt, hChk⟩ := csCheckAll_at hAll h13 hq
  have hgo : (if k = 0 then 8 else 16) = 8 ∨ (if k = 0 then 8 else 16) = 16 := by split_ifs <;> simp
  exact same2Pair_bound_of_At1 h13 hq hk hI hgo hAt (csCheckOne_ok hk hChk) tw tw' hne hpar l0 l1 π

end Part3G

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem csAll_ok : csCheckAll PWE.JA28 = 1 := by decide +kernel

/-- Master Round-0/1 Cauchy-Schwarz bound for all `13 ≤ q ≤ 28`, `k ∈ {0, 1}`, and distinct same-parity Round-0 owners. -/
theorem same2Pair_bound {I : Type} [Fintype I] [DecidableEq I] {q k : ℕ}
    (h13 : 13 ≤ q) (hq : q ≤ 28) (hk : k < 2) (hI : Fintype.card I = q)
    (tw tw' : Fin (2 * (if k = 0 then 8 else 16))) (hne : tw ≠ tw') (hpar : tw.val % 2 = tw'.val % 2)
    (l0 l1 : P512E.L16) (π : P512S.Pth 12) :
    ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Fin (2 * (if k = 0 then 8 else 16))) (fun w =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → P512E.L16) fun r =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → P512E.Om0) fun v0 =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (PWE.Th1 I 12 × (I → PWL.SigL)) fun x =>
        pathVal0 k w r v0 x.1 x.2 tw l0 l1 π * pathVal0 k w r v0 x.1 x.2 tw' l0 l1 π) ≤
      (cs1B k q : ℚ) / (((if k = 0 then 8 else 16) - 1 : ℕ) * 2 ^ 320) :=
  same2Pair_bound_of_csCheckAll csAll_ok h13 hq hk hI tw tw' hne hpar l0 l1 π

end PWCS
