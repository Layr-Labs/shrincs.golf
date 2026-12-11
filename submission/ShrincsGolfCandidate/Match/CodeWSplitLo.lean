import ShrincsGolfCandidate.Match.CodeWSplitDef
import ShrincsGolfCandidate.Match.CodeWPathFrac
import ShrincsGolfCandidate.Match.CodeWPathCut
/-!
# Masked lower-score (`S2 < K`) fractional path engine (`CodeWSplitLo.lean`)

Zero edits to `CodeWBase`, `CodeWTP`, `CodeWP*`. Proves `MBFLo` and `amgmLo_real`:
applying `maskLo` to `MB_q` (from cached `CodeWP*b*`) and running `run1`/`run0` + `PWE.fSumB`
upper-bounds `E[1_{scH2 < K} * (wt_of_tab * pathCov)^2]`.
-/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

/-! ### Part 1: Masked lower-score (`S2 < K`) path engine (`PWE`) -/

section
namespace PWE
open P512E hiding At1 Bd0 Bd1 Goal0 KA KB Ld MB MB.mono MOK MOK.L0 MOK.hp MOK.last MOK.law MOK.m0 MOK.m1 MOK.mk MOK.mm MOK.ms MOK.r8 MOK.sh MOK.tc MOK.top MOK.w0 MOK.wd S0 S1 S2 Th1 U2_mass X0 X1 X1_nn X2 X2_nn at2_0 bd0_ok bd1_ok cL_01 cv_ok ld0 ld1 ld2 mA mB midE midW_lit midW_ok midZ mid_lit mid_ok r0_ok r12_01 r1_lit r1_ok run0_ok run1_ok start_ok TA TB lastT
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div pack_lt)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_sum)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open P512S (Owner Leaf Pth clA clG clL shift cdv sc8 rl rl_congr rl_succ force3_eq)
open PWS (Tape pre load scr mom Bd instTape pre_nonneg scQ rounds_ok)

attribute [local instance 10] Classical.propDecidable

/-- Keep only scores `i < K` in a packed 51-slot downward number (`pkD W 51`). -/
def maskLo (W K z : ℕ) : ℕ := Nat.shiftLeft (Nat.shiftRight z (Nat.mul W (Nat.sub 51 K))) (Nat.mul W (Nat.sub 51 K))

/-- Apply `maskLo` to every entry of a 3D table (`MB_q`). -/
def maskLo3 (W K : ℕ) (V : List (List (List ℕ))) : List (List (List ℕ)) :=
  V.map fun R => R.map fun r => r.map (maskLo W K)

theorem maskLo_pkD {W K : ℕ} (hK : K ≤ 51) {u : ℕ → ℕ} (hu : ∀ i < 51, u i < 2 ^ W) :
    maskLo W K (pkD W 51 u) = pkD W 51 (fun i => if i < K then u i else 0) := by
  change (pkD W 51 u >>> (W * (51 - K))) <<< (W * (51 - K)) = pkD W 51 (fun i => if i < K then u i else 0)
  unfold pkD
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  set r := 51 - K
  have h51 : 51 = r + K := by omega
  set f : ℕ → ℕ := fun j => u (50 - j)
  have hf : ∀ j < 51, f j < 2 ^ W := fun j hj => hu (50 - j) (by omega)
  have hdiv : pack W (r + K) f / 2 ^ (W * r) = pack W K (fun j => f (r + j)) := by
    rw [pow_mul]
    exact pack_div (W := W) (a := r) K (fun j hj => hf j (by omega))
  rw [show pack W 51 (fun j => u (51 - 1 - j)) = pack W (r + K) f from by
      change pack W 51 f = pack W (r + K) f; rw [h51], hdiv]
  have hz : pack W r (fun _ => 0) = 0 := by
    unfold pack; exact Finset.sum_eq_zero fun _ _ => zero_mul _
  have happ := pack_append (W := W) r K (fun j => if j < r then 0 else f j)
  have hL : pack W r (fun j => if j < r then 0 else f j) = 0 :=
    (pack_congr fun j hj => if_pos hj).trans hz
  have hR : pack W K (fun j => if r + j < r then 0 else f (r + j)) =
      pack W K (fun j => f (r + j)) :=
    pack_congr fun j _ => if_neg (by omega)
  rw [hL, zero_add, hR, ← pow_mul] at happ
  rw [mul_comm, ← happ, show pack W 51 (fun j => (fun i => if i < K then u i else 0) (51 - 1 - j)) =
      pack W (r + K) (fun j => if 50 - j < K then u (50 - j) else 0) from by
      change pack W 51 (fun j => if 50 - j < K then u (50 - j) else 0) = _; rw [h51]]
  refine pack_congr fun j hj => ?_
  by_cases hlt : j < r
  · rw [if_pos hlt, if_neg (by omega)]
  · rw [if_neg hlt, if_pos (by omega)]

section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {k : ℕ} (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m K : ℕ)

/-- Values masked by middle-round score `S2 < K`. -/
noncomputable def X2Lo (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℚ :=
  if S2 ls sc p t l π r h < K then X2 L m p t l π r h else 0

noncomputable def X1Lo (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℚ :=
  shr dg1 p t l (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) ^ m *
    X2Lo ls L sc m K p t l π (fun i => (θ.1 i).1) θ.2

noncomputable def X0Lo {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k)
    (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℚ :=
  shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2) ^ m *
    X1Lo ls L sc m K (fun i => nx (w i) (r i)) (nx tw l0) l π θ

theorem X0Lo_eq {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k)
    (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) :
    X0Lo ls L sc m K w tw te l0 l π r z θ =
      if S2 ls sc (fun i => nx (w i) (r i)) (nx tw l0) l π (fun i => (θ.1 i).1) θ.2 < K
      then X0 L m w tw te l0 l π r z θ else 0 := by
  unfold X0Lo X1Lo X2Lo X0 X1
  split_ifs <;> ring

theorem X2Lo_nn {hL : ∀ a, 0 ≤ L a} (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) :
    0 ≤ X2Lo ls L sc m K p t l π r h := by
  unfold X2Lo; split_ifs; exacts [X2_nn hL _ _ _ _ _ _, le_rfl]

theorem X1Lo_nn {hL : ∀ a, 0 ≤ L a} (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) :
    0 ≤ X1Lo ls L sc m K p t l π θ :=
  mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X2Lo_nn ls L sc m K (hL := hL) _ _ _ _ _ _)

/-- Middle-round bound masked by `scr < K`. -/
def BdLo (I : Type) [Fintype I] [DecidableEq I] (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ)
    (m J n E k K : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → Owner) (t : Owner) (l : Pth k) (i : ℕ), i < n →
    umean (I → Tape k) (fun h => if min (scr sc ls k p t l h) J = i then
      (if scr sc ls k p t l h < K then pre k p t l h ^ m * L (load k p t l h) else 0) else 0) * 2 ^ E ≤
      U (min (clA p t).card 8) ((clG p t).card - min (clA p t).card 8) ((clL p t).card - (clG p t).card) i

def Bd1Lo (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ)
    (m J n E k K : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → ℕ) (t : ℕ), (∀ i, p i < 512) → t < 512 → ∀ (l : L16) (π : Pth k), ∀ i < n,
    umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1Lo ls L sc m K p t l π θ else 0) * 2 ^ E ≤
      U (min (cm 512 p t).card 8) ((cm 32 p t).card - min (cm 512 p t).card 8) (cm 4 p t \ cm 32 p t).card i

def Bd0Lo (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ)
    (m J n E k K ng g : ℕ) (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth k), ∀ i < n,
    umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ =>
      if min (S0 ls sc w tw te l0 l π r z θ) J = i then X0Lo ls L sc m K w tw te l0 l π r z θ else 0) * 2 ^ E ≤
      U (cm 32 (fun i => (w i).val) tw.val).card (cm 2 (fun i => (w i).val) tw.val \ cm 32 (fun i => (w i).val) tw.val).card i

def MBLo (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ)
    (m k K ng g : ℕ) (P : ℕ → Prop) (B : ℚ) : Prop :=
  ∀ (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth k),
    umean (I → Fin ng) (fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ =>
      if P (S0 ls sc w tw te l0 l π r z θ) then X0Lo ls L sc m K w tw te l0 l π r z θ else 0) ≤ B

theorem bdLo_of_bd {J n E : ℕ} (hK : K ≤ J) {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hU : Bd I sc ls L m J n E k U) :
    BdLo I sc ls L m J n E k K (fun c b h i => if i < K then U c b h i else 0) := by
  intro p t l i hi
  dsimp only
  by_cases hik : i < K
  · rw [if_pos hik]
    refine (mul_le_mul_of_nonneg_right (le_of_eq (umean_congr fun h => ?_)) (by positivity)).trans (hU p t l i hi)
    by_cases hm : min (scr sc ls k p t l h) J = i
    · have hlt : scr sc ls k p t l h < K := by omega
      rw [if_pos hm, if_pos hlt, if_pos hm]
    · rw [if_neg hm, if_neg hm]
  · rw [if_neg hik, Nat.cast_zero]
    have hz : ∀ h : I → Tape k,
        (if min (scr sc ls k p t l h) J = i then
          (if scr sc ls k p t l h < K then pre k p t l h ^ m * L (load k p t l h) else 0) else 0) = 0 := fun h => by
      split_ifs with hm hlt
      · omega
      · rfl
      · rfl
    have hz0 : umean (I → Tape k) (fun _ => (0 : ℚ)) = 0 := by unfold umean; simp
    rw [umean_congr hz, hz0, zero_mul]

theorem bd1Lo_ok {q J n E : ℕ} (hI : Fintype.card I = q) (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a)
    {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
      lwU dg1 m (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w s c x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : BdLo I sc ls L m J n E k K U) :
    Bd1Lo I ls L sc m J n E k K fun c b h => U1F J n q w U 1 (c + b) c h := by
  intro p t hp ht l π i hi
  have sub := sub32 (c := 4) (by norm_num) p t
  have c3 := card3 sub
  have hM := card_oM hp ht
  have hMs : (oM p t).card ≤ (cm 32 p t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
  have st := step16 (I := I) (Λ := oM p t → Om1) (Θ := I → Tape k) 8 l (t := 1) (by revert l; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg1 m (oM p t) l r z) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1)
    (fun r z => sc8 (scE 255) (oM p t).card (fr4 dg1 (oM p t) l r z))
    (fun r h => S2 ls sc p t l π r h) (fun r h => X2Lo ls L sc m K p t l π r h) (X2Lo_nn ls L sc m K (hL := hL) p t l π)
    (w := w (cm 32 p t).card (min (oM p t).card 8)) (fun x e hx d => lw (oM p t) l _ (by omega) (Fintype.card_coe _) x e hx d)
    (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k) (fun r i hi => by
      have h := hU (fun i => nxO (p i) (r i)) (nxO t l) π i hi
      obtain ⟨a, b, c⟩ := cls_vl (fun i => nxO (p i) (r i)) (nxO t l)
      simp only [vl_nxO] at a b c
      obtain ⟨a', b', c'⟩ := state1 p t r l
      rw [a, b, c, a', b', c'] at h
      refine (mul_le_mul_of_nonneg_right (le_of_eq (umean_congr fun θ => by
        unfold X2Lo S2 X2; rfl)) (by positivity)).trans (h.trans (le_of_eq ?_))
      congr 2 <;> omega) hi
  beta_reduce
  unfold U1F
  rw [← hM, show min (oM p t).card 8 + ((cm 32 p t).card - min (oM p t).card 8) = (cm 32 p t).card by omega,
    show q - (cm 32 p t).card - (cm 4 p t \ cm 32 p t).card = ((cm 4 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  have e1 : umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1Lo ls L sc m K p t l π θ else 0) =
      umean (I → L16) fun r => umean (I → Om1) fun v => umean (I → Tape k) fun h =>
      if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then
        shr dg1 p t l r v ^ m * X2Lo ls L sc m K p t l π r h else 0 := by
    rw [umean_prod, ← ShrincsGolfCandidate.M167_2832.OccFirewall.umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv I L16 Om1).symm, umean_prod]; rfl
  rw [e1]
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (oM p t) (A := Om1), ← umean_restrict_finset (cm 32 p t) (A := Om1)]
  refine umean_mono fun v => umean_mono fun h => ?_
  change (if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _) ≤
    if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge _ _ _ _ _ _).1 (X2Lo_nn ls L sc m K (hL := hL) _ _ _ _ _ _)
  · exact le_rfl

theorem bd0Lo_ok {q J n E ng g : ℕ} (hI : Fintype.card I = q) (hg : ng ≤ 32) (hg2 : g = 1 ∨ g = 2)
    (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
      lwG dg0 m (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w0 s (g - 1) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w0 s c x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : Bd1Lo I ls L sc m J n E k K U) :
    Bd0Lo I ls L sc m J n E k K ng g fun s h => U1F J n q w0 U 3 s (g - 1) h := by
  intro w tw te l0 l π i hi
  set p : I → ℕ := fun i => (w i).val with hp
  set t : ℕ := tw.val with ht
  have sub := sub32 (c := 2) (by norm_num) p t
  have c3 := card3 sub
  have ne : Nonempty (Fin g) := ⟨te⟩
  set M : (cm 32 p t → Fin g × Om0) → Finset (cm 32 p t) := fun z => univ.filter fun i => (z i).1 = te with hM
  have st := step16 (I := I) (Λ := cm 32 p t → Fin g × Om0) (Θ := Th1 I k) 4 l0 (t := 3) (by revert l0; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg0 m (M z) l0 r fun i => (z i.val).2) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1)
    (fun r z => sc8 (scE 255) (M z).card (fr4 dg0 (M z) l0 r fun i => (z i.val).2))
    (fun r θ => S1 ls sc (fun i => nx (p i) (r i)) (nx t l0) l π θ)
    (fun r θ => X1Lo ls L sc m K (fun i => nx (p i) (r i)) (nx t l0) l π θ)
    (fun r => X1Lo_nn ls L sc m K (hL := hL) _ _ l π)
    (w := w0 (cm 32 p t).card (g - 1)) (fun x e hx d => by
      refine le_trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)) (lw te (cm 32 p t) l0 hg2 _ (by omega) (Fintype.card_coe _) x e hx d)
      unfold lwG lwU
      rw [umean_comm]
      rw [← ShrincsGolfCandidate.M167_2832.OccFirewall.umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv (cm 32 p t) (Fin g) Om0).symm, umean_prod]
      refine umean_congr fun c => ?_
      rw [umean_comm]
      refine umean_congr fun r => ?_
      refine Eq.trans ?_ (umean_restrict_finset (univ.filter fun i => c i = te) (A := Om0) _)
      rfl) (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k) (fun r i hi => by
      have h := hU (fun i => nx (p i) (r i)) (nx t l0) (fun _ => nx_lt _ _) (nx_lt _ _) l π i hi
      obtain ⟨a', b', c'⟩ := state0 p t r l0
      have d' := card_sdiff_add_card_eq_card (sub32 (c := 4) (by norm_num) (fun i => nx (p i) (r i)) (nx t l0))
      rw [a', b'] at h
      refine h.trans (le_of_eq ?_)
      congr 2 <;> omega) hi
  beta_reduce
  unfold U1F
  rw [show q - (cm 32 p t).card - (cm 2 p t \ cm 32 p t).card = ((cm 2 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (cm 32 p t) (A := Fin g × Om0)]
  refine umean_mono fun z => umean_mono fun θ => ?_
  obtain ⟨a, b⟩ := oM_eq hg w tw te (fun i => (z i).1) rfl dg0 l0 r fun i => (z i).2
  unfold S0 X0Lo
  rw [a, b]
  change (if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _) ≤
    if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge dg0 m (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2).1 (X1Lo_nn ls L sc m K (hL := hL) _ _ _ _ _)
  · exact le_rfl

theorem run1Lo_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q)
    (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) :
    ∃ V' U', (∀ k, run1 p W Pw J q (O1 (p + 1) W 0) (O1 (p + 1) W 1) V k = k V') ∧
      RepE q V' (fun c b k => pkD W (J + p) (U' c b k)) ∧
      (∀ c b k, ∑ i ∈ range (J + p), U' c b k i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q →
        ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k K : ℕ}, (∀ a, 0 ≤ L a) →
          BdLo I sc ls L (p + 1) J (J + p) E k K U → Bd1Lo I ls L sc (p + 1) J (J + p) E k K U' := by
  obtain ⟨K1, w, h1, h2, h3⟩ := lw1_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < min s 8 + 1 → _ := fun s c h o hs hc =>
    newE_eq (t := 1) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => pkD W (J + p) (U1G J (J + p) q w U c b h),
    U1G J (J + p) q w U, fun k => ?_, rfl, fun c b h => ?_, fun {I} _ _ hI {ls L sc E k K} hL hB p' t hp' ht l π i hi => ?_⟩
  · unfold run1
    rw [rdE_eq, h1]
    refine (rndE_eq h2.sh _ 1 hV _).trans ((force3_eq _ _).trans (congrArg k ?_))
    refine (arr_rep (q := q) fun s c h o => newE (rdF p W J (4 * q + 32)) 1 (fun s c x e => pkD W 16 (w s c x e)) (fun c b k => pkD W (J + p) (U c b k)) s c h o).trans ?_
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    refine (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).1.trans ?_
    refine pkD_congr fun i _ => ?_
    unfold U1G; rw [if_pos (by omega)]; rfl
  · unfold U1G
    split_ifs with hr
    · exact (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).2
    · simp
  · refine (bd1Lo_ok ls L sc (p + 1) K hI (by omega) hL h3 h2.top hB p' t hp' ht l π i hi).trans (le_of_eq ?_)
    have e1 := card3 (sub32 (c := 4) (by norm_num) p' t)
    have e2 := card_oM hp' ht
    have e3 : (oM p' t).card ≤ (cm 32 p' t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
    unfold U1G; rw [if_pos (by omega)]

theorem run0Lo_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q)
    (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) :
    ∃ U' : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ k, run0 p W Pw J q (O0 (p + 1) W 0) (O0 (p + 1) W 1) V k =
        k (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W (J + p) (U' c (q - h - o) h))) ∧
      (∀ c < 2, ∀ s h, s + h ≤ q → ∑ i ∈ range (J + p), U' c s h i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q →
        ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k K ng g : ℕ}, ng ≤ 32 → g = 1 ∨ g = 2 → (∀ a, 0 ≤ L a) →
          Bd1Lo I ls L sc (p + 1) J (J + p) E k K U → Bd0Lo I ls L sc (p + 1) J (J + p) E k K ng g (U' (g - 1)) := by
  obtain ⟨K0, w, h1, h2, h3⟩ := lw0_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < 2 → _ := fun s c h o hs hc =>
    newE_eq (t := 3) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨fun c s h => U1F J (J + p) q w U 3 s c h, fun k => ?_, fun c hc s h hs => (N s c h (q - s - h) (by omega) hc).2,
    fun {I} _ _ hI {ls L sc E k K ng g} h32 hg hL hB => bd0Lo_ok ls L sc (p + 1) K hI h32 hg (by omega) hL h3 h2.top hB⟩
  unfold run0
  rw [rdE_eq, h1]
  refine (rndE_eq h2.sh _ 3 hV _).trans (congrArg k ?_)
  refine rl_congr rfl fun h hh => rl_congr rfl fun o ho => rl_congr rfl fun c hc => ?_
  refine (N (q - h - o) c h o (by omega) hc).1.trans ?_
  beta_reduce
  unfold U1F; rw [show q - (q - h - o) - h = o by omega]

theorem startLo_ok {W q n J E ng g n2 n3 lo cn c M m k K : ℕ}
    (hng : NG ng n2 n3) (hI : Fintype.card I = q) (_hn : n = J ∨ n = J + 1) (hlo : lo + cn ≤ n) (_hc : c = g - 1) (hc2 : c < 2)
    {U' : ℕ → ℕ → ℕ → ℕ → ℕ} (hM : M < 2 ^ W - 1) (mass : ∀ s h, s + h ≤ q → ∑ i ∈ range n, U' c s h i ≤ M)
    {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} (hL : ∀ a, 0 ≤ L a)
    (hB : Bd0Lo I ls L sc m J n E k K ng g (U' c))
    {P : ℕ → Prop} (hP : ∀ z, P z → n - lo - cn ≤ min z J ∧ min z J < n - lo) :
    MBLo I ls L sc m k K ng g P ((fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) : ℕ) / ((ng : ℚ) ^ q * 2 ^ E)) := by
  set F : ℕ → ℕ → ℕ := fun s h => ∑ i ∈ range cn, U' c s h (n - lo - cn + i) with hF
  have e1 : fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) = ((TP 1 n2 n3)^[q] F) 0 0 := by
    unfold fin coll
    simp only [force_eq, force2_eq]
    rw [← start_eq, tb_rl]
    congr 1
    refine rl_congr rfl fun s hs => ?_
    rw [tb_rl]
    have hs' : s ≤ q := Nat.lt_succ_iff.mp hs
    refine rl_congr rfl fun h hh => ?_
    have hh' : h ≤ q - s := Nat.lt_succ_iff.mp hh
    simp only [Nat.sub_eq]
    rw [nth_rl _ _ (by omega), nth_rl _ _ (by omega), nth_rl _ _ hc2, show q - h - (q - s - h) = s by omega]
    exact ssum_ok hlo (lt_of_le_of_lt (mass s h (by omega)) hM)
  intro tw te l0 l π
  have ne : NeZero ng := ⟨hng.pos.ne'⟩
  have s := start_gen (I := I) 1 n2 tw (fun s h => (F s h : ℚ)) (hng.a tw) (hng.b tw)
  have e3 : ((ng : ℚ) - (1 : ℕ) - n2) = n3 := by rw [← hng.c]; push_cast; ring
  rw [hI, e3, TP_mean _ _ _ _ hng.pos.ne'] at s
  rw [e1, ← div_div, ← s, le_div_iff₀ (by positivity), ← umean_mul_right]
  refine umean_mono fun w => ?_
  have b := hB w tw te l0 l π
  have X0n : ∀ r z θ, 0 ≤ X0Lo ls L sc m K w tw te l0 l π r z θ := fun r z θ =>
    mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X1Lo_nn ls L sc m K (hL := hL) _ _ _ _ _)
  simp only [hF]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (c := ∑ i ∈ range cn, umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ =>
    if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0Lo ls L sc m K w tw te l0 l π r z θ else 0)) ?_ (show (0 : ℚ) ≤ 2 ^ E by positivity)) ?_
  · rw [← umean_sum]
    refine umean_mono fun r => ?_
    rw [← umean_sum]
    refine umean_mono fun z => ?_
    rw [← umean_sum]
    refine umean_mono fun θ => ?_
    have nn : ∀ i ∈ range cn, 0 ≤ if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0Lo ls L sc m K w tw te l0 l π r z θ else 0 :=
      fun i _ => by split_ifs; exacts [X0n r z θ, le_rfl]
    split_ifs with hh
    · obtain ⟨h1, h2⟩ := hP _ hh
      refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_range.mpr (show min (S0 ls sc w tw te l0 l π r z θ) J - (n - lo - cn) < cn by omega)))
      exact (if_pos (by omega)).symm
    · exact sum_nonneg nn
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact b (n - lo - cn + i) (by omega)

end

/-! ### Part 2: Masked fractional `S2 < K` kernel certificates (`PWE`) -/

/-- Table after round 1 for the masked `S2 < K` second moment (`mB`). -/
def At1Lo (q K : ℕ) (V : List (List (List ℕ))) : Prop :=
  ∃ U : ℕ → ℕ → ℕ → ℕ → ℕ,
    RepE q V (fun c b h => pkD 313 51 (U c b h)) ∧
    (∀ c b h, ∑ i ∈ range 51, U c b h i ≤ 2 * P512S.mN 51 165 12 + 51) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → Bd1Lo I ls PWL.r2 scQ 2 50 51 165 12 K U

/-- Result of round 0 for the masked `S2 < K` second moment (`mB`). -/
def Goal0Lo (q K : ℕ) (R : List (List (List ℕ))) : Prop :=
  ∀ {ng g n2 n3 lo cn : ℕ}, NG ng n2 n3 → g = 1 ∨ g = 2 → lo + cn ≤ 51 →
    ∀ {P : ℕ → Prop}, (∀ z, P z → 51 - lo - cn ≤ min z 50 ∧ min z 50 < 51 - lo) →
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q →
      MBLo I ls PWL.r2 scQ 2 12 K ng g P ((fin 313 q (g - 1) n2 n3 lo cn R : ℕ) / ((ng : ℚ) ^ q * 2 ^ 165))

private theorem rl_map {α β : Type} (f : α → β) : ∀ (n : ℕ) (g : ℕ → α), (rl n g).map f = rl n fun i => f (g i)
  | 0, _ => rfl
  | n + 1, g => by rw [rl_succ n g, List.map_cons, rl_map f n (fun i => g (i + 1)), ← rl_succ n (fun i => f (g i))]

theorem maskLo3_rep {q K : ℕ} (hq : q ≤ 28) (hK : K ≤ 51) {V : List (List (List ℕ))} (hV : At2w mB q V) :
    RepE q (maskLo3 313 K V) (fun c b h => pkD 313 51 (fun i => if i < K then U2G mB q c b h i else 0)) := by
  have hMlt : P512S.mN 51 165 12 < 2 ^ 313 := by
    have h0 := okB.m0
    change 2 * (2 * P512S.mN 51 165 12 + 51) + 51 < 2 ^ 313 - 1 at h0
    omega
  unfold At2w RepE at hV
  unfold maskLo3 RepE
  rw [hV]
  rw [rl_map]
  refine rl_congr rfl fun c hc => ?_
  rw [rl_map]
  refine rl_congr rfl fun b hb => ?_
  rw [rl_map]
  refine rl_congr rfl fun h hh => ?_
  have hm := U2_mass okB hq c b h
  exact maskLo_pkD hK fun i hi => lt_of_le_of_lt ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hm) hMlt

theorem r1Lo_ok {q K : ℕ} (hq : q ≤ 28) (hK : K ≤ 50) {V : List (List (List ℕ))} (hV : At2w mB q V) :
    ∃ V', At1Lo q K V' ∧ ∀ k, run1 1 313 171 50 q (O1 2 313 0) (O1 2 313 1) (maskLo3 313 K V) k = k V' := by
  have hrep := maskLo3_rep (K := K) hq (by omega) hV
  have hmass : ∀ c b h, ∑ i ∈ range 51, (if i < K then U2G mB q c b h i else 0) ≤ P512S.mN 51 165 12 := fun c b h =>
    (sum_le_sum fun i _ => by split_ifs; exacts [le_rfl, Nat.zero_le _]).trans (U2_mass okB hq c b h)
  have hm1 : 2 ^ (4 * q + 33) * P512S.mN 51 165 12 + 2 ^ (4 * q + 32) < 2 ^ 313 := by
    have h0 := le4 hq (show P512S.mN 51 165 12 ≤ 2 * P512S.mN 51 165 12 + 51 by omega) okB.m1
    exact h0
  obtain ⟨V2, U', c, d, e, f⟩ := run1Lo_ok (p := 1) (W := 313) (Pw := 171) (J := 50) okB.hp (okB.wd q hq) hm1 hmass hrep
  refine ⟨V2, ⟨U', d, e, fun {I} _ _ hI => f hI okB.L0 (bdLo_of_bd ls PWL.r2 scQ 2 K hK fun p t l i hi => ?_)⟩, c⟩
  refine (rounds_ok (I := I) hI (by decide) okB.L0 (okB.law.mono hq) (fun s x hs => okB.r8 s x (hs.trans hq))
    (fun s c x e hs => okB.top s c x e (hs.trans hq)) (T := fun c => P512S.slot mB.W0 (nth 0 mB.T c))
    (fun a ha => okB.last a (ha.trans hq)) 12 p t l i hi).trans (le_of_eq ?_)
  have h1 := card_le_card (P512S.clA_sub p t)
  have h2 := card_le_card (P512S.clG_sub p t)
  have h3 : (P512S.clL p t).card ≤ q := hI ▸ card_le_univ _
  unfold U2G; rw [if_pos (by omega)]; rfl

theorem r1Lo_lit {q K : ℕ} (hq : q ≤ 28) (hK : K ≤ 50) {V C P N : List (List (List ℕ))}
    (hV : At2w mB q V) (hO : O1 2 313 0 = P ∧ O1 2 313 1 = N)
    (h : run1 1 313 171 50 q P N (maskLo3 313 K V) (fun R => bN (eq3 R C)) = 1) :
    At1Lo q K C := by
  obtain ⟨V', a, b⟩ := r1Lo_ok hq hK hV
  rw [← hO.1, ← hO.2, b] at h
  rwa [eq3_ok (bN_ok h)] at a

theorem r0Lo_ok {q K : ℕ} (hq : q ≤ 28) {V P N : List (List (List ℕ))}
    (hV : At1Lo q K V) (hO : O0 2 313 0 = P ∧ O0 2 313 1 = N) :
    ∃ R, Goal0Lo q K R ∧ ∀ k, run0 1 313 171 50 q P N V k = k R := by
  obtain ⟨U, a, b, c⟩ := hV
  have hm1 : 2 ^ (4 * q + 33) * (2 * P512S.mN 51 165 12 + 51) + 2 ^ (4 * q + 32) < 2 ^ 313 :=
    le4 hq le_rfl okB.m1
  obtain ⟨U', d, e, f⟩ := run0Lo_ok (p := 1) (W := 313) (Pw := 171) (J := 50) okB.hp (okB.wd q hq) hm1 b a
  rw [hO.1, hO.2] at d
  refine ⟨_, fun {ng g n2 n3 lo cn} hn hg hl {P} hP {I} _ _ hI => ?_, d⟩
  exact startLo_ok hn hI (by decide) hl rfl (by omega) okB.m0 (fun s h hs => e (g - 1) (by omega) s h hs) okB.L0 (f hI hn.le hg okB.L0 (c hI)) hP

/-- Fractional `S2 < K` second-moment bound on one route `(ng, g)`. -/
def MBFLo (I : Type) [Fintype I] [DecidableEq I] (K ng g D t0 : ℕ) (bs : List ℕ) (B : ℚ) : Prop :=
  ∃ B_bin : ℕ → ℚ, ∃ B_hi : ℚ,
    (∀ j < 50 - t0, MBLo I ls PWL.r2 scQ 2 12 K ng g (fun z => z = t0 + j) (B_bin j)) ∧
    MBLo I ls PWL.r2 scQ 2 12 K ng g (fun z => 50 ≤ z) B_hi ∧
    (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * B_bin j) + B_hi ≤ B

/-- Single-route kernel check for `fSumB` on `S2 < K`. -/
noncomputable def cmpFracLo (q ng g n2 n3 D t0 h : ℕ) (bs : List ℕ) (R : List (List (List ℕ))) : ℕ :=
  force (Nat.pow ng q) fun d => bN (Nat.ble (fSumB 313 q (Nat.sub g 1) n2 n3 D t0 bs R) (Nat.mul h (Nat.mul (Nat.mul D D) d)))

theorem mbflo_of_goal0 {q K ng g n2 n3 D t0 h : ℕ} {bs : List ℕ} {R : List (List (List ℕ))}
    (hD : 0 < D) (ht : t0 ≤ 50) (hn : NG ng n2 n3) (hg : g = 1 ∨ g = 2)
    (hG : Goal0Lo q K R) (hc : fSumB 313 q (g - 1) n2 n3 D t0 bs R ≤ h * (D * D * ng ^ q))
    {I : Type} [Fintype I] [DecidableEq I] (hI : Fintype.card I = q) :
    MBFLo I K ng g D t0 bs ((h : ℚ) / 2 ^ 165) := by
  have hng : 0 < ng := hn.pos
  let S : ℚ := (ng : ℚ) ^ q * (2 : ℚ) ^ 165
  have hS : 0 < S := by positivity
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  let Bbin : ℕ → ℚ := fun j => (fin 313 q (g - 1) n2 n3 (50 - (t0 + j)) 1 R : ℚ) / S
  let Bhi : ℚ := (fin 313 q (g - 1) n2 n3 0 1 R : ℚ) / S
  refine ⟨Bbin, Bhi, ?_, ?_, ?_⟩
  · intro j hj
    exact hG (lo := 50 - (t0 + j)) (cn := 1) hn hg (by omega) (P := fun z => z = t0 + j) (fun z hz => by omega) hI
  · exact hG (lo := 0) (cn := 1) hn hg (by omega) (P := fun z => 50 ≤ z) (fun z hz => by omega) hI
  · have hsum_nat : (∑ j ∈ range (50 - t0), bs.getD j D * bs.getD j D * fin 313 q (g - 1) n2 n3 (50 - (t0 + j)) 1 R) +
        D * D * fin 313 q (g - 1) n2 n3 0 1 R = fSumB 313 q (g - 1) n2 n3 D t0 bs R := by
      unfold fSumB
      rw [sumv_eq, Nat.add_eq]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [nth_eq_getD]
      cases hb : bs.getD j D with
      | zero => simp
      | succ m => rfl
    have hq_le : ((fSumB 313 q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) ≤ (h : ℚ) * ((D : ℚ) * (D : ℚ) * (ng : ℚ) ^ q) := by
      exact_mod_cast hc
    have hmul : ((∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * Bbin j) + Bhi) * ((D : ℚ) ^ 2 * S) =
        ((fSumB 313 q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ) := by
      rw [← hsum_nat, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [Bbin, Nat.cast_mul, sq]; field_simp [hDq.ne', hS.ne']
      · simp only [Bhi, Nat.cast_mul, sq]; field_simp [hS.ne']
    have hD2S : 0 < (D : ℚ) ^ 2 * S := mul_pos (sq_pos_of_pos hDq) hS
    refine le_of_mul_le_mul_right ?_ hD2S
    rw [hmul]
    calc ((fSumB 313 q (g - 1) n2 n3 D t0 bs R : ℕ) : ℚ)
        ≤ (h : ℚ) * ((D : ℚ) * (D : ℚ) * (ng : ℚ) ^ q) := hq_le
      _ = (h : ℚ) / (2 : ℚ) ^ 165 * ((D : ℚ) ^ 2 * S) := by simp only [S, sq]; field_simp

theorem ld1FracLo {q K ng g n2 n3 D t0 h : ℕ} {bs : List ℕ}
    (hq : q ≤ 28) (hD : 0 < D) (ht : t0 ≤ 50) (hn : NG ng n2 n3) (hg : g = 1 ∨ g = 2)
    {V P N : List (List (List ℕ))} (hV : At1Lo q K V)
    (hO : O0 2 313 0 = P ∧ O0 2 313 1 = N)
    (c : run0 1 313 171 50 q P N V (cmpFracLo q ng g n2 n3 D t0 h bs) = 1) :
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MBFLo I K ng g D t0 bs ((h : ℚ) / 2 ^ 165) := by
  obtain ⟨R, hG, hR⟩ := r0Lo_ok hq hV hO
  rw [hR] at c
  unfold cmpFracLo at c
  rw [force_eq] at c
  intro I _ _ hI
  exact mbflo_of_goal0 hD ht hn hg hG (Nat.le_of_ble_eq_true (bN_ok c)) hI

theorem ld2FracLo {q K ng g n2 n3 D t0 h : ℕ} {bs : List ℕ}
    (hq : q ≤ 28) (hK : K ≤ 50) (hD : 0 < D) (ht : t0 ≤ 50) (hn : NG ng n2 n3) (hg : g = 1 ∨ g = 2)
    {V P N P' N' : List (List (List ℕ))} (hV : At2w mB q V)
    (hO' : O1 2 313 0 = P' ∧ O1 2 313 1 = N')
    (hO : O0 2 313 0 = P ∧ O0 2 313 1 = N)
    (c : run1 1 313 171 50 q P' N' (maskLo3 313 K V) (fun V => run0 1 313 171 50 q P N V (cmpFracLo q ng g n2 n3 D t0 h bs)) = 1) :
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → MBFLo I K ng g D t0 bs ((h : ℚ) / 2 ^ 165) := by
  obtain ⟨V', a, b⟩ := r1Lo_ok hq hK hV
  rw [hO'.1, hO'.2] at b
  rw [b] at c
  exact ld1FracLo hq hD ht hn hg a hO c

end PWE
end

section
namespace PWF
set_option linter.unusedSectionVars false
attribute [local instance 10] Classical.propDecidable
open Finset
open ShrincsGolfCandidate.CodeW (Choice Pth pathCov owner)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_add umean_sum umean_mul_left)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open PWE (wVal bsOk MBFLo MBLo X0Lo X0Lo_eq S0 S2 X0 X1 X2)
open P512E (ls)
open PWS (scQ scr)
open P512L (ownT)

/-- Middle-round score `S2` of path `p` under signatures `H`. -/
noncomputable def scH2 {I : Type} [Fintype I] [DecidableEq I] {U m ng g : ℕ} [NeZero U]
    (_h : Cs U m ng g) (k : ℕ) (H : I → Choice) (p : Pth U) : ℕ :=
  scr scQ ls k (fun i => ownT (owner U (H i) 2)) (ownT (owner U (pT p) 2)) (tpP k 2 (pT p)) (fun i => tp k 2 (H i))

theorem momLo_real {I : Type} [Fintype I] [DecidableEq I] {U m ng g k K : ℕ} [NeZero U]
    (h : Cs U m ng g) (hk : 2 + k = 14) {P : ℕ → Prop} {B : ℚ}
    (hB : MBLo I ls PWL.r2 scQ 2 k K ng g P B) (p : Pth U) :
    umean (I → Choice) (fun H => if P (scH h k H p) ∧ scH2 h k H p < K then pathCov U (Set.range H) p ^ 2 else 0) ≤ B := by
  set T := pT p with hT
  let X : (I → Dt ng g k) → (ℕ → ℚ) → ℚ := fun D L =>
    if P (S0 ls scQ (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2))
    then X0Lo ls L scQ 2 K (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2)
    else 0
  let eo : Dt ng g k → P512S.Owner := fun d => endO k (P512E.nxO (P512E.nx d.1.val d.2.1) d.2.2.2.1.1.1) d.2.2.2.1.2
  let tO : P512S.Owner := endP k (P512E.nxO (P512E.nx (dw h T).val (lf16 T 0)) (lf16 T 1)) (tpP k 2 T)
  let F : (I → Dt ng g k) → ℚ := fun D => X D (fun _ => 1) * PWL.cL (fun i => eo (D i)) tO (fun i => (D i).2.2.2.2) ^ 2
  have e0 : ∀ c, endO k (P512E.nxO (P512E.nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tp k 2 c) = ownT (owner U c 14) ∧
      endP k (P512E.nxO (P512E.nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tpP k 2 c) = ownT (owner U c 14) := fun c => by
    rw [own2 h c]; exact end_real U c k 2 le_rfl hk
  have eS2 : ∀ H : I → Choice,
      S2 ls scQ (fun i => P512E.nx (dw h (H i)).val (lf16 (H i) 0)) (P512E.nx (dw h T).val (lf16 T 0))
        (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 1) (fun i => tp k 2 (H i)) = scH2 h k H p := fun H => by
    unfold S2 scH2; simp only [own2 h, hT]
  have e1 : ∀ H : I → Choice,
      (if P (scH h k H p) ∧ scH2 h k H p < K then pathCov U (Set.range H) p ^ 2 else 0) = F fun i => dat h k (H i) := fun H => by
    have x := X0_real h hk (fun _ => 1) 2 H T
    have c : PWL.cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) = rL14 H p := by
      unfold rL14
      exact congrArg₂ (fun a b => PWL.cL a b fun i => PWL.lst (H i)) (funext fun i => (e0 (H i)).1) (e0 T).2
    change _ = (if P (scH h k H p) then X0Lo ls (fun _ => 1) scQ 2 K (fun i => dw h (H i)) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i)) else 0) * PWL.cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) ^ 2
    rw [X0Lo_eq, eS2, c, x, pathCov_eq, mul_pow, mul_one, ← hT]
    by_cases h1 : P (scH h k H p) <;> by_cases h2 : scH2 h k H p < K <;> simp [h1, h2]
  rw [umean_congr e1, um_dat h hk F]
  refine le_trans (le_of_eq ?_) (hB (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T))
  refine umean_congr fun w => umean_congr fun r => umean_congr fun z => umean_congr fun θ => ?_
  simp only [F]
  refine (umean_mul_left (X (fun i => (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) fun _ => 1)
    fun s => PWL.cL (fun i => eo (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) tO s ^ 2).trans ?_
  have hL : umean (I → PWL.SigL) (fun s => PWL.cL (fun i => eo (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) tO s ^ 2) =
      PWL.r2 (P512S.clA (fun i => eo (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) tO).card := by
    simp only [sq]; exact PWL.lastP_same _ _
  rw [hL]
  simp only [X]
  split_ifs
  · simp only [X0Lo_eq]; split_ifs
    · unfold X0 X1 X2; rw [load_end]; simp only [mul_one, mul_assoc]; rfl
    · rw [zero_mul]
  · rw [zero_mul]

private theorem decomp_L_lo {D t0 : ℕ} {bs : List ℕ} (hD : 0 < D) (ht : t0 ≤ 50) (z : ℕ) (P2 : Prop) [Decidable P2] (x : ℚ) :
    (if P2 then ((wVal D t0 bs (min z 50) : ℚ) / (D : ℚ) * x) ^ 2 else 0) =
      (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j ∧ P2 then x ^ 2 else 0)) +
      (if 50 ≤ z ∧ P2 then x ^ 2 else 0) := by
  by_cases hP : P2
  · simp only [hP, if_true, and_true]
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    by_cases hlt : z < t0
    · have hm : min z 50 = z := Nat.min_eq_left (by omega)
      have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) = 0 :=
        sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
      rw [hm, wVal, if_pos hlt, if_neg (by omega), hsum]; simp
    · by_cases h50 : z < 50
      · have hm : min z 50 = z := Nat.min_eq_left (by omega)
        have hmem : z - t0 ∈ range (50 - t0) := mem_range.mpr (by omega)
        have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) =
            ((bs.getD (z - t0) D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * x ^ 2 := by
          rw [Finset.sum_eq_single (z - t0)]
          · rw [if_pos (by omega)]
          · intro j _ hne; rw [if_neg (by omega), mul_zero]
          · intro habs; exact absurd hmem habs
        rw [hm, wVal, if_neg hlt, if_pos h50, if_neg (by omega), add_zero, hsum]; ring
      · have hm : min z 50 = 50 := Nat.min_eq_right (by omega)
        have hsum : ∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) * (if z = t0 + j then x ^ 2 else 0) = 0 :=
          sum_eq_zero fun j hj => by rw [mem_range] at hj; rw [if_neg (by omega), mul_zero]
        rw [hm, wVal, if_neg (by omega), if_neg (by omega), if_pos (by omega), hsum, zero_add, div_self hDq.ne', one_mul]
  · simp only [hP, if_false, and_false, mul_zero, sum_const_zero, add_zero]

/-- Fractional `S2 < K` second moment bound in terms of `wt_of_tab`. -/
theorem amgmLo_real {U m ng g q K D t0 : ℕ} [NeZero U] (h : Cs U m ng g) {bs : List ℕ} {B : ℚ}
    (hD : 0 < D) (ht : t0 ≤ 50) (hM : MBFLo (Fin q) K ng g D t0 bs B) :
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p =>
      if scH2 h 12 H p < K then (wt_of_tab h (mkTab D t0 bs) H p * pathCov U (Set.range H) p) ^ 2 else 0) ≤ B := by
  have ne : Nonempty (Pth U) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩, fun _ => ⟨0, by positivity⟩)⟩
  obtain ⟨Bbin, Bhi, hBbin, hBhi, hBsum⟩ := hM
  refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => B) fun p => ?_) (umean_const _ B).le)
  have heq : umean (Fin q → Choice) (fun H =>
      if scH2 h 12 H p < K then (wt_of_tab h (mkTab D t0 bs) H p * pathCov U (Set.range H) p) ^ 2 else 0) =
      (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) *
        umean (Fin q → Choice) (fun H => if scH h 12 H p = t0 + j ∧ scH2 h 12 H p < K then pathCov U (Set.range H) p ^ 2 else 0)) +
      umean (Fin q → Choice) (fun H => if 50 ≤ scH h 12 H p ∧ scH2 h 12 H p < K then pathCov U (Set.range H) p ^ 2 else 0) := by
    have hpt : ∀ H : Fin q → Choice,
        (if scH2 h 12 H p < K then (wt_of_tab h (mkTab D t0 bs) H p * pathCov U (Set.range H) p) ^ 2 else 0) =
        (∑ j ∈ range (50 - t0), ((bs.getD j D : ℕ) : ℚ) ^ 2 / ((D : ℚ) ^ 2) *
          (if scH h 12 H p = t0 + j ∧ scH2 h 12 H p < K then pathCov U (Set.range H) p ^ 2 else 0)) +
        (if 50 ≤ scH h 12 H p ∧ scH2 h 12 H p < K then pathCov U (Set.range H) p ^ 2 else 0) := fun H => by
      have hw_eq : wt_of_tab h (mkTab D t0 bs) H p = (wVal D t0 bs (min (scH h 12 H p) 50) : ℚ) / (D : ℚ) := rfl
      rw [hw_eq]
      exact decomp_L_lo hD ht (scH h 12 H p) (scH2 h 12 H p < K) (pathCov U (Set.range H) p)
    rw [umean_congr hpt, umean_add, umean_sum]
    congr 1
    exact sum_congr rfl fun j _ => umean_mul_left _ _
  rw [heq]
  refine le_trans (add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_) hBsum
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (le_of_eq (umean_congr fun H => by
      by_cases hc : scH h 12 H p = t0 + j ∧ scH2 h 12 H p < K <;> simp [hc]))
      (momLo_real h rfl (hBbin j (mem_range.mp hj)) p)
  · refine le_trans (le_of_eq (umean_congr fun H => by
      by_cases hc : 50 ≤ scH h 12 H p ∧ scH2 h 12 H p < K <;> simp [hc]))
      (momLo_real h rfl hBhi p)

end PWF
end
