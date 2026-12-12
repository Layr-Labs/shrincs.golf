import ShrincsGolfCandidate.Match.CodeWO13V
import ShrincsGolfCandidate.Match.CodeWO13PropA
import ShrincsGolfCandidate.Match.CodeWO13PropB
import ShrincsGolfCandidate.Match.CodeWO13PropC
import ShrincsGolfCandidate.Match.CodeWTL
/-!
# Full soundness proof for `O13_min3` (`CodeWO13Prop.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option Elab.async false
set_option linter.all false

namespace PWO13_Thy
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_nonneg umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_zero pack_succ pack_congr pack_append pack_mod pack_div
  pack_lt pack_add pack_mul pack_sum pack_ceil ones ones_eq conv)
open P512S (Leaf hi rl rl_congr rl_succ tss cdv le_cdv slot slot_pack force3_eq Owner shift clA clG clL ownM
  clA_sub clG_sub bw dvl sA kd Shape Rep nx LL card_ownM mix sc8 next_state Pth sum_bw rnd_eq MassK)
open PWS (Wd frZ scQ frc frZ_nonneg frZ_le_one frZ_pow_le_one round_law law8)
open P512E (L16 Om0 Om1 dg0 dg1 ls scE nxO nx_lt cm oM card_oM shr fr4 fa8 fa8_ge ow0' oM_eq sub32 card3
  Ex not_Ex hs hs_empty hs_leaf hs_le hs_upd pkD pkD_congr pkD_sum KOK lw1_ok lw0_ok wA wB lwU lwG lwU_top
  rndE rndE_eq arr arr_rep chT chT_nth sumv sumv_eq force4 force4_eq nth_rl bN bN_ok eq3 eq3_ok conv_eq
  TP TP_shift TP_mono TP_cast TT2 TT2_sum TT2_le TT2_shift TP_le peel newE clv RepE KSh
  pack_addF pack_sumF pack_mulF NG ng16 ng32 start_gen TP_mean state0 state1 cls_vl vl_nxO sh_mono)
open PWE (KB okB mB KB28 KB28c JB28 JB28c eq4_ok)
open PWO13 (betaN betaQ betaN_le betaQ_nn TS_bb TS_1b TS_b1 ts64 tsA_bb tsA_1b
  ts_bb_bound_of ts_1b_b1_bounds_of bb0 bb1 bb2 bb3 bb4 ab0 ab1 ab2 ab3 ab4
  w0L w1L a0L a1L lsL wN wQ alphaN O13B o13B minN minF packHorner alN
  pad11_dn pad15_up v13One v13CheckRange V13_0 V13_1 v13_0_a v13_0_b v13_0_c v13_1_a v13_1_b v13_1_c
  rdRevMid iterMid cvRev rdRevE1 rdRevE0 startO13 o13Init o13RunQ o13Half1 o13Half2)

attribute [local instance 10] Classical.propDecidable

/-! ### Part 1: Verified `TS_bb`/`TS_1b`/`TS_b1` bounds, weight lemmas, packing/padding lemmas -/

theorem hbb_all : ∀ a < 5, tsA_bb 160 28 a TS_bb = true := fun a ha => by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  exacts [bb0, bb1, bb2, bb3, bb4]

theorem hab_all : ∀ a < 5, tsA_1b 148 28 a TS_1b TS_b1 = true := fun a ha => by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  exacts [ab0, ab1, ab2, ab3, ab4]

theorem ts_bb_bound {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf)
    {s x z : ℕ} (ha : M.card < 5) (hZ : s ≤ 28) (hs : Fintype.card Z = s)
    (hxz : x ≤ z) (hsT : x + z ≤ s) :
    ∑ m ∈ univ.erase l, umean (Z → Leaf) (fun r => umean (M → Wd) fun v =>
      if (hi r l = x ∧ hi r m = z) ∨ (hi r l = z ∧ hi r m = x) then
        (frZ M l r v * betaQ (scQ (frZ M l r v))) * (frZ M m r v * betaQ (scQ (frZ M m r v))) else 0) ≤
      (ts64 TS_bb s x (z - x) M.card : ℚ) / 2 ^ 40 := by
  subst hs; exact ts_bb_bound_of TS_bb M l hbb_all hZ ha hxz hsT

theorem ts_1b_b1_bounds {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf)
    {s x z : ℕ} (ha : M.card < 5) (hZ : s ≤ 28) (hs : Fintype.card Z = s)
    (hxz : x ≤ z) (hsT : x + z ≤ s) :
    (∑ m ∈ univ.erase l, umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if hi r l = x ∧ hi r m = z then frZ M l r v * (frZ M m r v * betaQ (scQ (frZ M m r v)))
      else if x < z ∧ hi r l = z ∧ hi r m = x then (frZ M l r v * betaQ (scQ (frZ M l r v))) * frZ M m r v else 0) ≤
      (ts64 TS_1b s x (z - x) M.card : ℚ) / 2 ^ 40 ∧
    (∑ m ∈ univ.erase l, umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if hi r l = x ∧ hi r m = z then (frZ M l r v * betaQ (scQ (frZ M l r v))) * frZ M m r v
      else if x < z ∧ hi r l = z ∧ hi r m = x then frZ M l r v * (frZ M m r v * betaQ (scQ (frZ M m r v))) else 0) ≤
      (ts64 TS_b1 s x (z - x) M.card : ℚ) / 2 ^ 40 := by
  subst hs; exact ts_1b_b1_bounds_of TS_1b TS_b1 M l hab_all hZ ha hxz hsT

theorem wN_eq_list : ∀ k < 2, ∀ u ≤ 50, wN k u = nth 0 (if k = 0 then w0L else w1L) u := by decide
theorem alphaN_eq_list : ∀ k < 2, ∀ u ≤ 50, alphaN k u = nth 0 (if k = 0 then a0L else a1L) u := by decide
theorem ls_eq_list : ∀ a ≤ 8, ls a = nth 0 lsL a := by decide
theorem wN_mono : ∀ k < 2, ∀ u1 ≤ 50, ∀ u2 ≤ 50, u1 ≤ u2 → wN k u1 ≤ wN k u2 := by decide
theorem alphaN_spec : ∀ k < 2, ∀ v ≤ 50, ∀ e ≤ 11,
    wN k (min (v + e) 50) * 2 ^ 14 ≤ alphaN k v * betaN e := by decide
theorem scQ_le11 (f : ℚ) : scQ f ≤ 11 := by
  unfold scQ PWL.cl; rw [Nat.sub_eq, Nat.sub_eq]; omega

theorem wQ_nn (k u : ℕ) : 0 ≤ wQ k u := by unfold wQ; positivity
theorem wQ_le_alpha_beta {k v e : ℕ} (hk : k < 2) (hv : v ≤ 50) (he : e ≤ 11) :
    wQ k (min (v + e) 50) ≤ ((alphaN k v : ℚ) / 2 ^ 16) * betaQ e := by
  unfold wQ betaQ
  have h : (wN k (min (v + e) 50) : ℚ) * 2 ^ 14 ≤ (alphaN k v : ℚ) * (betaN e : ℚ) := by
    exact_mod_cast alphaN_spec k hk v hv e he
  linarith
theorem wQ_eq_sh10 (k u : ℕ) : wQ k u = ((wN k u * 2 ^ 10 : ℕ) : ℚ) / 2 ^ 16 := by
  unfold wQ; push_cast; ring
theorem wQ_mono {k u1 u2 : ℕ} (hk : k < 2) (h1 : u1 ≤ 50) (h2 : u2 ≤ 50) (hle : u1 ≤ u2) :
    wQ k u1 ≤ wQ k u2 := by
  unfold wQ; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (wN_mono k hk u1 h1 u2 h2 hle)) (by norm_num)

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  by_cases h : Nat.ble a b = true
  · rw [if_pos h, min_eq_left (Nat.le_of_ble_eq_true h)]
  · rw [if_neg h, min_eq_right (by have := mt Nat.ble_eq.mpr h; omega)]

theorem minF_eq (a b : ℕ) : minF a b = min a b := by
  unfold minF; rw [force_eq, force_eq]; exact minN_eq a b

theorem nat_shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem nat_shr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
theorem nat_land (a n : ℕ) : Nat.land a (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n

theorem packHorner_eq (n : ℕ) (f : ℕ → ℕ) :
    ∀ acc, packHorner n f acc = acc * (2 ^ 275) ^ n + pack 275 n f := by
  induction n with
  | zero => intro acc; simp [packHorner, pack_zero]
  | succ m ih =>
    intro acc
    change force acc (fun acc => packHorner m f (Nat.add (Nat.shiftLeft acc 275) (f m))) = _
    rw [force_eq, ih, nat_shl, Nat.add_eq]
    rw [show pack 275 (m + 1) f = pack 275 m f + f m * (2 ^ 275) ^ m by
      unfold pack; exact Finset.sum_range_succ _ m]
    ring

theorem packHorner_pkD (g : ℕ → ℕ) :
    packHorner 51 (fun m => g (Nat.sub 50 m)) 0 = pkD 275 51 g := by
  rw [packHorner_eq, zero_mul, zero_add]; rfl

theorem alN_ok (n : ℕ) (f : ℕ → Bool) : alN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [alN]
  | succ m ih =>
    change cond (f m) (alN m f) false = true ↔ _
    cases hf : f m
    · simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨m, Nat.lt_succ_self m, by simp [hf]⟩
    · simp only [Bool.cond_true, ih]
      constructor
      · intro h i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl; exact h i h1; exact hf
      · intro h i hi; exact h i (Nat.lt_succ_of_lt hi)

def pad11Fun (f : ℕ → ℕ) (j : ℕ) : ℕ := if j < 11 then f 50 else f (61 - j)
def pad15Fun (f : ℕ → ℕ) (j : ℕ) : ℕ := if j < 51 then f j else f 50

theorem ones_pack {W : ℕ} (hW : 0 < W) (n a : ℕ) : a * ones W n = pack W n (fun _ => a) := by
  rw [ones_eq hW]; unfold pack; simp only [mul_sum, one_mul]

theorem pad11_dn_eq {W : ℕ} (hW : 0 < W) {f : ℕ → ℕ} (hf : ∀ u < 51, f u < 2 ^ W) :
    pad11_dn W (2 ^ W - 1) (ones W 11) (pkD W 51 f) = pack W 62 (pad11Fun f) := by
  unfold pad11_dn
  rw [force_eq, nat_shl, nat_land, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
  have hmod : pkD W 51 f % 2 ^ W = f 50 := by
    unfold pkD
    have h1 := pack_mod (W := W) (a := 1) (b := 50) (f := fun j => f (50 - j)) (fun i hi => hf (50 - i) (by omega))
    simpa [pack_succ, pack_zero] using h1
  rw [hmod, ones_pack hW, show 62 = 11 + 51 by rfl, pack_append 11 51, add_comm]
  refine congrArg₂ (· + ·) (pack_congr fun j hj => by unfold pad11Fun; rw [if_pos hj]) ?_
  unfold pkD
  rw [show 11 * W = W * 11 from Nat.mul_comm 11 W, pow_mul, mul_comm (pack W 51 _)]
  exact congrArg ((2 ^ W) ^ 11 * ·) (pack_congr fun j hj => by unfold pad11Fun; rw [if_neg (by omega)]; exact congrArg f (by omega))

theorem pad15_up_eq {W : ℕ} (hW : 0 < W) {f : ℕ → ℕ} (hf : ∀ u < 51, f u < 2 ^ W) :
    pad15_up W (ones W 15) (pack W 51 f) = pack W 66 (pad15Fun f) := by
  unfold pad15_up
  rw [force_eq, nat_shr, nat_shl, Nat.add_eq, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq]
  have hdiv : pack W 51 f / 2 ^ (50 * W) = f 50 := by
    rw [show 50 * W = W * 50 by ring, pow_mul, show (51 : ℕ) = 50 + 1 by rfl,
        pack_div 1 (fun i hi => hf i (by omega))]
    simp [pack_succ, pack_zero]
  rw [hdiv, ones_pack hW, show 66 = 51 + 15 by rfl, pack_append 51 15]
  refine congrArg₂ (· + ·) (pack_congr fun j hj => by unfold pad15Fun; rw [if_pos hj]) ?_
  rw [show 51 * W = W * 51 by ring, pow_mul, mul_comm]
  exact congrArg ((2 ^ W) ^ 51 * ·) (pack_congr fun j _ => by unfold pad15Fun; rw [if_neg (by omega)])

theorem pack_ceil_51 {W sh : ℕ} (hW : 0 < W) (hsh : sh ≤ W) {g : ℕ → ℕ} (hg : ∀ j < 51, g j + (2 ^ sh - 1) < 2 ^ W) :
    Nat.land (Nat.shiftRight (Nat.add (pack W 51 g) (ones W 51 * (2 ^ sh - 1))) sh)
      (ones W 51 * (2 ^ (W - sh) - 1)) =
    pack W 51 (fun j => cdv (g j) sh) := by
  have h1 := pack_ceil (W := W) hsh 51 hg
  rw [mul_comm (ones W 51), mul_comm (ones W 51), ones_pack hW, ones_pack hW, nat_shr, Nat.add_eq]
  exact h1

/-- Extract `pad11_dn` middle 51 slots by shifting right by `11 * W` and masking `51 * W` bits. -/
theorem extract_mid51 {W D : ℕ} {g : ℕ → ℕ}
    (hg : ∀ j < 51 + 2 * D, g j < 2 ^ W) :
    Nat.land (Nat.shiftRight (pack W (51 + 2 * D) g) (D * W)) (2 ^ (51 * W) - 1) =
    pack W 51 (fun j => g (D + j)) := by
  rw [nat_shr, nat_land]
  rw [show D * W = W * D by ring, pow_mul, show 51 + 2 * D = D + (51 + D) by omega,
      pack_div (51 + D) (fun i hi => hg i (by omega))]
  rw [show 51 * W = W * 51 by ring, pow_mul, pack_mod D (fun i hi => hg (D + i) (by omega))]

/-- Exact mathematical specification of one `(x, z)` term of `V13`. -/
noncomputable def v13Term (k s a x z u : ℕ) : ℕ :=
  let v1 := min (u + ls (min x 8)) 50
  let v2 := min (u + ls (min z 8)) 50
  let t11 := tss PDW.MM.TS s x (z - x) (min s 8 - a)
  if a = 8 then
    (wN k v1 * 2 ^ 10) * (wN k v2 * 2 ^ 10) * t11
  else
    let w1h := wN k (min (v1 + 11) 50) * 2 ^ 10
    let w2h := wN k (min (v2 + 11) 50) * 2 ^ 10
    let m0 := w1h * w2h * t11
    if a < 5 then
      let j := z - x
      let cbb := alphaN k v1 * alphaN k v2 * ts64 TS_bb s x j a
      let c1b := w1h * alphaN k v2 * ts64 TS_1b s x j a
      let cb1 := alphaN k v1 * w2h * ts64 TS_b1 s x j a
      min (min m0 cbb) (min c1b cb1)
    else m0

noncomputable def v13Raw (k s a u : ℕ) : ℕ :=
  ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x), nth 0 PWL.lu x * nth 0 PWL.lu z * v13Term k s a x z u

noncomputable def V13U (k s a u : ℕ) : ℕ := cdv (v13Raw k s a u) 99

/-- Fast boolean check that every slot `j < 51` of `V13_0` and `V13_1` is `≤ 2 ^ 164` and `v13Raw < 2 ^ 274`. -/
noncomputable def v13MassChk (V : List (List ℕ)) : Bool :=
  force (Nat.sub (Nat.shiftLeft 1 275) 1) fun m275 =>
  force (Nat.shiftLeft 1 164) fun lim =>
  alN 29 fun s =>
    let row := nth [] V s
    alN (Nat.succ (minN s 8)) fun a =>
      let p := Nat.shiftRight (nth 0 row a) (Nat.mul 11 275)
      alN 51 fun j => Nat.ble (Nat.land (Nat.shiftRight p (Nat.mul j 275)) m275) lim

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13Mass_0 : v13MassChk V13_0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem v13Mass_1 : v13MassChk V13_1 = true := by decide +kernel

/-- Bound on `tss PDW.MM.TS` for all `s ≤ 28`, giving `v13Raw < 2 ^ 274` with huge headroom. -/
noncomputable def tsMaxChk : Bool :=
  force (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
  force (Nat.shiftLeft 1 43) fun lim =>
  alN 29 fun s =>
    let sRow := nth [] PDW.MM.TS s
    alN (Nat.succ s) fun x =>
      let xRow := nth [] sRow x
      alN (Nat.succ (Nat.sub s x)) fun j =>
        alN (Nat.succ (minN s 8)) fun b =>
          Nat.ble (Nat.land (Nat.shiftRight (nth 0 xRow j) (Nat.mul 256 b)) m256) lim

set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
theorem tsMax_ok : tsMaxChk = true := by decide +kernel

theorem lu_lt96 : ∀ x ≤ 28, nth 0 PWL.lu x < 2 ^ 96 := by decide
theorem wN_le64_all : ∀ k < 2, ∀ u ≤ 50, wN k u ≤ 64 := by decide

theorem tss_le43 {s x j b : ℕ} (hs : s ≤ 28) (hx : x ≤ s) (hj : j ≤ s - x) (hb : b ≤ min s 8) :
    tss PDW.MM.TS s x j b ≤ 2 ^ 43 := by
  have h := tsMax_ok
  unfold tsMaxChk at h
  rw [force_eq, force_eq, alN_ok] at h
  have h1 := (alN_ok _ _).mp (h s (by omega)) x (by omega)
  have h2 := (alN_ok _ _).mp h1 j (by rw [Nat.sub_eq]; omega)
  have h3 := (alN_ok _ _).mp h2 b (by rw [minN_eq]; omega)
  have hle := Nat.le_of_ble_eq_true h3
  rw [nat_shl, nat_shl, one_mul, one_mul, Nat.sub_eq, Nat.mul_eq, nat_shr, nat_land] at hle
  unfold tss slot P512S.at3
  rwa [← pow_mul]

theorem v13Term_le {k s a x z u : ℕ} (hk : k < 2) (hs : s ≤ 28) (ha : a ≤ min s 8)
    (hxz : x ≤ z) (hsT : x + z ≤ s) :
    v13Term k s a x z u ≤ 2 ^ 75 := by
  unfold v13Term
  have ht : tss PDW.MM.TS s x (z - x) (min s 8 - a) ≤ 2 ^ 43 :=
    tss_le43 hs (by omega) (by omega) (by omega)
  have hw : ∀ v ≤ 50, wN k v * 2 ^ 10 ≤ 2 ^ 16 := fun v hv => by
    have := wN_le64_all k hk v hv; omega
  split_ifs
  · calc (wN k (min (u + ls (min x 8)) 50) * 2 ^ 10) * (wN k (min (u + ls (min z 8)) 50) * 2 ^ 10) *
          tss PDW.MM.TS s x (z - x) (min s 8 - a)
        ≤ 2 ^ 16 * 2 ^ 16 * 2 ^ 43 := Nat.mul_le_mul (Nat.mul_le_mul (hw _ (min_le_right _ _)) (hw _ (min_le_right _ _))) ht
      _ = 2 ^ 75 := by norm_num
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    calc (wN k (min (min (u + ls (min x 8)) 50 + 11) 50) * 2 ^ 10) *
          (wN k (min (min (u + ls (min z 8)) 50 + 11) 50) * 2 ^ 10) *
          tss PDW.MM.TS s x (z - x) (min s 8 - a)
        ≤ 2 ^ 16 * 2 ^ 16 * 2 ^ 43 := Nat.mul_le_mul (Nat.mul_le_mul (hw _ (min_le_right _ _)) (hw _ (min_le_right _ _))) ht
      _ = 2 ^ 75 := by norm_num
  · calc (wN k (min (min (u + ls (min x 8)) 50 + 11) 50) * 2 ^ 10) *
          (wN k (min (min (u + ls (min z 8)) 50 + 11) 50) * 2 ^ 10) *
          tss PDW.MM.TS s x (z - x) (min s 8 - a)
        ≤ 2 ^ 16 * 2 ^ 16 * 2 ^ 43 := Nat.mul_le_mul (Nat.mul_le_mul (hw _ (min_le_right _ _)) (hw _ (min_le_right _ _))) ht
      _ = 2 ^ 75 := by norm_num

theorem v13Raw_lt {k s a u : ℕ} (hk : k < 2) (hs : s ≤ 28) (ha : a ≤ min s 8) :
    v13Raw k s a u + (2 ^ 99 - 1) < 2 ^ 275 := by
  unfold v13Raw
  have hsum : ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x), nth 0 PWL.lu x * nth 0 PWL.lu z * v13Term k s a x z u ≤
      ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x), (2 ^ 96 * 2 ^ 96 * 2 ^ 75) := by
    refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
    simp only [mem_Icc] at hx hz
    have h1 := (lu_lt96 x (by omega)).le
    have h2 := (lu_lt96 z (by omega)).le
    have h3 := v13Term_le (u := u) hk hs ha hz.1 (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hcnt : (∑ x ∈ Icc 1 s, (Icc x (s - x)).card) ≤ 196 := by
    have hall : ∀ s' ≤ 28, (∑ x ∈ Icc 1 s', (Icc x (s' - x)).card) ≤ 196 := by decide
    exact hall s hs
  have htot : ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x), (2 ^ 96 * 2 ^ 96 * 2 ^ 75) ≤ 196 * (2 ^ 96 * 2 ^ 96 * 2 ^ 75) := by
    simp only [sum_const, smul_eq_mul, ← sum_mul]; exact Nat.mul_le_mul_right _ hcnt
  have hbig : 196 * (2 ^ 96 * 2 ^ 96 * 2 ^ 75) + (2 ^ 99 - 1) < 2 ^ 275 := by
    have hp : 2 ^ 96 * 2 ^ 96 * 2 ^ 75 = 2 ^ 267 := by rw [← pow_add, ← pow_add]
    have h99 : 2 ^ 99 - 1 ≤ 2 ^ 267 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by decide))
    have h1 : 196 * 2 ^ 267 + (2 ^ 99 - 1) ≤ 197 * 2 ^ 267 :=
      (Nat.add_le_add_left h99 _).trans (le_of_eq (by ring))
    have h2 : 197 * 2 ^ 267 < 2 ^ 8 * 2 ^ 267 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    have h3 : 2 ^ 8 * 2 ^ 267 = 2 ^ 275 := by rw [← pow_add]
    rw [hp]; exact lt_of_le_of_lt h1 (h3 ▸ h2)
  exact lt_of_le_of_lt (Nat.add_le_add_right (hsum.trans htot) _) hbig

theorem v13One_eq {k s a : ℕ} (hk : k < 2) (hs : s ≤ 28) (ha : a ≤ min s 8) :
    v13One (if k = 0 then w0L else w1L) (if k = 0 then a0L else a1L) s a
      (2 ^ 256 - 1) (2 ^ 64 - 1) (ones 275 51 * (2 ^ 99 - 1)) (ones 275 51 * (2 ^ 176 - 1))
      (2 ^ 275 - 1) (ones 275 11) =
    pad11_dn 275 (2 ^ 275 - 1) (ones 275 11) (pkD 275 51 (V13U k s a)) := by
  unfold v13One
  rw [force_eq, force_eq]
  have hacc : (sumv s fun x' =>
      let x := Nat.succ x'
      let zMax := Nat.sub s x
      if Nat.ble x zMax then
        let lux := nth 0 PWL.lu x
        let lx := nth 0 lsL (minN x 8)
        let xRowTS := nth [] (nth [] PDW.MM.TS s) x
        let xRowBB := nth [] (nth [] TS_bb s) x
        let xRow1B := nth [] (nth [] TS_1b s) x
        let xRowB1 := nth [] (nth [] TS_b1 s) x
        Nat.mul lux (sumv (Nat.succ (Nat.sub zMax x)) fun j =>
          let z := Nat.add x j
          force (Nat.land (Nat.shiftRight (nth 0 xRowTS j) (Nat.mul 256 (Nat.sub (minN s 8) a))) (2 ^ 256 - 1)) fun t11 =>
          if Nat.beq t11 0 then 0 else
          let luz := nth 0 PWL.lu z
          let lz := nth 0 lsL (minN z 8)
          if Nat.beq a 8 then
            Nat.mul luz (packHorner 51 (fun m =>
              let u := Nat.sub 50 m
              let v1 := minN (Nat.add u lx) 50
              let v2 := minN (Nat.add u lz) 50
              let w1 := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) v1) 10
              let w2 := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) v2) 10
              if Nat.beq w1 0 then 0 else if Nat.beq w2 0 then 0 else
              Nat.mul (Nat.mul w1 w2) t11) 0)
          else if Nat.ble a 4 then
            force (Nat.land (Nat.shiftRight (nth 0 xRowBB j) (Nat.mul 64 a)) (2 ^ 64 - 1)) fun tbb =>
            force (Nat.land (Nat.shiftRight (nth 0 xRow1B j) (Nat.mul 64 a)) (2 ^ 64 - 1)) fun t1b =>
            force (Nat.land (Nat.shiftRight (nth 0 xRowB1 j) (Nat.mul 64 a)) (2 ^ 64 - 1)) fun tb1 =>
            Nat.mul luz (packHorner 51 (fun m =>
              let u := Nat.sub 50 m
              let v1 := minN (Nat.add u lx) 50
              let v2 := minN (Nat.add u lz) 50
              let w1h := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) (minN (Nat.add v1 11) 50)) 10
              let w2h := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) (minN (Nat.add v2 11) 50)) 10
              if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else
              let m0 := Nat.mul (Nat.mul w1h w2h) t11
              let a1 := nth 0 (if k = 0 then a0L else a1L) v1
              let a2 := nth 0 (if k = 0 then a0L else a1L) v2
              let cbb := Nat.mul (Nat.mul a1 a2) tbb
              let c1b := Nat.mul (Nat.mul w1h a2) t1b
              let cb1 := Nat.mul (Nat.mul a1 w2h) tb1
              minF (minF m0 cbb) (minF c1b cb1)) 0)
          else
            Nat.mul luz (packHorner 51 (fun m =>
              let u := Nat.sub 50 m
              let v1 := minN (Nat.add u lx) 50
              let v2 := minN (Nat.add u lz) 50
              let w1h := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) (minN (Nat.add v1 11) 50)) 10
              let w2h := Nat.shiftLeft (nth 0 (if k = 0 then w0L else w1L) (minN (Nat.add v2 11) 50)) 10
              if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else
              Nat.mul (Nat.mul w1h w2h) t11) 0))
      else 0) = pkD 275 51 (v13Raw k s a) := by
    rw [sumv_eq]
    unfold pkD v13Raw
    rw [← pack_sum]
    have hshift : (∑ x' ∈ range s,
        if Nat.ble (x' + 1) (s - (x' + 1)) then
          nth 0 PWL.lu (x' + 1) * sumv (s - (x' + 1) - (x' + 1) + 1) fun j =>
            force (Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] PDW.MM.TS s) (x' + 1)) j) (256 * (minN s 8 - a))) (2 ^ 256 - 1)) fun t11 =>
            if Nat.beq t11 0 then 0 else
            let luz := nth 0 PWL.lu (x' + 1 + j)
            let lx := nth 0 lsL (minN (x' + 1) 8)
            let lz := nth 0 lsL (minN (x' + 1 + j) 8)
            if Nat.beq a 8 then
              luz * packHorner 51 (fun m =>
                let u := 50 - m; let v1 := minN (u + lx) 50; let v2 := minN (u + lz) 50
                let w1 := (nth 0 (if k = 0 then w0L else w1L) v1).shiftLeft 10
                let w2 := (nth 0 (if k = 0 then w0L else w1L) v2).shiftLeft 10
                if Nat.beq w1 0 then 0 else if Nat.beq w2 0 then 0 else w1 * w2 * t11) 0
            else if Nat.ble a 4 then
              force (Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_bb s) (x' + 1)) j) (64 * a)) (2 ^ 64 - 1)) fun tbb =>
              force (Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_1b s) (x' + 1)) j) (64 * a)) (2 ^ 64 - 1)) fun t1b =>
              force (Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_b1 s) (x' + 1)) j) (64 * a)) (2 ^ 64 - 1)) fun tb1 =>
              luz * packHorner 51 (fun m =>
                let u := 50 - m; let v1 := minN (u + lx) 50; let v2 := minN (u + lz) 50
                let w1h := (nth 0 (if k = 0 then w0L else w1L) (minN (v1 + 11) 50)).shiftLeft 10
                let w2h := (nth 0 (if k = 0 then w0L else w1L) (minN (v2 + 11) 50)).shiftLeft 10
                if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else
                let m0 := w1h * w2h * t11
                let a1 := nth 0 (if k = 0 then a0L else a1L) v1
                let a2 := nth 0 (if k = 0 then a0L else a1L) v2
                minF (minF m0 (a1 * a2 * tbb)) (minF (w1h * a2 * t1b) (a1 * w2h * tb1))) 0
            else
              luz * packHorner 51 (fun m =>
                let u := 50 - m; let v1 := minN (u + lx) 50; let v2 := minN (u + lz) 50
                let w1h := (nth 0 (if k = 0 then w0L else w1L) (minN (v1 + 11) 50)).shiftLeft 10
                let w2h := (nth 0 (if k = 0 then w0L else w1L) (minN (v2 + 11) 50)).shiftLeft 10
                if Nat.beq w1h 0 then 0 else if Nat.beq w2h 0 then 0 else w1h * w2h * t11) 0
        else 0) =
        ∑ x ∈ Icc 1 s, pack 275 51 fun m => ∑ z ∈ Icc x (s - x), nth 0 PWL.lu x * nth 0 PWL.lu z * v13Term k s a x z (50 - m) := by
      refine sum_nbij' (fun x' => x' + 1) (fun x => x - 1)
        (fun x' hx' => by simp only [mem_range, mem_Icc] at hx' ⊢; omega)
        (fun x hx => by simp only [mem_range, mem_Icc] at hx ⊢; omega)
        (fun _ _ => by omega) (fun x hx => by simp only [mem_Icc] at hx; omega) ?_
      intro x' hx'
      set x := x' + 1
      by_cases hxz : x ≤ s - x
      · rw [if_pos (Nat.ble_eq.mpr hxz), sumv_eq, ← pack_sum, mul_sum]
        refine sum_nbij' (fun j => x + j) (fun z => z - x)
          (fun j hj => by simp only [mem_range, mem_Icc] at hj ⊢; omega)
          (fun z hz => by simp only [mem_range, mem_Icc] at hz ⊢; omega)
          (fun _ _ => by omega) (fun z hz => by simp only [mem_Icc] at hz; omega) ?_
        intro j hj
        have hj' := mem_range.mp hj
        set z := x + j
        have hzx : z - x = j := by omega
        rw [force_eq]
        have ht11 : Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] PDW.MM.TS s) x) j) (256 * (minN s 8 - a))) (2 ^ 256 - 1) =
            tss PDW.MM.TS s x (z - x) (min s 8 - a) := by
          unfold tss slot P512S.at3
          rw [minN_eq, hzx, nat_shr, nat_land, pow_mul]
        rw [ht11]
        have hlx : nth 0 lsL (minN x 8) = ls (min x 8) := by rw [minN_eq, ls_eq_list _ (min_le_right _ _)]
        have hlz : nth 0 lsL (minN z 8) = ls (min z 8) := by rw [minN_eq, ls_eq_list _ (min_le_right _ _)]
        have hw : ∀ v ≤ 50, (nth 0 (if k = 0 then w0L else w1L) v).shiftLeft 10 = wN k v * 2 ^ 10 := fun v hv => by
          rw [nat_shl, ← wN_eq_list k hk v hv]
        have hpk : ∀ f : ℕ → ℕ, nth 0 PWL.lu x * (nth 0 PWL.lu z * packHorner 51 f 0) =
            pack 275 51 fun m => nth 0 PWL.lu x * nth 0 PWL.lu z * f m := fun f => by
          rw [packHorner_eq, zero_mul, zero_add, ← mul_assoc]; unfold pack; rw [mul_sum]
          exact sum_congr rfl fun m _ => by ring
        by_cases ht0 : tss PDW.MM.TS s x (z - x) (min s 8 - a) = 0
        · rw [if_pos (Nat.beq_eq.mpr ht0), mul_zero]
          symm; unfold pack; refine sum_eq_zero fun m _ => ?_
          have hv0 : v13Term k s a x z (50 - m) = 0 := by
            unfold v13Term; rw [ht0]; split_ifs <;> simp
          dsimp only; rw [hv0, mul_zero, zero_mul]
        · rw [if_neg (mt Nat.beq_eq.mp ht0)]
          have hlx' : nth 0 lsL (min x 8) = ls (min x 8) := (ls_eq_list _ (min_le_right _ _)).symm
          have hlz' : nth 0 lsL (min z 8) = ls (min z 8) := (ls_eq_list _ (min_le_right _ _)).symm
          by_cases ha8 : a = 8
          · rw [if_pos (Nat.beq_eq.mpr ha8), hpk]
            refine pack_congr fun m _ => ?_
            refine congrArg (nth 0 PWL.lu x * nth 0 PWL.lu z * ·) ?_
            unfold v13Term; rw [if_pos ha8]
            simp only [minN_eq, hlx', hlz', hw _ (min_le_right _ _)]
            split_ifs with h1 h2
            · rw [Nat.beq_eq.mp h1, zero_mul, zero_mul]
            · rw [Nat.beq_eq.mp h2, mul_zero, zero_mul]
            · rfl
          · rw [if_neg (mt Nat.beq_eq.mp ha8)]
            have hal : ∀ v ≤ 50, nth 0 (if k = 0 then a0L else a1L) v = alphaN k v := fun v hv =>
              (alphaN_eq_list k hk v hv).symm
            by_cases ha4 : a ≤ 4
            · rw [if_pos (Nat.ble_eq.mpr ha4), force_eq, force_eq, force_eq, hpk]
              refine pack_congr fun m _ => ?_
              refine congrArg (nth 0 PWL.lu x * nth 0 PWL.lu z * ·) ?_
              unfold v13Term; rw [if_neg ha8, if_pos (show a < 5 by omega)]
              have hbb : Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_bb s) x) j) (64 * a)) (2 ^ 64 - 1) = ts64 TS_bb s x (z - x) a := by
                unfold ts64; rw [hzx, nat_shr, nat_land, pow_mul]
              have h1b : Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_1b s) x) j) (64 * a)) (2 ^ 64 - 1) = ts64 TS_1b s x (z - x) a := by
                unfold ts64; rw [hzx, nat_shr, nat_land, pow_mul]
              have hb1 : Nat.land (Nat.shiftRight (nth 0 (nth [] (nth [] TS_b1 s) x) j) (64 * a)) (2 ^ 64 - 1) = ts64 TS_b1 s x (z - x) a := by
                unfold ts64; rw [hzx, nat_shr, nat_land, pow_mul]
              simp only [minN_eq, hlx', hlz', hw _ (min_le_right _ _), hal _ (min_le_right _ _), minF_eq]
              rw [hbb, h1b, hb1]
              split_ifs with h1 h2
              · rw [Nat.beq_eq.mp h1, zero_mul, zero_mul, zero_min, zero_min]
              · rw [Nat.beq_eq.mp h2, mul_zero, zero_mul, zero_min, zero_min]
              · rfl
            · rw [if_neg (mt Nat.ble_eq.mp ha4), hpk]
              refine pack_congr fun m _ => ?_
              refine congrArg (nth 0 PWL.lu x * nth 0 PWL.lu z * ·) ?_
              unfold v13Term; rw [if_neg ha8, if_neg (show ¬ a < 5 by omega)]
              simp only [minN_eq, hlx', hlz', hw _ (min_le_right _ _)]
              split_ifs with h1 h2
              · rw [Nat.beq_eq.mp h1, zero_mul, zero_mul]
              · rw [Nat.beq_eq.mp h2, mul_zero, zero_mul]
              · rfl
      · rw [if_neg (mt Nat.ble_eq.mp hxz)]
        have hempty : Icc x (s - x) = ∅ := Icc_eq_empty (by omega)
        simp [hempty, pack]
    exact hshift
  rw [hacc]
  have hceil := pack_ceil_51 (W := 275) (sh := 99) (by omega) (by omega) (g := fun m => v13Raw k s a (50 - m))
    (fun m _ => v13Raw_lt hk hs ha)
  unfold pkD V13U
  rw [hceil]

/-- Specification of `V13_0` and `V13_1` from the verified `v13_0_a..c`, `v13_1_a..c`, and `v13Mass_0/1`. -/
theorem V13_spec {k s a : ℕ} (hk : k < 2) (hs : s ≤ 28) (ha : a ≤ min s 8) :
    nth 0 (nth [] (if k = 0 then V13_0 else V13_1) s) a =
      pad11_dn 275 (2 ^ 275 - 1) (ones 275 11) (pkD 275 51 (V13U k s a)) ∧
    ∀ u < 51, V13U k s a u ≤ 2 ^ 164 := by
  have hchk : ∀ sLo n, v13CheckRange (if k = 0 then w0L else w1L) (if k = 0 then a0L else a1L)
      (if k = 0 then V13_0 else V13_1) sLo n = true →
      sLo ≤ s → s < sLo + n →
      nth 0 (nth [] (if k = 0 then V13_0 else V13_1) s) a =
        pad11_dn 275 (2 ^ 275 - 1) (ones 275 11) (pkD 275 51 (V13U k s a)) := fun sLo n hc hlo hhi => by
    unfold v13CheckRange at hc
    rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, alN_ok] at hc
    have h1 := (alN_ok _ _).mp (hc (s - sLo) (by omega)) a (by rw [Nat.add_eq, minN_eq]; omega)
    have heq := Nat.beq_eq.mp h1
    rw [Nat.add_eq, show sLo + (s - sLo) = s by omega] at heq
    have hsh : ∀ m, Nat.sub (Nat.shiftLeft 1 m) 1 = 2 ^ m - 1 := fun m => by rw [Nat.sub_eq, nat_shl, one_mul]
    simp only [hsh, Nat.mul_eq] at heq
    exact heq.trans (v13One_eq hk hs ha)
  have hcell : nth 0 (nth [] (if k = 0 then V13_0 else V13_1) s) a =
      pad11_dn 275 (2 ^ 275 - 1) (ones 275 11) (pkD 275 51 (V13U k s a)) := by
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · by_cases h16 : s < 16
      · exact hchk 0 16 v13_0_a (by omega) h16
      · by_cases h23 : s < 23
        · exact hchk 16 7 v13_0_b (by omega) h23
        · exact hchk 23 6 v13_0_c (by omega) (by omega)
    · by_cases h16 : s < 16
      · exact hchk 0 16 v13_1_a (by omega) h16
      · by_cases h23 : s < 23
        · exact hchk 16 7 v13_1_b (by omega) h23
        · exact hchk 23 6 v13_1_c (by omega) (by omega)
  refine ⟨hcell, fun u hu => ?_⟩
  have hm : v13MassChk (if k = 0 then V13_0 else V13_1) = true := by
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl; exacts [v13Mass_0, v13Mass_1]
  unfold v13MassChk at hm
  rw [force_eq, force_eq, alN_ok] at hm
  have h1 := (alN_ok _ _).mp (hm s (by omega)) a (by rw [minN_eq]; omega)
  have h2 := (alN_ok _ _).mp h1 (50 - u) (by omega)
  have hle := Nat.le_of_ble_eq_true h2
  rw [hcell] at hle
  have hlt : ∀ u' < 51, V13U k s a u' < 2 ^ 275 := fun u' _ => by
    unfold V13U cdv
    have hraw := v13Raw_lt (u := u') hk hs ha
    exact (Nat.div_le_self _ _).trans_lt hraw
  rw [pad11_dn_eq (by omega) hlt, nat_shr, nat_shr, nat_shl, nat_shl, one_mul, one_mul,
      Nat.sub_eq, Nat.mul_eq, Nat.mul_eq, nat_land] at hle
  rw [show 11 * 275 = 275 * 11 by ring, pow_mul, show (62 : ℕ) = 11 + 51 by rfl,
      pack_div 51 (fun i hi => by unfold pad11Fun; split_ifs <;> exact hlt _ (by omega))] at hle
  have hsl := slot_pack (W := 275) (n := 51) (i := 50 - u) (f := fun i => pad11Fun (V13U k s a) (11 + i))
    (fun i hi => by unfold pad11Fun; rw [if_neg (by omega)]; exact hlt (61 - (11 + i)) (by omega)) (by omega)
  unfold slot at hsl
  rw [show (50 - u) * 275 = 275 * (50 - u) by ring, pow_mul, hsl] at hle
  unfold pad11Fun at hle
  rw [if_neg (by omega), show 61 - (11 + (50 - u)) = u by omega] at hle
  exact hle

/-! ### Part 2: Round-13 leaf pair bound (`o13Leaf` & `o13Leaf_bound`) -/

/-- Weighted Round-13 pair expectation summed over distinct Round-13 leaves `l ≠ m`, starting from prior score `u`. -/
noncomputable def o13Leaf {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (p : I → Owner) (t : Owner) (u : ℕ) : ℚ :=
  umean (I → Leaf) fun r => umean (I → Wd) fun v => umean (I → PWL.SigL) fun sig =>
    umean Leaf fun l => ∑ m ∈ univ.erase l,
      let u1 := min (u + sc8 scQ (clA p t).card (frc p t l r v) + ls (clA (fun i => shift (p i) (r i)) (shift t l)).card) 50
      let u2 := min (u + sc8 scQ (clA p t).card (frc p t m r v) + ls (clA (fun i => shift (p i) (r i)) (shift t m)).card) 50
      (wQ k u1 * frc p t l r v * PWL.cL (fun i => shift (p i) (r i)) (shift t l) sig) *
      (wQ k u2 * frc p t m r v * PWL.cL (fun i => shift (p i) (r i)) (shift t m) sig)

theorem o13Leaf_nn {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → Owner) (t : Owner) (u : ℕ) :
    0 ≤ o13Leaf k p t u := by
  unfold o13Leaf
  refine umean_nonneg fun r => umean_nonneg fun v => umean_nonneg fun sig => umean_nonneg fun l =>
    sum_nonneg fun m _ => mul_nonneg
      (mul_nonneg (mul_nonneg (wQ_nn _ _) (frZ_nonneg _ _ _ _)) (PWE.cL_01 _ _ _).1)
      (mul_nonneg (mul_nonneg (wQ_nn _ _) (frZ_nonneg _ _ _ _)) (PWE.cL_01 _ _ _).1)

private theorem dvl_lt3 : ∀ l m : Leaf, dvl l m < 3 := by decide +kernel
private theorem dvl_cnt : ∀ (l : Leaf) (d : Fin 3),
    ((univ.erase l).filter fun m => dvl l m = d.val).card =
      if d.val = 0 then 4 else if d.val = 1 then 2 else 1 := by decide +kernel

/-- `ts28` summed over `m ∈ univ.erase l` for an unordered hit pair `x ≤ z`, `x + z ≤ s`. -/
theorem ts28_pair_bound {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf)
    {s x z : ℕ} (hs : Fintype.card Z = s) (h28 : s ≤ 28) (hxz : x ≤ z) (hsT : x + z ≤ s) :
    ∑ m ∈ univ.erase l, umean (Z → Leaf) (fun r => umean (M → Wd) fun v =>
      if (hi r l = x ∧ hi r m = z) ∨ (hi r l = z ∧ hi r m = x) then
        frZ M l r v * frZ M m r v else 0) ≤
      (tss PDW.MM.TS s x (z - x) (min s 8 - min M.card 8) : ℚ) / 2 ^ 40 := by
  obtain ⟨TS, hOK, hLit⟩ := PWS.ts28
  have ha : M.card ≤ s := hs ▸ card_le_univ M
  have hM : M.card + (s - M.card) = s := by omega
  have h1 : ∀ m ∈ univ.erase l,
      (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
        if (hi r l = x ∧ hi r m = z) ∨ (hi r l = z ∧ hi r m = x) then frZ M l r v * frZ M m r v else 0) ≤
      TS (dvl l m) M.card (s - M.card) x z + if x < z then TS (dvl l m) M.card (s - M.card) z x else 0 := fun m hm => by
    have hlm : l ≠ m := (mem_erase.mp hm).1.symm
    have hle1 := hOK Z M l m x z hlm (hs.symm ▸ h28) (hs.symm ▸ hsT)
    rw [hs] at hle1
    by_cases hlt : x < z
    · rw [if_pos hlt]
      have hle2 := hOK Z M l m z x hlm (hs.symm ▸ h28) (by rw [hs]; omega)
      rw [hs] at hle2
      have hsp : ∀ (r : Z → Leaf) (v : M → Wd),
          (if (hi r l = x ∧ hi r m = z) ∨ (hi r l = z ∧ hi r m = x) then frZ M l r v * frZ M m r v else 0) =
          (if hi r l = x ∧ hi r m = z then frZ M l r v * frZ M m r v else 0) +
          (if hi r l = z ∧ hi r m = x then frZ M l r v * frZ M m r v else 0) := fun r v => by
        by_cases c1 : hi r l = x ∧ hi r m = z
        · have c2 : ¬ (hi r l = z ∧ hi r m = x) := by omega
          rw [if_pos (Or.inl c1), if_pos c1, if_neg c2, add_zero]
        · by_cases c2 : hi r l = z ∧ hi r m = x
          · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2, zero_add]
          · rw [if_neg (by tauto), if_neg c1, if_neg c2, add_zero]
      simp_rw [hsp, umean_add]
      exact add_le_add hle1 hle2
    · rw [if_neg hlt, add_zero]
      have heq : x = z := by omega
      subst heq
      have hsp : ∀ (r : Z → Leaf) (v : M → Wd),
          (if (hi r l = x ∧ hi r m = x) ∨ (hi r l = x ∧ hi r m = x) then frZ M l r v * frZ M m r v else 0) =
          if hi r l = x ∧ hi r m = x then frZ M l r v * frZ M m r v else 0 := fun r v => by simp
      simp_rw [hsp]
      exact hle1
  refine (sum_le_sum h1).trans ?_
  have hdvl_cnt : ∀ d : ℕ, ((univ.erase l).filter fun m => dvl l m = d).card =
      if d = 0 then 4 else if d = 1 then 2 else if d = 2 then 1 else 0 := by
    intro d
    by_cases hd : d < 3
    · have hc := dvl_cnt l ⟨d, hd⟩
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> exact hc
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro m _; have := dvl_lt3 l m; omega
  have hpart : ∀ f : ℕ → ℚ, ∑ m ∈ univ.erase l, f (dvl l m) = 4 * f 0 + 2 * f 1 + f 2 := fun f => by
    have hcov : univ.erase l = ((univ.erase l).filter fun m => dvl l m = 0) ∪
        (((univ.erase l).filter fun m => dvl l m = 1) ∪ ((univ.erase l).filter fun m => dvl l m = 2)) := by
      ext m; simp only [mem_union, mem_filter]
      constructor
      · intro hm
        have hlt := dvl_lt3 l m
        rcases (show dvl l m = 0 ∨ dvl l m = 1 ∨ dvl l m = 2 by omega) with h | h | h
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr (Or.inl ⟨hm, h⟩)
        · exact Or.inr (Or.inr ⟨hm, h⟩)
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have d01 : Disjoint ((univ.erase l).filter fun m => dvl l m = 0)
        (((univ.erase l).filter fun m => dvl l m = 1) ∪ ((univ.erase l).filter fun m => dvl l m = 2)) :=
      disjoint_left.mpr fun m h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
    have d12 : Disjoint ((univ.erase l).filter fun m => dvl l m = 1) ((univ.erase l).filter fun m => dvl l m = 2) :=
      disjoint_left.mpr fun m h1 h2 => by simp only [mem_filter] at h1 h2; omega
    conv_lhs => rw [hcov]
    rw [sum_union d01, sum_union d12]
    have h0 : ∑ m ∈ (univ.erase l).filter fun m => dvl l m = 0, f (dvl l m) = 4 * f 0 := by
      rw [sum_congr rfl fun m hm => congrArg f (mem_filter.mp hm).2, sum_const, hdvl_cnt 0]; norm_num
    have h1 : ∑ m ∈ (univ.erase l).filter fun m => dvl l m = 1, f (dvl l m) = 2 * f 1 := by
      rw [sum_congr rfl fun m hm => congrArg f (mem_filter.mp hm).2, sum_const, hdvl_cnt 1]; norm_num
    have h2 : ∑ m ∈ (univ.erase l).filter fun m => dvl l m = 2, f (dvl l m) = f 2 := by
      rw [sum_congr rfl fun m hm => congrArg f (mem_filter.mp hm).2, sum_const, hdvl_cnt 2]; norm_num
    rw [h0, h1, h2]; ring
  rw [hpart (fun d => TS d M.card (s - M.card) x z + if x < z then TS d M.card (s - M.card) z x else 0)]
  have hks : 4 * (TS 0 M.card (s - M.card) x z + if x < z then TS 0 M.card (s - M.card) z x else 0) +
      2 * (TS 1 M.card (s - M.card) x z + if x < z then TS 1 M.card (s - M.card) z x else 0) +
      (TS 2 M.card (s - M.card) x z + if x < z then TS 2 M.card (s - M.card) z x else 0) =
      P512S.ks7 TS M.card (s - M.card) x z + if x < z then P512S.ks7 TS M.card (s - M.card) z x else 0 := by
    unfold P512S.ks7; split_ifs <;> ring
  rw [hks]
  have hb := hLit M.card (s - M.card) x z (by omega) hxz (by omega)
  rwa [hM] at hb

theorem r1_zero : PWL.r1 0 = 0 := by
  have h1 := (PWL.num28 (by decide : 0 ≤ 28)).1
  have h2 := (PWE.r12_01 0).1.1
  have hlu0 : nth 0 PWL.lu 0 = 0 := by decide
  rw [hlu0] at h1; norm_num at h1; linarith

theorem shift_inj_leaf (t : Owner) {l m : Leaf} (hne : l ≠ m) : shift t l ≠ shift t m := by
  intro h; unfold shift at h
  simp only [Prod.mk.injEq] at h
  exact hne h.2.2

theorem sA_shift_eq {I : Type} [Fintype I] [DecidableEq I] (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) :
    sA (fun i => shift (p i) (r i)) (shift t l) = hi (fun i : ↥(clG p t) => r i.val) l := by
  have h1 := (next_state p t l r).1
  simpa [sA, hi] using h1

/-- **Round-13 leaf pair bound**: `o13Leaf k p t u * 2 ^ 165 ≤ V13U k (clG p t).card (min (clA p t).card 8) u`. -/
theorem o13Leaf_bound {I : Type} [Fintype I] [DecidableEq I] {k u : ℕ}
    (hk : k < 2) (hu : u < 51) (p : I → Owner) (t : Owner) (hs : (clG p t).card ≤ 28) :
    o13Leaf k p t u * 2 ^ 165 ≤ (V13U k (clG p t).card (min (clA p t).card 8) u : ℚ) := by
  set s := (clG p t).card
  set a := (clA p t).card
  set M := ownM p t
  have haM : M.card = a := card_ownM p t
  have has : a ≤ s := card_le_card (clA_sub p t)
  -- Step 1: Integrate over `sig : I → PWL.SigL` using `PWL.lastP_diff`
  have hsig : o13Leaf k p t u =
      umean Leaf fun l => ∑ m ∈ univ.erase l,
        umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
          let x := hi rG l
          let z := hi rG m
          let u1 := min (u + sc8 scQ a (frZ M l rG vM) + ls x) 50
          let u2 := min (u + sc8 scQ a (frZ M m rG vM) + ls z) 50
          (wQ k u1 * frZ M l rG vM) * (wQ k u2 * frZ M m rG vM) * (PWL.r1 x * PWL.r1 z) := by
    unfold o13Leaf
    -- Move `umean Leaf` and `∑ m ∈ univ.erase l` to the outside, pull `umean (I → SigL)` inside
    have h1 : ∀ (r : I → Leaf) (v : I → Wd),
        (umean (I → PWL.SigL) fun sig => umean Leaf fun l => ∑ m ∈ univ.erase l,
          (wQ k (min (u + sc8 scQ a (frc p t l r v) + ls (clA (fun i => shift (p i) (r i)) (shift t l)).card) 50) *
            frc p t l r v * PWL.cL (fun i => shift (p i) (r i)) (shift t l) sig) *
          (wQ k (min (u + sc8 scQ a (frc p t m r v) + ls (clA (fun i => shift (p i) (r i)) (shift t m)).card) 50) *
            frc p t m r v * PWL.cL (fun i => shift (p i) (r i)) (shift t m) sig)) =
        umean Leaf fun l => ∑ m ∈ univ.erase l,
          (wQ k (min (u + sc8 scQ a (frc p t l r v) + ls (hi (fun i : ↥(clG p t) => r i.val) l)) 50) * frc p t l r v) *
          (wQ k (min (u + sc8 scQ a (frc p t m r v) + ls (hi (fun i : ↥(clG p t) => r i.val) m)) 50) * frc p t m r v) *
          (PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) l) * PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) m)) := fun r v => by
      rw [umean_comm]; refine umean_congr fun l => ?_
      rw [umean_sum]; refine sum_congr rfl fun m hm => ?_
      have hlm : l ≠ m := (mem_erase.mp hm).1.symm
      have hcl : ∀ l' : Leaf, (clA (fun i => shift (p i) (r i)) (shift t l')).card = hi (fun i : ↥(clG p t) => r i.val) l' :=
        fun l' => sA_shift_eq p t l' r
      simp_rw [hcl]
      have hre : ∀ sig : I → PWL.SigL,
          (wQ k (min (u + sc8 scQ a (frc p t l r v) + ls (hi (fun i : ↥(clG p t) => r i.val) l)) 50) * frc p t l r v *
            PWL.cL (fun i => shift (p i) (r i)) (shift t l) sig) *
          (wQ k (min (u + sc8 scQ a (frc p t m r v) + ls (hi (fun i : ↥(clG p t) => r i.val) m)) 50) * frc p t m r v *
            PWL.cL (fun i => shift (p i) (r i)) (shift t m) sig) =
          ((wQ k (min (u + sc8 scQ a (frc p t l r v) + ls (hi (fun i : ↥(clG p t) => r i.val) l)) 50) * frc p t l r v) *
          (wQ k (min (u + sc8 scQ a (frc p t m r v) + ls (hi (fun i : ↥(clG p t) => r i.val) m)) 50) * frc p t m r v)) *
          (PWL.cL (fun i => shift (p i) (r i)) (shift t l) sig * PWL.cL (fun i => shift (p i) (r i)) (shift t m) sig) := fun _ => by ring
      simp_rw [hre, umean_mul_left]
      have hlp := PWL.lastP_diff (fun i => shift (p i) (r i)) (shift_inj_leaf t hlm)
      unfold PWL.lastP at hlp
      rw [hlp, sA_shift_eq, sA_shift_eq]
    refine Eq.trans (umean_congr fun r => umean_congr fun v => h1 r v) ?_
    -- Move `umean Leaf` and `∑ m` outside `umean (I → Leaf)` and `umean (I → Wd)` and restrict `(r, v)` to `(clG, M)`
    have h2 : ∀ (r : I → Leaf),
        (umean (I → Wd) fun v => umean Leaf fun l => ∑ m ∈ univ.erase l,
          (wQ k (min (u + sc8 scQ a (frc p t l r v) + ls (hi (fun i : ↥(clG p t) => r i.val) l)) 50) * frc p t l r v) *
          (wQ k (min (u + sc8 scQ a (frc p t m r v) + ls (hi (fun i : ↥(clG p t) => r i.val) m)) 50) * frc p t m r v) *
          (PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) l) * PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) m))) =
        umean (↥M → Wd) fun vM => umean Leaf fun l => ∑ m ∈ univ.erase l,
          (wQ k (min (u + sc8 scQ a (frZ M l (fun i : ↥(clG p t) => r i.val) vM) + ls (hi (fun i : ↥(clG p t) => r i.val) l)) 50) *
            frZ M l (fun i : ↥(clG p t) => r i.val) vM) *
          (wQ k (min (u + sc8 scQ a (frZ M m (fun i : ↥(clG p t) => r i.val) vM) + ls (hi (fun i : ↥(clG p t) => r i.val) m)) 50) *
            frZ M m (fun i : ↥(clG p t) => r i.val) vM) *
          (PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) l) * PWL.r1 (hi (fun i : ↥(clG p t) => r i.val) m)) := fun r => by
      unfold frc
      rw [← umean_restrict_finset M (A := Wd), ← umean_restrict_finset (clG p t) (A := Wd)]
    simp_rw [h2]
    have hres := umean_restrict_finset (clG p t) (A := Leaf) fun rG =>
      umean (↥M → Wd) fun vM => umean Leaf fun l => ∑ m ∈ univ.erase l,
        (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
        (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM) *
        (PWL.r1 (hi rG l) * PWL.r1 (hi rG m))
    rw [hres]
    rw [umean_comm]; refine Eq.trans (umean_congr fun vM => umean_comm _) ?_
    rw [umean_comm]; refine umean_congr fun l => ?_
    rw [umean_comm]; simp_rw [umean_sum]
  -- Step 2: For each fixed `l : Leaf`, bound the `∑ m ∈ univ.erase l` sum by `V13U k s (min a 8) u / 2^165`!
  rw [hsig]
  have hl_bound : ∀ l : Leaf,
      (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
        let x := hi rG l; let z := hi rG m
        (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls x) 50) * frZ M l rG vM) *
        (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls z) 50) * frZ M m rG vM) *
        (PWL.r1 x * PWL.r1 z)) * 2 ^ 165 ≤
      (V13U k s (min a 8) u : ℚ) := fun l => by
    -- Partition by unordered hit pair `(x, z)` with `1 ≤ x ≤ z, x + z ≤ s`
    have hls_eq : ∀ n, ls n = ls (min n 8) := fun n => by
      unfold ls; by_cases h : n ≤ 8
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega)]
        rcases n with _|_|_|_|_|_|_|_|n <;> first | omega | rfl
    have hsplit : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
        (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
        (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM) *
        (PWL.r1 (hi rG l) * PWL.r1 (hi rG m)) =
        ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x),
          if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
            (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
            (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM) *
            (PWL.r1 x * PWL.r1 z)
          else 0 := fun m hm rG vM => by
      have hlm : l ≠ m := (mem_erase.mp hm).1.symm
      have hdisj : Disjoint (univ.filter fun i : ↥(clG p t) => rG i = l) (univ.filter fun i => rG i = m) :=
        disjoint_left.mpr fun i h1 h2 => hlm ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hsum_le : hi rG l + hi rG m ≤ s := by
        unfold hi
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_univ _).trans_eq (Fintype.card_coe _)
      by_cases h0 : hi rG l = 0 ∨ hi rG m = 0
      · rcases h0 with h | h
        · rw [h, r1_zero, zero_mul, mul_zero]; symm
          exact sum_eq_zero fun x hx => sum_eq_zero fun z hz => by
            simp only [mem_Icc] at hx hz; rw [if_neg (by omega)]
        · rw [h, r1_zero, mul_zero, mul_zero]; symm
          exact sum_eq_zero fun x hx => sum_eq_zero fun z hz => by
            simp only [mem_Icc] at hx hz; rw [if_neg (by omega)]
      · push_neg at h0
        set x0 := min (hi rG l) (hi rG m)
        set z0 := max (hi rG l) (hi rG m)
        rw [sum_eq_single_of_mem x0 (mem_Icc.mpr (by omega)) (fun x hx hne =>
          sum_eq_zero fun z hz => by
            simp only [mem_Icc] at hx hz
            rw [if_neg (by omega)])]
        rw [sum_eq_single_of_mem z0 (mem_Icc.mpr (by omega)) (fun z hz hne => by
            simp only [mem_Icc] at hz
            rw [if_neg (by omega)])]
        have hor : (hi rG l = x0 ∧ hi rG m = z0) ∨ (hi rG l = z0 ∧ hi rG m = x0) := by
          rcases le_total (hi rG l) (hi rG m) with h | h
          · left; exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
          · right; exact ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
        rw [if_pos hor]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, mul_comm (PWL.r1 x0) (PWL.r1 z0)]
    have hreord : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
        (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
        (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM) *
        (PWL.r1 (hi rG l) * PWL.r1 (hi rG m))) =
        ∑ x ∈ Icc 1 s, ∑ z ∈ Icc x (s - x), (PWL.r1 x * PWL.r1 z) *
          ∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
            if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
              (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
              (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
            else 0 := by
      have h1 := sum_congr rfl fun m hm => umean_congr fun rG => umean_congr fun vM => hsplit m hm rG vM
      rw [h1]
      simp_rw [umean_sum]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
      rw [← umean_mul_left]; refine umean_congr fun rG => ?_
      rw [← umean_mul_left]; refine umean_congr fun vM => ?_
      split_ifs <;> ring
    rw [hreord]
    -- Bound each `(x, z)` term by `(lu[x] * lu[z] * v13Term k s (min a 8) x z u) / 2^264`!
    have hxz_bound : ∀ x ∈ Icc 1 s, ∀ z ∈ Icc x (s - x),
        (PWL.r1 x * PWL.r1 z) *
          (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
            if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
              (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
              (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
            else 0) ≤
        ((nth 0 PWL.lu x * nth 0 PWL.lu z * v13Term k s (min a 8) x z u : ℕ) : ℚ) / 2 ^ 264 := fun x hx z hz => by
      simp only [mem_Icc] at hx hz
      have hlu_x := (PWL.num28 (by omega : x ≤ 28)).1
      have hlu_z := (PWL.num28 (by omega : z ≤ 28)).1
      have hr1_nn : ∀ n, 0 ≤ PWL.r1 n := fun n => (PWE.r12_01 n).1.1
      have hprod_r1 : PWL.r1 x * PWL.r1 z ≤ ((nth 0 PWL.lu x * nth 0 PWL.lu z : ℕ) : ℚ) / 2 ^ 192 := by
        have h := mul_le_mul hlu_x hlu_z (hr1_nn z) (div_nonneg (Nat.cast_nonneg _) (by positivity))
        rw [div_mul_div_comm, ← Nat.cast_mul, ← pow_add] at h
        exact h
      set v1 := min (u + ls (min x 8)) 50
      set v2 := min (u + ls (min z 8)) 50
      have hv1 : v1 ≤ 50 := min_le_right _ _
      have hv2 : v2 ≤ 50 := min_le_right _ _
      have hmin_add : ∀ n e, min (u + e + ls n) 50 = min (min (u + ls (min n 8)) 50 + e) 50 := fun n e => by
        rw [hls_eq n]; omega
      -- Show the inner sum is `≤ v13Term / 2^72`
      have hterm : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
          if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
            (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
            (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
          else 0) ≤
          (v13Term k s (min a 8) x z u : ℚ) / 2 ^ 72 := by
        have hts11 := ts28_pair_bound M l (Fintype.card_coe (clG p t)) hs hz.1 (by omega)
        rw [haM] at hts11
        unfold v13Term
        by_cases ha8 : min a 8 = 8
        · rw [if_pos ha8]
          have ha_ge8 : 8 ≤ a := by omega
          have hsc0 : ∀ f, sc8 scQ a f = 0 := fun f => by unfold sc8; rw [if_pos ha_ge8]
          have hpw : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
              (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
              else 0) =
              (wQ k v1 * wQ k v2) * (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                frZ M l rG vM * frZ M m rG vM else 0) := fun m _ rG vM => by
            split_ifs with h
            · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2, hsc0, hsc0, add_zero, hls_eq x, hls_eq z]; ring
              · rw [h1, h2, hsc0, hsc0, add_zero, hls_eq x, hls_eq z]; ring
            · ring
          rw [sum_congr rfl fun m hm => umean_congr fun rG => umean_congr fun vM => hpw m hm rG vM]
          simp_rw [umean_mul_left]; rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left hts11 (mul_nonneg (wQ_nn _ _) (wQ_nn _ _))).trans (le_of_eq ?_)
          rw [wQ_eq_sh10 k v1, wQ_eq_sh10 k v2]; push_cast; ring
        · rw [if_neg ha8]
          have ha_lt8 : a < 8 := by omega
          have hsc : ∀ f, sc8 scQ a f = scQ f := fun f => by unfold sc8; rw [if_neg (by omega)]
          -- Bound 1 (always valid for `a < 8`): trivial `m0` bound via `scQ ≤ 11` and `ts28_pair_bound`
          have hm0 : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
              if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
              else 0) ≤
              (((wN k (min (v1 + 11) 50) * 2 ^ 10) * (wN k (min (v2 + 11) 50) * 2 ^ 10) *
                tss PDW.MM.TS s x (z - x) (min s 8 - min a 8) : ℕ) : ℚ) / 2 ^ 72 := by
            have hpw : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
                (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                  (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                  (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                else 0) ≤
                (wQ k (min (v1 + 11) 50) * wQ k (min (v2 + 11) 50)) *
                (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                  frZ M l rG vM * frZ M m rG vM else 0) := fun m _ rG vM => by
              split_ifs with h
              · have hs1 := scQ_le11 (frZ M l rG vM); have hs2 := scQ_le11 (frZ M m rG vM)
                have hfn1 := frZ_nonneg M l rG vM; have hfn2 := frZ_nonneg M m rG vM
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2, hsc, hsc, hmin_add x, hmin_add z]
                  have hw1 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs1 v1))
                  have hw2 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs2 v2))
                  calc (wQ k (min (v1 + scQ (frZ M l rG vM)) 50) * frZ M l rG vM) *
                        (wQ k (min (v2 + scQ (frZ M m rG vM)) 50) * frZ M m rG vM)
                      = (wQ k (min (v1 + scQ (frZ M l rG vM)) 50) * wQ k (min (v2 + scQ (frZ M m rG vM)) 50)) *
                        (frZ M l rG vM * frZ M m rG vM) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hw1 hw2 (wQ_nn _ _) (wQ_nn _ _)) (mul_nonneg hfn1 hfn2)
                · rw [h1, h2, hsc, hsc, hmin_add z, hmin_add x]
                  have hw1 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs1 v2))
                  have hw2 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs2 v1))
                  calc (wQ k (min (v2 + scQ (frZ M l rG vM)) 50) * frZ M l rG vM) *
                        (wQ k (min (v1 + scQ (frZ M m rG vM)) 50) * frZ M m rG vM)
                      = (wQ k (min (v1 + scQ (frZ M m rG vM)) 50) * wQ k (min (v2 + scQ (frZ M l rG vM)) 50)) *
                        (frZ M l rG vM * frZ M m rG vM) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hw2 hw1 (wQ_nn _ _) (wQ_nn _ _)) (mul_nonneg hfn1 hfn2)
              · simp
            refine (sum_le_sum fun m hm => umean_mono fun rG => umean_mono fun vM => hpw m hm rG vM).trans ?_
            simp_rw [umean_mul_left]; rw [← mul_sum]
            refine (mul_le_mul_of_nonneg_left hts11 (mul_nonneg (wQ_nn _ _) (wQ_nn _ _))).trans (le_of_eq ?_)
            rw [wQ_eq_sh10 k (min (v1 + 11) 50), wQ_eq_sh10 k (min (v2 + 11) 50)]; push_cast; ring
          by_cases ha4 : min a 8 < 5
          · rw [if_pos ha4]
            have haM5 : M.card < 5 := by omega
            have hmin_eq : min a 8 = M.card := by omega
            have hbb_raw := ts_bb_bound M l haM5 hs (Fintype.card_coe (clG p t)) hz.1 (by omega)
            have hab_raw := ts_1b_b1_bounds M l haM5 hs (Fintype.card_coe (clG p t)) hz.1 (by omega)
            -- Bound 2 (`cbb`): both leaves use `wQ_le_alpha_beta`
            have hcbb : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
                if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                  (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                  (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                else 0) ≤
                ((alphaN k v1 * alphaN k v2 * ts64 TS_bb s x (z - x) (min a 8) : ℕ) : ℚ) / 2 ^ 72 := by
              have hpw : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
                  (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                    (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                    (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                  else 0) ≤
                  (((alphaN k v1 : ℚ) / 2 ^ 16) * ((alphaN k v2 : ℚ) / 2 ^ 16)) *
                  (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                    (frZ M l rG vM * betaQ (scQ (frZ M l rG vM))) * (frZ M m rG vM * betaQ (scQ (frZ M m rG vM)))
                  else 0) := fun m _ rG vM => by
                split_ifs with h
                · have hs1 := scQ_le11 (frZ M l rG vM); have hs2 := scQ_le11 (frZ M m rG vM)
                  have hfn1 := frZ_nonneg M l rG vM; have hfn2 := frZ_nonneg M m rG vM
                  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [h1, h2, hsc, hsc, hmin_add x, hmin_add z]
                    have hw1 := wQ_le_alpha_beta hk hv1 hs1
                    have hw2 := wQ_le_alpha_beta hk hv2 hs2
                    have hm1 := mul_le_mul_of_nonneg_right hw1 hfn1
                    have hm2 := mul_le_mul_of_nonneg_right hw2 hfn2
                    refine (mul_le_mul hm1 hm2 (mul_nonneg (wQ_nn _ _) hfn2)
                      (mul_nonneg (mul_nonneg (by positivity) (betaQ_nn _)) hfn1)).trans (le_of_eq (by ring))
                  · rw [h1, h2, hsc, hsc, hmin_add z, hmin_add x]
                    have hw1 := wQ_le_alpha_beta hk hv2 hs1
                    have hw2 := wQ_le_alpha_beta hk hv1 hs2
                    have hm1 := mul_le_mul_of_nonneg_right hw1 hfn1
                    have hm2 := mul_le_mul_of_nonneg_right hw2 hfn2
                    refine (mul_le_mul hm1 hm2 (mul_nonneg (wQ_nn _ _) hfn2)
                      (mul_nonneg (mul_nonneg (by positivity) (betaQ_nn _)) hfn1)).trans (le_of_eq (by ring))
                · simp
              refine (sum_le_sum fun m hm => umean_mono fun rG => umean_mono fun vM => hpw m hm rG vM).trans ?_
              simp_rw [umean_mul_left]; rw [← mul_sum, hmin_eq]
              refine (mul_le_mul_of_nonneg_left hbb_raw (by positivity)).trans (le_of_eq ?_)
              push_cast; ring
            -- Bound 3 (`c1b`): lower-hit leaf `x` uses `w1h`, higher-hit leaf `z` uses `alphaN(v2) * beta`
            have hc1b : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
                if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                  (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                  (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                else 0) ≤
                (((wN k (min (v1 + 11) 50) * 2 ^ 10) * alphaN k v2 * ts64 TS_1b s x (z - x) (min a 8) : ℕ) : ℚ) / 2 ^ 72 := by
              have hpw : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
                  (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                    (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                    (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                  else 0) ≤
                  (wQ k (min (v1 + 11) 50) * ((alphaN k v2 : ℚ) / 2 ^ 16)) *
                  (if hi rG l = x ∧ hi rG m = z then frZ M l rG vM * (frZ M m rG vM * betaQ (scQ (frZ M m rG vM)))
                   else if x < z ∧ hi rG l = z ∧ hi rG m = x then (frZ M l rG vM * betaQ (scQ (frZ M l rG vM))) * frZ M m rG vM
                   else 0) := fun m _ rG vM => by
                have hs1 := scQ_le11 (frZ M l rG vM); have hs2 := scQ_le11 (frZ M m rG vM)
                have hfn1 := frZ_nonneg M l rG vM; have hfn2 := frZ_nonneg M m rG vM
                by_cases h1 : hi rG l = x ∧ hi rG m = z
                · rw [if_pos (Or.inl h1), if_pos h1, h1.1, h1.2, hsc, hsc, hmin_add x, hmin_add z]
                  have hw1 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs1 v1))
                  have hw2 := wQ_le_alpha_beta hk hv2 hs2
                  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw1 hfn1) (mul_le_mul_of_nonneg_right hw2 hfn2)
                    (mul_nonneg (wQ_nn _ _) hfn2) (mul_nonneg (wQ_nn _ _) hfn1)).trans (le_of_eq (by ring))
                · by_cases h2 : hi rG l = z ∧ hi rG m = x
                  · have hlt : x < z := by omega
                    rw [if_pos (Or.inr h2), if_neg h1, if_pos ⟨hlt, h2⟩, h2.1, h2.2, hsc, hsc, hmin_add z, hmin_add x]
                    have hw1 := wQ_le_alpha_beta hk hv2 hs1
                    have hw2 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs2 v1))
                    refine (mul_le_mul (mul_le_mul_of_nonneg_right hw1 hfn1) (mul_le_mul_of_nonneg_right hw2 hfn2)
                      (mul_nonneg (wQ_nn _ _) hfn2) (mul_nonneg (mul_nonneg (by positivity) (betaQ_nn _)) hfn1)).trans (le_of_eq (by ring))
                  · rw [if_neg (by tauto), if_neg h1, if_neg (by tauto), mul_zero]
              refine (sum_le_sum fun m hm => umean_mono fun rG => umean_mono fun vM => hpw m hm rG vM).trans ?_
              simp_rw [umean_mul_left]; rw [← mul_sum, hmin_eq]
              refine (mul_le_mul_of_nonneg_left hab_raw.1 (mul_nonneg (wQ_nn _ _) (by positivity))).trans (le_of_eq ?_)
              rw [wQ_eq_sh10 k (min (v1 + 11) 50)]; push_cast; ring
            -- Bound 4 (`cb1`): lower-hit leaf `x` uses `alphaN(v1) * beta`, higher-hit leaf `z` uses `w2h`
            have hcb1 : (∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
                if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                  (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                  (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                else 0) ≤
                ((alphaN k v1 * (wN k (min (v2 + 11) 50) * 2 ^ 10) * ts64 TS_b1 s x (z - x) (min a 8) : ℕ) : ℚ) / 2 ^ 72 := by
              have hpw : ∀ m ∈ univ.erase l, ∀ (rG : ↥(clG p t) → Leaf) (vM : ↥M → Wd),
                  (if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
                    (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
                    (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
                  else 0) ≤
                  (((alphaN k v1 : ℚ) / 2 ^ 16) * wQ k (min (v2 + 11) 50)) *
                  (if hi rG l = x ∧ hi rG m = z then (frZ M l rG vM * betaQ (scQ (frZ M l rG vM))) * frZ M m rG vM
                   else if x < z ∧ hi rG l = z ∧ hi rG m = x then frZ M l rG vM * (frZ M m rG vM * betaQ (scQ (frZ M m rG vM)))
                   else 0) := fun m _ rG vM => by
                have hs1 := scQ_le11 (frZ M l rG vM); have hs2 := scQ_le11 (frZ M m rG vM)
                have hfn1 := frZ_nonneg M l rG vM; have hfn2 := frZ_nonneg M m rG vM
                by_cases h1 : hi rG l = x ∧ hi rG m = z
                · rw [if_pos (Or.inl h1), if_pos h1, h1.1, h1.2, hsc, hsc, hmin_add x, hmin_add z]
                  have hw1 := wQ_le_alpha_beta hk hv1 hs1
                  have hw2 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs2 v2))
                  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw1 hfn1) (mul_le_mul_of_nonneg_right hw2 hfn2)
                    (mul_nonneg (wQ_nn _ _) hfn2) (mul_nonneg (mul_nonneg (by positivity) (betaQ_nn _)) hfn1)).trans (le_of_eq (by ring))
                · by_cases h2 : hi rG l = z ∧ hi rG m = x
                  · have hlt : x < z := by omega
                    rw [if_pos (Or.inr h2), if_neg h1, if_pos ⟨hlt, h2⟩, h2.1, h2.2, hsc, hsc, hmin_add z, hmin_add x]
                    have hw1 := wQ_mono hk (min_le_right _ _) (min_le_right _ _) (min_le_min_right 50 (Nat.add_le_add_left hs1 v2))
                    have hw2 := wQ_le_alpha_beta hk hv1 hs2
                    refine (mul_le_mul (mul_le_mul_of_nonneg_right hw1 hfn1) (mul_le_mul_of_nonneg_right hw2 hfn2)
                      (mul_nonneg (wQ_nn _ _) hfn2) (mul_nonneg (wQ_nn _ _) hfn1)).trans (le_of_eq (by ring))
                  · rw [if_neg (by tauto), if_neg h1, if_neg (by tauto), mul_zero]
              refine (sum_le_sum fun m hm => umean_mono fun rG => umean_mono fun vM => hpw m hm rG vM).trans ?_
              simp_rw [umean_mul_left]; rw [← mul_sum, hmin_eq]
              refine (mul_le_mul_of_nonneg_left hab_raw.2 (mul_nonneg (by positivity) (wQ_nn _ _))).trans (le_of_eq ?_)
              rw [wQ_eq_sh10 k (min (v2 + 11) 50)]; push_cast; ring
            -- Combine all 4 bounds via `le_min`!
            have hmin4 : ∀ (X : ℚ) (a1 a2 a3 a4 : ℕ),
                X ≤ (a1 : ℚ) / 2 ^ 72 → X ≤ (a2 : ℚ) / 2 ^ 72 → X ≤ (a3 : ℚ) / 2 ^ 72 → X ≤ (a4 : ℚ) / 2 ^ 72 →
                X ≤ ((min (min a1 a2) (min a3 a4) : ℕ) : ℚ) / 2 ^ 72 := fun X a1 a2 a3 a4 h1 h2 h3 h4 => by
              simp only [Nat.cast_min]
              rw [le_div_iff₀ (by positivity)] at h1 h2 h3 h4 ⊢
              exact le_min (le_min h1 h2) (le_min h3 h4)
            exact hmin4 _ _ _ _ _ hm0 hcbb hc1b hcb1
          · rw [if_neg ha4]; exact hm0
      have hnn_inner : 0 ≤ ∑ m ∈ univ.erase l, umean (↥(clG p t) → Leaf) fun rG => umean (↥M → Wd) fun vM =>
          if (hi rG l = x ∧ hi rG m = z) ∨ (hi rG l = z ∧ hi rG m = x) then
            (wQ k (min (u + sc8 scQ a (frZ M l rG vM) + ls (hi rG l)) 50) * frZ M l rG vM) *
            (wQ k (min (u + sc8 scQ a (frZ M m rG vM) + ls (hi rG m)) 50) * frZ M m rG vM)
          else 0 :=
        sum_nonneg fun _ _ => umean_nonneg fun _ => umean_nonneg fun _ => by
          split_ifs; exact mul_nonneg (mul_nonneg (wQ_nn _ _) (frZ_nonneg _ _ _ _)) (mul_nonneg (wQ_nn _ _) (frZ_nonneg _ _ _ _)); exact le_rfl
      refine (mul_le_mul hprod_r1 hterm hnn_inner (div_nonneg (Nat.cast_nonneg _) (by positivity))).trans (le_of_eq ?_)
      rw [div_mul_div_comm, ← Nat.cast_mul, ← pow_add]
    refine (mul_le_mul_of_nonneg_right (sum_le_sum fun x hx => sum_le_sum fun z hz => hxz_bound x hx z hz) (by positivity)).trans ?_
    simp_rw [← sum_div, ← Nat.cast_sum]
    have hpow : (2 : ℚ) ^ 264 = 2 ^ 99 * 2 ^ 165 := by rw [← pow_add]
    rw [hpow, div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
    exact le_cdv (v13Raw k s (min a 8) u) 99
  rw [← umean_mul_right]
  exact (umean_mono hl_bound).trans (le_of_eq (umean_const Leaf _))

/-! ### Part 3: Middle rounds (`r = 2..12`, 11 rounds) in reverse score-prefix form -/

/-- Reverse-propagated expectation across `n` middle rounds (`r = 13-n..12`), followed by the Round-13 split `o13Leaf`. -/
noncomputable def o13Mid {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) :
    (n : ℕ) → (I → Owner) → Owner → Pth n → ℕ → ℚ
  | 0, p, t, _, u => o13Leaf k p t u
  | n + 1, p, t, l, u => umean (I → Leaf) fun r => umean (I → Wd) fun v =>
      frc p t l.1 r v ^ 2 *
        o13Mid k n (fun i => shift (p i) (r i)) (shift t l.1) l.2 (min (u + sc8 scQ (clA p t).card (frc p t l.1 r v)) 50)

theorem o13Mid_nn {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) :
    ∀ (n : ℕ) (p : I → Owner) (t : Owner) (l : Pth n) (u : ℕ), 0 ≤ o13Mid k n p t l u
  | 0, p, t, _, u => o13Leaf_nn k p t u
  | n + 1, p, t, l, u => umean_nonneg fun _ => umean_nonneg fun _ =>
      mul_nonneg (sq_nonneg _) (o13Mid_nn k n _ _ _ _)

def BdRevMid (I : Type) [Fintype I] [DecidableEq I] (k n : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → Owner) (t : Owner) (l : Pth n) (u : ℕ), u < 51 →
    o13Mid k n p t l u * 2 ^ 165 ≤
      (U (min (clA p t).card 8) ((clG p t).card - min (clA p t).card 8) ((clL p t).card - (clG p t).card) u : ℚ)

def stpRevMid (q : ℕ) (w U : ℕ → ℕ → ℕ → ℕ → ℕ) (c b h u : ℕ) : ℕ :=
  ∑ x ∈ range (c + b + 1), ∑ e ∈ range 12, w (c + b) c x e *
    ∑ j ∈ range (h + 1), ∑ k ∈ range (q - (c + b) - h + 1),
      bw h j * bw (q - (c + b) - h) k * U (min x 8) (x + j - min x 8) k (min (u + e) 50)

noncomputable def UMid (k q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, c, b, _, u => V13U k (c + b) c u
  | n + 1, c, b, h, u => cdv (stpRevMid q (kd 275 KB) (UMid k q n) c b h u) (3 * q + 24)

theorem stpRevMid_le {q M c b h u : ℕ} (hq : q ≤ 28) (hc : c ≤ 8) (hcbh : c + b + h ≤ q)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hU : ∀ c' b' h' u', c' ≤ 8 → c' + b' + h' ≤ q → u' < 51 → U c' b' h' u' ≤ M) :
    stpRevMid q (kd 275 KB) U c b h u ≤ (2 ^ (3 * q + 24) + 2 ^ (3 * q + 10)) * M := by
  set s := c + b
  set o := q - s - h
  have hso : s + h + o = q := by omega
  have hinner : ∀ x ≤ s, ∀ e < 12,
      ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
        bw h j * bw o k * U (min x 8) (x + j - min x 8) k (min (u + e) 50) ≤ 8 ^ h * 8 ^ o * M := fun x hx e _ => by
    have h1 : ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
        bw h j * bw o k * U (min x 8) (x + j - min x 8) k (min (u + e) 50) ≤
        ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), bw h j * bw o k * M := by
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
      rw [mem_range] at hj hk
      exact Nat.mul_le_mul_left _ (hU _ _ _ _ (min_le_right _ _) (by omega) (by omega))
    refine h1.trans (le_of_eq ?_)
    have h2 : ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), bw h j * bw o k * M =
        (∑ j ∈ range (h + 1), bw h j) * (∑ k ∈ range (o + 1), bw o k) * M := by
      rw [sum_mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_; rw [sum_mul]
    rw [h2, sum_bw, sum_bw]
  unfold stpRevMid
  have hsum : ∑ x ∈ range (s + 1), ∑ e ∈ range 12, kd 275 KB s c x e *
      ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
        bw h j * bw o k * U (min x 8) (x + j - min x 8) k (min (u + e) 50) ≤
      (∑ x ∈ range (s + 1), ∑ e ∈ range 12, kd 275 KB s c x e) * (8 ^ h * 8 ^ o * M) := by
    rw [sum_mul]; refine sum_le_sum fun x hx => ?_; rw [sum_mul]; refine sum_le_sum fun e he => ?_
    exact Nat.mul_le_mul_left _ (hinner x (Nat.lt_succ_iff.mp (mem_range.mp hx)) e (mem_range.mp he))
  have hms := okB.ms s c (by omega) (by omega) hc
  refine hsum.trans ((Nat.mul_le_mul_right _ hms).trans (le_of_eq ?_))
  have hpow : (2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)) * (8 ^ h * 8 ^ o) = 2 ^ (3 * q + 24) + 2 ^ (3 * q + 10) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, ← pow_mul, ← pow_add, add_mul, ← pow_add, ← pow_add,
        show 3 * s + 24 + (3 * h + 3 * o) = 3 * q + 24 by omega,
        show 3 * s + 10 + (3 * h + 3 * o) = 3 * q + 10 by omega]
  rw [← mul_assoc, hpow]

theorem UMid_le {k q : ℕ} (hk : k < 2) (hq : q ≤ 28) :
    ∀ n ≤ 11, ∀ c b h u, c ≤ 8 → c + b + h ≤ q → u < 51 → UMid k q n c b h u ≤ 2 ^ 164 + n * 2 ^ 151
  | 0, _, c, b, _, u, hc, hcbh, hu => by
    have hV := (V13_spec hk (s := c + b) (a := c) (by omega) (by omega)).2 u hu
    simpa [UMid] using hV
  | n + 1, hn, c, b, h, u, hc, hcbh, hu => by
    unfold UMid
    have hst := stpRevMid_le (u := u) hq hc hcbh (U := UMid k q n) (M := 2 ^ 164 + n * 2 ^ 151)
      (fun c' b' h' u' hc' hcb' hu' => UMid_le hk hq n (by omega) c' b' h' u' hc' hcb' hu')
    set sh := 3 * q + 24
    have hcdv : ∀ A B, A ≤ B → cdv A sh ≤ cdv B sh := fun A B hAB => Nat.div_le_div_right (by omega)
    refine (hcdv _ _ hst).trans ?_
    unfold cdv
    have hdiv_le : (2 ^ (3 * q + 24) + 2 ^ (3 * q + 10)) * (2 ^ 164 + n * 2 ^ 151) + (2 ^ (3 * q + 24) - 1) <
        (2 ^ 164 + (n + 1) * 2 ^ 151 + 1) * 2 ^ (3 * q + 24) := by
      have h14 : 2 ^ (3 * q + 24) = 2 ^ 14 * 2 ^ (3 * q + 10) := by rw [← pow_add]; congr 1; omega
      have hpos : 0 < 2 ^ (3 * q + 10) := by positivity
      have hle : (2 ^ 164 + n * 2 ^ 151) < 2 ^ 14 * 2 ^ 151 := by
        have : n ≤ 10 := by omega
        calc 2 ^ 164 + n * 2 ^ 151 ≤ 2 ^ 164 + 10 * 2 ^ 151 := by gcongr
          _ < 2 ^ 14 * 2 ^ 151 := by norm_num
      have hmul := Nat.mul_lt_mul_of_pos_right hle hpos
      have hsub : 2 ^ 14 * 2 ^ (3 * q + 10) - 1 < 2 ^ 14 * 2 ^ (3 * q + 10) := Nat.sub_lt (by positivity) (by norm_num)
      rw [h14]; nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hdiv_le)

theorem stepRevMid_ok {I : Type} [Fintype I] [DecidableEq I] {k q n : ℕ} {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hI : Fintype.card I = q) (hq : q ≤ 28) (hU : BdRevMid I k n U) :
    BdRevMid I k (n + 1) (fun c b h u => cdv (stpRevMid q (kd 275 KB) U c b h u) (3 * q + 24)) := by
  intro p t l u hu
  set a := (clA p t).card with ha
  set s := (clG p t).card with hs
  set uL := (clL p t).card with huL
  have has : a ≤ s := card_le_card (clA_sub p t)
  have hsu : s ≤ uL := card_le_card (clG_sub p t)
  have huq : uL ≤ q := hI ▸ card_le_univ _
  refine le_trans ?_ (le_cdv _ _)
  unfold o13Mid
  rw [← umean_mul_right]
  have key : ∀ (r : I → Leaf) (v : I → Wd),
      frc p t l.1 r v ^ 2 *
        o13Mid k n (fun i => shift (p i) (r i)) (shift t l.1) l.2 (min (u + sc8 scQ a (frc p t l.1 r v)) 50) * 2 ^ 165 ≤
      (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 (fun i => r i.val) (fun i => v i.val.val) ^ 2) *
        (U (min (univ.filter fun i : clG p t => r i.val = l.1).card 8)
           ((univ.filter fun i : clG p t => r i.val = l.1).card + ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l.1).card -
              min (univ.filter fun i : clG p t => r i.val = l.1).card 8)
           (univ.filter fun i => i ∉ clL p t ∧ r i = l.1).card
           (min (u + sc8 scQ (ownM p t).card (frZ (ownM p t) l.1 (fun i => r i.val) fun i => v i.val.val)) 50) : ℕ) := by
    intro r v
    rw [card_ownM, ← ha]
    change frc p t l.1 r v ^ 2 * _ * _ ≤ (if 8 ≤ a then 1 else frc p t l.1 r v ^ 2) * _
    obtain ⟨n1, n2, n3⟩ := next_state p t l.1 r
    have h1 := hU (fun i => shift (p i) (r i)) (shift t l.1) l.2 (min (u + sc8 scQ a (frc p t l.1 r v)) 50) (by omega)
    rw [n1, n2, n3, Nat.add_sub_cancel_left] at h1
    rw [mul_assoc]
    have hf1 : frc p t l.1 r v ^ 2 ≤ 1 := frZ_pow_le_one _ _ _ _
    exact mul_le_mul (by split_ifs; exacts [hf1, le_rfl]) h1
      (mul_nonneg (o13Mid_nn k n _ _ _ _) (by positivity))
      (by split_ifs; exacts [zero_le_one, sq_nonneg _])
  simp_rw [← umean_mul_right]
  refine (umean_mono fun r => umean_mono fun v => key r v).trans ?_
  rw [round_law p t l.1 (h := uL - s) (o := q - uL) rfl (by rw [hI]) fun r v j k' =>
    (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 r v ^ 2) *
      (U (min (univ.filter fun i => r i = l.1).card 8)
         ((univ.filter fun i => r i = l.1).card + j - min (univ.filter fun i => r i = l.1).card 8) k'
         (min (u + sc8 scQ (ownM p t).card (frZ (ownM p t) l.1 r v)) 50) : ℕ)]
  let Ψ : ℕ → ℕ → ℚ := fun x e => ∑ j ∈ range (uL - s + 1), ∑ k' ∈ range (q - uL + 1),
    (bw (uL - s) j : ℚ) / 8 ^ (uL - s) * ((bw (q - uL) k' : ℚ) / 8 ^ (q - uL)) *
      (U (min x 8) (x + j - min x 8) k' (min (u + e) 50) : ℕ)
  have hmix := mix (Ω := (clG p t → Leaf) × (ownM p t → Wd))
    (g := fun ω => if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 ω.1 ω.2 ^ 2)
    (X := fun ω => (univ.filter fun i => ω.1 i = l.1).card)
    (Y := fun ω => sc8 scQ (ownM p t).card (frZ (ownM p t) l.1 ω.1 ω.2)) (s := s) (D := 11)
    (fun ω => (card_le_univ _).trans_eq (Fintype.card_coe _))
    (W := fun x e => (kd 275 KB s (min a 8) x e : ℚ) / 2 ^ (3 * s + 24))
    (Ψ := Ψ) (fun x e => sum_nonneg fun j _ => sum_nonneg fun k' _ => by positivity)
    (fun x hx e => by
      rw [le_div_iff₀ (by positivity), umean_prod]
      have := law8 (okB.law.mono hq) (fun s' x' hs' => okB.r8 s' x' (hs'.trans hq))
        (ownM p t) l.1 e (Fintype.card_coe _) (hsu.trans huq) hx
      rwa [card_ownM] at this ⊢)
    (fun x hx e he => by
      have h0 : kd 275 KB s (min a 8) x e = 0 :=
        okB.top s _ x e ((hsu.trans huq).trans hq) ((min_le_left a 8).trans has) (min_le_right a 8) hx he
      simp [h0])
  rw [umean_prod] at hmix
  refine le_trans (le_of_eq ?_) (hmix.trans (le_of_eq ?_))
  · refine umean_congr fun r => umean_congr fun v => ?_
    simp only [Ψ, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k' _ => by ring
  · have e1 : min a 8 + (s - min a 8) = s := by omega
    have e2 : q - s - (uL - s) = q - uL := by omega
    unfold stpRevMid
    rw [e1, e2]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    simp only [Ψ, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k' _ => ?_
    have e3 : (2 : ℚ) ^ (3 * q + 24) = 2 ^ (3 * s + 24) * 8 ^ (uL - s) * 8 ^ (q - uL) := by
      rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [e3]; field_simp

theorem roundsRevMid_ok {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ}
    (hk : k < 2) (hI : Fintype.card I = q) (hq : q ≤ 28) :
    ∀ n, BdRevMid I k n (UMid k q n)
  | 0 => fun p t _ u hu => by
    have hcb : (clG p t).card ≤ 28 := by
      have : (clG p t).card ≤ q := hI ▸ card_le_univ _
      omega
    have has : (clA p t).card ≤ (clG p t).card := card_le_card (clA_sub p t)
    have h1 := o13Leaf_bound hk hu p t hcb
    unfold UMid
    rwa [show min (clA p t).card 8 + ((clG p t).card - min (clA p t).card 8) = (clG p t).card by omega]
  | n + 1 => stepRevMid_ok hI hq (roundsRevMid_ok hk hI hq n)

theorem pad11Fun_shift (f : ℕ → ℕ) {m e : ℕ} (hm : m < 51) (he : e < 12) :
    pad11Fun f (11 + m - e) = f (min (50 - m + e) 50) := by
  unfold pad11Fun
  split_ifs with h
  · congr 1; omega
  · congr 1; omega

theorem pad15Fun_shift (f : ℕ → ℕ) {u d : ℕ} (hu : u < 51) (hd : d < 16) :
    pad15Fun f (u + d) = f (min (u + d) 50) := by
  unfold pad15Fun
  split_ifs with h
  · congr 1; omega
  · congr 1; omega

theorem pack_conv (W m n : ℕ) (f g : ℕ → ℕ) :
    pack W m f * pack W n g =
      pack W (m + n) (fun r => ∑ j ∈ range m, if j ≤ r ∧ r - j < n then f j * g (r - j) else 0) := by
  unfold pack
  rw [sum_mul]
  have h1 : ∑ i ∈ range m, f i * (2 ^ W) ^ i * ∑ k ∈ range n, g k * (2 ^ W) ^ k =
      ∑ i ∈ range m, ∑ k ∈ range n, f i * g k * (2 ^ W) ^ (i + k) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  rw [h1]
  have h2 : ∀ i ∈ range m, (∑ k ∈ range n, f i * g k * (2 ^ W) ^ (i + k)) =
      ∑ r ∈ range (m + n), (if i ≤ r ∧ r - i < n then f i * g (r - i) else 0) * (2 ^ W) ^ r := fun i hi => by
    have hi' : i < m := mem_range.mp hi
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    refine Finset.sum_bij (fun k _ => i + k)
      (fun k hk => mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hk; omega), by have := mem_range.mp hk; omega⟩)
      (fun a _ b _ hab => by omega)
      (fun r hr => ⟨r - i, mem_range.mpr (mem_filter.mp hr).2.2, by have := (mem_filter.mp hr).2.1; omega⟩)
      (fun k _ => by simp only [Nat.add_sub_cancel_left])
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun r _ => (sum_mul _ _ _).symm

theorem rdRevMid_step {q c b h : ℕ} (hq : q ≤ 28) (hc : c ≤ 8) (hcbh : c + b + h ≤ q)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hU : ∀ c' b' h' u', c' ≤ 8 → c' + b' + h' ≤ q → u' < 51 → U c' b' h' u' < 2 ^ 165) :
    rdRevMid 275 q (2 ^ 275 - 1) (2 ^ (51 * 275) - 1) (ones 275 11)
      (ones 275 51 * (2 ^ (3 * q + 24) - 1)) (ones 275 51 * (2 ^ (275 - (3 * q + 24)) - 1))
      (∑ x ∈ range (c + b + 1), pack 275 12 (kd 275 KB (c + b) c x) *
        ∑ j ∈ range (h + 1), bw h j *
          LL (fun c' b' h' => pack 275 62 (pad11Fun (U c' b' h'))) (q - (c + b) - h) (min x 8) (x + j - min x 8)) =
    pack 275 62 (pad11Fun (fun u => cdv (stpRevMid q (kd 275 KB) U c b h u) (3 * q + 24))) := by
  set s := c + b
  set o := q - s - h
  have hsh_le : 3 * q + 24 ≤ 275 := by omega
  have hM : (2 ^ (3 * q + 24) + 2 ^ (3 * q + 10)) * 2 ^ 165 + (2 ^ (3 * q + 24) - 1) < 2 ^ 275 := by
    have h1 : 3 * q + 24 ≤ 108 := by omega
    have h2 : 2 ^ (3 * q + 24) ≤ 2 ^ 108 := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 2 ^ (3 * q + 10) ≤ 2 ^ 94 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 ^ (3 * q + 24) + 2 ^ (3 * q + 10)) * 2 ^ 165 ≤ (2 ^ 108 + 2 ^ 94) * 2 ^ 165 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add h2 h3)
    have h5 : (2 ^ 108 + 2 ^ 94) * 2 ^ 165 + 2 ^ 108 < 2 ^ 275 := by
      have h94 : 2 ^ 94 ≤ 2 ^ 108 := Nat.pow_le_pow_right (by omega) (by omega)
      have h108 : 2 ^ 108 ≤ 2 ^ 108 * 2 ^ 165 := Nat.le_mul_of_pos_right _ (by positivity)
      calc (2 ^ 108 + 2 ^ 94) * 2 ^ 165 + 2 ^ 108
          ≤ (2 ^ 108 + 2 ^ 108) * 2 ^ 165 + 2 ^ 108 * 2 ^ 165 := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left h94 _)) h108
        _ = 3 * (2 ^ 108 * 2 ^ 165) := by ring
        _ < 2 ^ 2 * (2 ^ 108 * 2 ^ 165) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = 2 ^ 275 := by rw [← pow_add, ← pow_add]
    exact lt_of_le_of_lt (Nat.add_le_add h4 ((Nat.sub_le _ _).trans h2)) h5
  -- Express the raw sum as `pack 275 74 G`
  let G : ℕ → ℕ := fun r =>
    ∑ x ∈ range (s + 1), ∑ e ∈ range 12,
      if e ≤ r ∧ r - e < 62 then
        kd 275 KB s c x e * ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
          bw h j * bw o k * pad11Fun (U (min x 8) (x + j - min x 8) k) (r - e)
      else 0
  have hG_eq : (∑ x ∈ range (s + 1), pack 275 12 (kd 275 KB s c x) *
      ∑ j ∈ range (h + 1), bw h j *
        LL (fun c' b' h' => pack 275 62 (pad11Fun (U c' b' h'))) o (min x 8) (x + j - min x 8)) =
      pack 275 74 G := by
    have hLL : ∀ x j, ∑ k ∈ range (o + 1), bw o k * pack 275 62 (pad11Fun (U (min x 8) (x + j - min x 8) k)) =
        pack 275 62 (fun m => ∑ k ∈ range (o + 1), bw o k * pad11Fun (U (min x 8) (x + j - min x 8) k) m) := fun x j => by
      unfold pack; simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_; rw [sum_mul]; refine sum_congr rfl fun k _ => by ring
    have hJ : ∀ x, (∑ j ∈ range (h + 1), bw h j *
        LL (fun c' b' h' => pack 275 62 (pad11Fun (U c' b' h'))) o (min x 8) (x + j - min x 8)) =
        pack 275 62 (fun m => ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
          bw h j * bw o k * pad11Fun (U (min x 8) (x + j - min x 8) k) m) := fun x => by
      unfold LL; simp_rw [hLL]; unfold pack; simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_; rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc]; refine congrArg (· * (2 ^ 275) ^ m) ?_
      rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    refine (sum_congr rfl fun x _ => by rw [hJ, pack_conv]).trans (pack_sumF 275 74 _ _)
  have hG_lt : ∀ r < 74, G r < 2 ^ 275 := fun r _ => by
    have hpad_le : ∀ x ≤ s, ∀ j ≤ h, ∀ k ≤ o, ∀ m, pad11Fun (U (min x 8) (x + j - min x 8) k) m ≤ 2 ^ 165 := fun x hx j hj k hk m => by
      unfold pad11Fun; split_ifs
      · exact (hU _ _ _ _ (min_le_right _ _) (by clear hM; omega) (by clear hM; omega)).le
      · exact (hU _ _ _ _ (min_le_right _ _) (by clear hM; omega) (by clear hM; omega)).le
    have h1 : G r ≤ ∑ x ∈ range (s + 1), ∑ e ∈ range 12, kd 275 KB s c x e * (8 ^ h * 8 ^ o * 2 ^ 165) := by
      refine sum_le_sum fun x hx => sum_le_sum fun e _ => ?_
      split_ifs
      · refine Nat.mul_le_mul_left _ ?_
        have h2 : ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1),
            bw h j * bw o k * pad11Fun (U (min x 8) (x + j - min x 8) k) (r - e) ≤
            ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), bw h j * bw o k * 2 ^ 165 := by
          refine sum_le_sum fun j hj => sum_le_sum fun k hk => Nat.mul_le_mul_left _
            (hpad_le x (Nat.lt_succ_iff.mp (mem_range.mp hx)) j (Nat.lt_succ_iff.mp (mem_range.mp hj)) k (Nat.lt_succ_iff.mp (mem_range.mp hk)) _)
        refine h2.trans (le_of_eq ?_)
        have h3 : ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), bw h j * bw o k * 2 ^ 165 =
            (∑ j ∈ range (h + 1), bw h j) * (∑ k ∈ range (o + 1), bw o k) * 2 ^ 165 := by
          rw [sum_mul_sum, sum_mul]; refine sum_congr rfl fun j _ => ?_; rw [sum_mul]
        rw [h3, sum_bw, sum_bw]
      · exact Nat.zero_le _
    have h2 : ∑ x ∈ range (s + 1), ∑ e ∈ range 12, kd 275 KB s c x e * (8 ^ h * 8 ^ o * 2 ^ 165) =
        (∑ x ∈ range (s + 1), ∑ e ∈ range 12, kd 275 KB s c x e) * (8 ^ h * 8 ^ o * 2 ^ 165) := by
      rw [sum_mul]; refine sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    have hms := okB.ms s c (by clear hM; omega) (by clear hM; omega) hc
    have hpow : (2 ^ (3 * s + 24) + 2 ^ (3 * s + 10)) * (8 ^ h * 8 ^ o) = 2 ^ (3 * q + 24) + 2 ^ (3 * q + 10) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, ← pow_mul, ← pow_add, add_mul, ← pow_add, ← pow_add,
          show 3 * s + 24 + (3 * h + 3 * o) = 3 * q + 24 by clear hM; omega,
          show 3 * s + 10 + (3 * h + 3 * o) = 3 * q + 10 by clear hM; omega]
    have h3 : G r ≤ (2 ^ (3 * q + 24) + 2 ^ (3 * q + 10)) * 2 ^ 165 := by
      calc G r ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := Nat.mul_le_mul_right _ hms
        _ = _ := by rw [← mul_assoc, hpow]
    exact lt_of_le_of_lt h3 (Nat.lt_of_add_right_lt hM)
  have hG_mid : ∀ m < 51, G (11 + m) = stpRevMid q (kd 275 KB) U c b h (50 - m) := fun m hm => by
    unfold G stpRevMid
    refine sum_congr rfl fun x _ => sum_congr rfl fun e he => ?_
    have he' : e < 12 := mem_range.mp he
    rw [if_pos (by clear hM; omega)]
    refine congrArg (kd 275 KB s c x e * ·) ?_
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [pad11Fun_shift _ hm he']
  have hst_lt : ∀ m < 51, stpRevMid q (kd 275 KB) U c b h (50 - m) + (2 ^ (3 * q + 24) - 1) < 2 ^ 275 := fun m hm => by
    have hst := stpRevMid_le hq hc hcbh (u := 50 - m) (U := U) (M := 2 ^ 165)
      (fun c' b' h' u' hc' hcb' hu' => (hU c' b' h' u' hc' hcb' hu').le)
    exact lt_of_le_of_lt (Nat.add_le_add_right hst _) hM
  rw [hG_eq]
  unfold rdRevMid
  rw [force_eq, force_eq, nat_shr, nat_land, show Nat.mul 11 275 = 275 * 11 by decide, pow_mul,
      show (74 : ℕ) = 11 + 63 by rfl, pack_div (a := 11) 63 (fun i hi => hG_lt i (by clear hM; omega)),
      show 51 * 275 = 275 * 51 by ring, pow_mul,
      show (63 : ℕ) = 51 + 12 by rfl, pack_mod (a := 51) 12 (fun i hi => hG_lt (11 + i) (by clear hM; omega))]
  set F := fun u => cdv (stpRevMid q (kd 275 KB) U c b h u) (3 * q + 24)
  have hpk : pack 275 51 (fun i => G (11 + i)) = pack 275 51 (fun m => stpRevMid q (kd 275 KB) U c b h (50 - m)) :=
    pack_congr fun m hm => hG_mid m hm
  rw [hpk, show Nat.add (Nat.mul 3 q) 24 = 3 * q + 24 by rw [Nat.add_eq, Nat.mul_eq]]
  dsimp only
  rw [pack_ceil_51 (by omega) hsh_le hst_lt]
  have hcdv_lt : ∀ u < 51, F u < 2 ^ 275 := fun u hu => by
    have h1 := hst_lt (50 - u) (by clear hM; omega)
    rw [show 50 - (50 - u) = u by clear hM; omega] at h1
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
  have h50 : pack 275 51 (fun m => cdv (stpRevMid q (kd 275 KB) U c b h (50 - m)) (3 * q + 24)) = pkD 275 51 F :=
    pack_congr fun m _ => rfl
  rw [h50]
  exact pad11_dn_eq (by omega) hcdv_lt

theorem o13Init_rep {k q : ℕ} (hk : k < 2) (hq : q ≤ 28) :
    Rep q (o13Init (if k = 0 then V13_0 else V13_1) q)
      (fun c b h => pack 275 62 (pad11Fun (UMid k q 0 c b h))) := by
  intro c hc hcq
  unfold o13Init
  rw [nth_rl _ _ (by omega)]
  refine rl_congr rfl fun b hb => rl_congr rfl fun h _ => ?_
  simp only [Nat.sub_eq, Nat.succ_eq_add_one] at hb
  have hcb : c + b ≤ 28 := by omega
  have hV := V13_spec hk hcb (a := c) (by omega)
  rw [Nat.add_eq, hV.1]
  exact pad11_dn_eq (by omega) (fun u hu => lt_of_le_of_lt (hV.2 u hu) (Nat.pow_lt_pow_right (by omega) (by omega)))

/-! ### Part 4: Width conversion (`cvRev`) and 16-leaf Rounds 1 & 0 -/

theorem mapF_const {α γ : Type} {F : α → (γ → ℕ) → ℕ} {c : ℕ}
    (hF : ∀ a k, (∀ y, k y = c) → F a k = c) :
    ∀ (l : List α) (k : List γ → ℕ), (∀ r, k r = c) → P512.mapF F l k = c
  | [], k, hk => hk []
  | a :: t, k, hk => hF a _ fun y => mapF_const hF t _ fun r => hk (y :: r)

theorem rnd_len_eq {q : ℕ} (rd : ℕ → ℕ) {K V : List (List (List ℕ))} {k X : ℕ → ℕ → ℕ → ℕ}
    (hK : Shape q K k) (hV : Rep q V X) :
    ∃ V', V'.length = 9 ∧ Rep q V' (nx q rd k X) ∧ ∀ k1, P512.rnd q (P512.binL q) rd K V k1 = k1 V' := by
  obtain ⟨V', hR, hE⟩ := rnd_eq rd hK hV
  refine ⟨V', ?_, hR, hE⟩
  have h1 := (hE List.length).symm
  rw [h1]
  unfold P512.rnd
  rw [force3_eq]
  refine mapF_const (c := 9) (fun s k1 hk1 => mapF_const (fun h k2 hk2 => ?_) _ k1 hk1) _ _ fun W => ?_
  · unfold P512.cell; rw [force1_eq, force1_eq]; exact hk2 _
  · rw [force3_eq, mp_eq, List.length_map, List.length_range]

theorem iterMid_eq_len {k q : ℕ} (hk : k < 2) (hq8 : 8 ≤ q) (hq : q ≤ 28) :
    ∀ n j, j + n ≤ 11 → ∀ V,
      V.length = 9 → Rep q V (fun c b h => pack 275 62 (pad11Fun (UMid k q j c b h))) →
      ∃ V', V'.length = 9 ∧ Rep q V' (fun c b h => pack 275 62 (pad11Fun (UMid k q (j + n) c b h))) ∧
        ∀ cont, iterMid q (P512.binL q)
          (rdRevMid 275 q (2 ^ 275 - 1) (2 ^ (51 * 275) - 1) (ones 275 11)
            (ones 275 51 * (2 ^ (3 * q + 24) - 1)) (ones 275 51 * (2 ^ (275 - (3 * q + 24)) - 1)))
          KB n V cont = cont V'
  | 0, j, _, V, hlen, hV => ⟨V, hlen, hV, fun _ => rfl⟩
  | n + 1, j, hjn, V, _, hV => by
    set rd := rdRevMid 275 q (2 ^ 275 - 1) (2 ^ (51 * 275) - 1) (ones 275 11)
      (ones 275 51 * (2 ^ (3 * q + 24) - 1)) (ones 275 51 * (2 ^ (275 - (3 * q + 24)) - 1))
    obtain ⟨V1, hlen1, hV1, hr1⟩ := rnd_len_eq rd (sh_mono okB.sh hq) hV
    have hV1' : Rep q V1 (fun c b h => pack 275 62 (pad11Fun (UMid k q (j + 1) c b h))) := fun c hc hcq => by
      rw [hV1 c hc hcq]
      refine rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
      dsimp only
      have hUeq : UMid k q (j + 1) c b h = fun u => cdv (stpRevMid q (kd 275 KB) (UMid k q j) c b h u) (3 * q + 24) := rfl
      rw [hUeq]; unfold nx
      exact rdRevMid_step hq hc (by omega) (fun c' b' h' u' hc' hcb' hu' =>
        lt_of_le_of_lt (UMid_le hk hq j (by omega) c' b' h' u' hc' hcb' hu') (by
          have : j ≤ 10 := by omega
          calc 2 ^ 164 + j * 2 ^ 151 ≤ 2 ^ 164 + 10 * 2 ^ 151 := by gcongr
            _ < 2 ^ 165 := by norm_num))
    obtain ⟨V2, hlen2, hV2, hr2⟩ := iterMid_eq_len hk hq8 hq n (j + 1) (by omega) V1 hlen1 hV1'
    refine ⟨V2, hlen2, by rwa [show j + 1 + n = j + (n + 1) by omega] at hV2, fun cont => ?_⟩
    change P512.rnd q (P512.binL q) rd mB.K V (fun V' => iterMid q (P512.binL q) rd KB n V' cont) = _
    rw [hr1, hr2]

theorem nth_eq_getElem {α : Type} (d : α) (l : List α) {i : ℕ} (hi : i < l.length) :
    nth d l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ m => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem list_eq_rl {α : Type} (d : α) (l : List α) (n : ℕ) (f : ℕ → α)
    (hlen : l.length = n) (h : ∀ i < n, nth d l i = f i) : l = rl n f := by
  refine List.ext_getElem (by rw [hlen, rl, List.length_map, List.length_range]) fun i h1 h2 => ?_
  have hi : i < n := by omega
  rw [← nth_eq_getElem d l h1, h i hi]
  simp [rl]

theorem pow164_add_lt {n : ℕ} (hn : n ≤ 11) : 2 ^ 164 + n * 2 ^ 151 < 2 ^ 165 := by
  have h1 : n * 2 ^ 151 < 2 ^ 13 * 2 ^ 151 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h2 : 2 ^ 13 * 2 ^ 151 = 2 ^ 164 := by rw [← pow_add]
  have h3 : 2 ^ 164 + 2 ^ 164 = 2 ^ 165 := by rw [← two_mul, ← pow_succ']
  omega

theorem cvRev_cell (f : ℕ → ℕ) (hlt : ∀ u < 51, f u < 2 ^ 165) :
    pad15_up 313 (ones 313 15) (P512E.conv 313 275 (2 ^ 275 - 1) 51
      (Nat.shiftRight (pack 275 62 (pad11Fun f)) (Nat.mul 11 275))) =
    pack 313 66 (pad15Fun f) := by
  have hp275 : 2 ^ 165 < 2 ^ 275 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hp313 : 2 ^ 165 < 2 ^ 313 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hf275 : ∀ j < 62, pad11Fun f j < 2 ^ 275 := fun j _ => by
    unfold pad11Fun; split_ifs
    · exact lt_trans (hlt 50 (by omega)) hp275
    · exact lt_trans (hlt (61 - j) (by omega)) hp275
  have h11 : Nat.mul 11 275 = 275 * 11 := by rw [Nat.mul_eq, Nat.mul_comm]
  rw [nat_shr, h11, pow_mul, show (62 : ℕ) = 11 + 51 by rfl,
      pack_div (a := 11) 51 (fun i hi => hf275 i (by omega))]
  have h51 : pack 275 51 (fun m => pad11Fun f (11 + m)) = pack 275 51 (fun m => f (50 - m)) :=
    pack_congr fun m hm => by unfold pad11Fun; rw [if_neg (by omega)]; exact congrArg f (by omega)
  rw [h51, conv_eq (fun m hm => lt_trans (hlt (50 - m) (by omega)) hp275)]
  have hrev : pkD 313 51 (fun m => f (50 - m)) = pack 313 51 f :=
    pack_congr fun j hj => congrArg f (by omega)
  rw [hrev]
  exact pad15_up_eq (by omega) (fun u hu => lt_trans (hlt u hu) hp313)

theorem mp3_rl {α β : Type} (f : α → β) (q : ℕ) (g : ℕ → ℕ → ℕ → α) :
    mp (mp (mp f)) (rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => g c b h) =
    rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => f (g c b h) := by
  rw [mp_eq]
  simp only [rl, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, mp_eq, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, mp_eq, List.map_map]
  rfl

theorem cvRev_eq {q : ℕ} (hq8 : 8 ≤ q) {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hlt165 : ∀ c b h u, c ≤ 8 → c + b + h ≤ q → u < 51 → U c b h u < 2 ^ 165)
    {V : List (List (List ℕ))} (hlen : V.length = 9)
    (hV : Rep q V (fun c b h => pack 275 62 (pad11Fun (U c b h)))) :
    RepE q (cvRev (2 ^ 275 - 1) (ones 313 15) V)
      (fun c b h => pack 313 66 (pad15Fun (U c b h))) := by
  have hVeq : V = rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1)
      (fun h => pack 275 62 (pad11Fun (U c b h))) := by
    refine list_eq_rl [] V (min q 8 + 1) _ (by omega) fun c hc => ?_
    exact hV c (by omega) (by omega)
  unfold RepE cvRev
  rw [hVeq, mp3_rl]
  refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
  exact cvRev_cell (U c b h) (fun u hu => hlt165 c b h u (by omega) (by omega) hu)

/-! ### Reverse 16-leaf step (Rounds 1 and 0) -/

def entRev16 (t s h o : ℕ) (w : ℕ → ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16,
    w x e d * TT2 t h o (fun j k => U x j k (min (u + d) 50)) 0 e

/-- Reverse-score 16-leaf round bound (mirrors `P512E.round16` + `P512E.step16`). -/
theorem stepRev16 {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (mo : ℕ) (l : L16) {t : ℕ} (ht : (Ex mo l).card = t) (ht' : t ≤ 15)
    {G L : Finset I} (hGL : G ⊆ L) {s h o q : ℕ}
    (hG : G.card = s) (hL : (L \ G).card = h) (ho : (Lᶜ).card = o) (hq : s + h + o = q)
    (f : (G → L16) → Λ → ℚ) (hf : ∀ r z, 0 ≤ f r z)
    (Y : (G → L16) → Λ → ℕ)
    (V : (I → L16) → ℕ → ℚ) (hV : ∀ r u, 0 ≤ V r u)
    {w : ℕ → ℕ → ℕ → ℕ}
    (hw : ∀ x e, x + e ≤ s → ∀ d,
      umean (G → L16) (fun r => umean Λ fun z =>
        if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ Y r z = d then f r z else 0) * (16 ^ s * 2 ^ 32) ≤ w x e d)
    (hD : ∀ x e, x + e ≤ s → ∀ d, 15 < d → w x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hU : ∀ r, ∀ u < 51, V r u * 2 ^ 165 ≤
      U (hs G {l} r) (hs (L \ G) {l} r) (hs G (Ex mo l) r + hs (L \ G) (Ex mo l) r + hs Lᶜ ({l} ∪ Ex mo l) r) u)
    (u : ℕ) :
    umean (I → L16) (fun r => umean Λ fun z => f (fun i => r i.val) z * V r (min (u + Y (fun i => r i.val) z) 50)) * 2 ^ 165 ≤
      cdv (entRev16 t s h o w U u) (4 * q + 32) := by
  have pE : (0 : ℚ) < 2 ^ 165 := by positivity
  set E := Ex mo l with hE
  have dE : Disjoint {l} E := not_Ex mo l
  set TO := TP ((0 : ℚ) / 16) ((1 + E.card) / 16) ((16 - 0 - (1 + E.card)) / 16) with hTO
  set TH := TP ((1 : ℚ) / 16) (E.card / 16) ((16 - 1 - E.card) / 16) with hTH
  have cE' : (E.card : ℚ) ≤ 15 := by exact_mod_cast (ht.le.trans ht')
  let Φ : ℕ → ℕ → ℕ → ℕ → ℚ := fun d x j k => (U x j k (min (u + d) 50) : ℚ) / 2 ^ 165
  have Φ0 : ∀ d x j k, 0 ≤ Φ d x j k := fun d x j k => by unfold Φ; positivity
  have h1 : ∀ r z, f (fun i => r i.val) z * V r (min (u + Y (fun i => r i.val) z) 50) ≤
      f (fun i => r i.val) z * Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r)
        (hs G E r + hs (L \ G) E r + hs Lᶜ ({l} ∪ E) r) := fun r z => by
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ pE).mpr (hU r (min (u + Y (fun i => r i.val) z) 50) (by omega))) (hf _ _)
  have h1' : umean (I → L16) (fun r => umean Λ fun z => f (fun i => r i.val) z * V r (min (u + Y (fun i => r i.val) z) 50)) ≤
      ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16,
        ((w x e d : ℚ) / (16 ^ s * 2 ^ 32)) * (TH^[h] (TO^[o] (Φ d x))) 0 e := by
    refine (umean_mono fun r => umean_mono fun z => h1 r z).trans ?_
    have pG : ∀ (r : I → L16) i a, i ∉ G → (fun j : G => Function.update r i a j.val) = fun j : G => r j.val := fun r i a hi => by
      funext j; exact Function.update_of_ne (fun h : j.val = i => hi (by rw [← h]; exact j.2)) _ _
    have uG : ∀ (r : I → L16) i a P, i ∉ G → hs G P (Function.update r i a) = hs G P r := fun r i a P hi => hs_upd hi P r a
    have step : ∀ z, umean (I → L16) (fun r => f (fun i => r i.val) z *
          Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r) (hs G E r + hs (L \ G) E r + hs Lᶜ ({l} ∪ E) r)) =
        umean (I → L16) fun r => f (fun i => r i.val) z * (TH^[h] (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r)))) 0 (hs G E r) := fun z => by
      have lin : ∀ (a b c t' : ℚ) (n : ℕ) (g : ℕ → ℕ → ℚ) j k, ((TP a b c)^[n] fun j k => t' * g j k) j k = t' * ((TP a b c)^[n] g) j k := by
        intro a b c t' n
        induction n with
        | zero => intro g j k; rfl
        | succ n ih =>
          intro g j k
          have e : TP a b c (fun j k => t' * g j k) = fun j k => t' * TP a b c g j k := by funext j k; simp only [TP]; ring
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e, ih]
      have p1 := peel (A := L16) (P := ∅) (Q := {l} ∪ E) (by simp) Lᶜ (fun r j k => f (fun i => r i.val) z *
        Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r + j) (hs G E r + hs (L \ G) E r + k)) fun r i hi a => by
          have hi1 : i ∉ L := mem_compl.mp hi
          have hi2 : i ∉ G := fun h => hi1 (hGL h)
          have hi3 : i ∉ L \ G := fun h => hi1 (mem_sdiff.mp h).1
          simp only [pG r i a hi2, uG r i a _ hi2, hs_upd hi3]
      have p2 := peel (A := L16) dE (L \ G) (fun r j k => f (fun i => r i.val) z *
        (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r))) j (hs G E r + k)) fun r i hi a => by
          have hi2 : i ∉ G := (mem_sdiff.mp hi).2
          simp only [pG r i a hi2, uG r i a _ hi2]
      simp only [hs_empty, add_zero, Fintype.card_fin, card_empty, Nat.cast_zero, card_union_of_disjoint dE, card_singleton,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ho, hL] at p1 p2
      rw [p1]
      refine Eq.trans (umean_congr fun r => ?_) (p2.trans (umean_congr fun r => ?_))
      · rw [lin, ← hTO, hTO, TP_shift _ _ _ (hs (L \ G) {l} r) (hs G E r + hs (L \ G) E r) o (Φ (Y (fun i => r i.val) z) (hs G {l} r)) 0 0]; rfl
      · rw [lin]
        have := TP_shift ((1 : ℚ) / 16) (E.card / 16) ((16 - 1 - E.card) / 16) 0 (hs G E r) h (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r))) 0 0
        simp only [zero_add, add_zero] at this
        rw [this]
    rw [umean_comm]
    simp_rw [step]
    let Ψ : ℕ → ℕ → ℕ → ℚ := fun x e d => (TH^[h] (TO^[o] (Φ d x))) 0 e
    have Ψ0 : ∀ x e d, 0 ≤ Ψ x e d := fun x e d => by
      have z : ∀ (a b c : ℚ) n, (TP a b c)^[n] (fun _ _ => 0) = fun _ _ => 0 := fun a b c n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, show TP a b c (fun _ _ => 0) = fun _ _ => 0 by funext j k; simp [TP], ih]
      have a1 := TP_mono (a := (0 : ℚ) / 16) (b := (1 + E.card) / 16) (c := (16 - 0 - (1 + E.card)) / 16)
        (by norm_num) (by positivity) (div_nonneg (by linarith) (by norm_num)) o
      have a2 := TP_mono (a := (1 : ℚ) / 16) (b := E.card / 16) (c := (16 - 1 - E.card) / 16)
        (by norm_num) (by positivity) (div_nonneg (by linarith) (by norm_num)) h e
        (f := fun _ _ => 0) (g := TO^[o] (Φ d x))
        (fun j k _ => by have := a1 (j + k) (f := fun _ _ => 0) (g := Φ d x) (fun j k _ => Φ0 d x j k) j k le_rfl; rwa [z] at this) 0 e (by omega)
      rwa [z] at a2
    have e1 : ∀ (g : G → L16) (P : Finset L16) (r : I → L16), (fun i : G => r i.val) = g → hs G P r = hs univ P g := fun g P r h => by
      subst h; unfold hs; symm
      refine card_bij (fun i _ => i.val) (fun i hi => by simpa using hi) (fun a _ b _ h => Subtype.ext h)
        fun i hi => ⟨⟨i, (mem_filter.mp hi).1⟩, by simpa using (mem_filter.mp hi).2, rfl⟩
    have e2 := fun z => umean_restrict_finset G (A := L16) fun g => f g z * Ψ (hs univ {l} g) (hs univ E g) (Y g z)
    have e3 : ∀ z, umean (I → L16) (fun r => f (fun i => r i.val) z * (TH^[h] (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r)))) 0 (hs G E r)) =
        umean (G → L16) fun g => f g z * Ψ (hs univ {l} g) (hs univ E g) (Y g z) := fun z => by
      rw [← e2 z]; exact umean_congr fun r => by rw [e1 _ {l} r rfl, e1 _ E r rfl]
    simp_rw [e3]
    rw [umean_comm, ← umean_prod (fun p : (G → L16) × Λ => f p.1 p.2 * Ψ (hs univ {l} p.1) (hs univ E p.1) (Y p.1 p.2))]
    obtain ⟨N, hN⟩ : ∃ N, ∀ p : (G → L16) × Λ, Y p.1 p.2 ≤ N :=
      ⟨∑ p : (G → L16) × Λ, Y p.1 p.2, fun p => single_le_sum (f := fun p : (G → L16) × Λ => Y p.1 p.2) (fun _ _ => Nat.zero_le _) (mem_univ p)⟩
    have hc : ∀ g : G → L16, hs univ {l} g + hs univ E g ≤ s := fun g => by
      rw [← hs_leaf dE, ← hG, ← Fintype.card_coe]; exact hs_le _ _ _
    have e4 : ∀ p : (G → L16) × Λ, f p.1 p.2 * Ψ (hs univ {l} p.1) (hs univ E p.1) (Y p.1 p.2) =
        ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range (15 + N + 1),
          (if hs univ {l} p.1 = x ∧ hs univ E p.1 = e ∧ Y p.1 p.2 = d then f p.1 p.2 else 0) * Ψ x e d := fun p => by
      have := hc p.1; have := hN p
      rw [sum_eq_single_of_mem (hs univ {l} p.1) (mem_range.mpr (by omega)) fun x _ hx => sum_eq_zero fun e _ => sum_eq_zero fun d _ => by rw [if_neg fun h => hx h.1.symm, zero_mul],
        sum_eq_single_of_mem (hs univ E p.1) (mem_range.mpr (by omega)) fun e _ he => sum_eq_zero fun d _ => by rw [if_neg fun h => he h.2.1.symm, zero_mul],
        sum_eq_single_of_mem (Y p.1 p.2) (mem_range.mpr (by omega)) fun d _ hd => by rw [if_neg fun h => hd h.2.2.symm, zero_mul], if_pos ⟨rfl, rfl, rfl⟩]
    have hW' : ∀ x e, x + e ≤ s → ∀ d, umean ((G → L16) × Λ) (fun p => if hs univ {l} p.1 = x ∧ hs univ E p.1 = e ∧ Y p.1 p.2 = d then f p.1 p.2 else 0) ≤
        (w x e d : ℚ) / (16 ^ s * 2 ^ 32) := fun x e hx d => by
      rw [umean_prod, le_div_iff₀ (by positivity)]; exact hw x e hx d
    rw [umean_congr e4]
    simp only [umean_sum, umean_mul_right]
    refine sum_le_sum fun x hx => sum_le_sum fun e he => ?_
    have hxe : x + e ≤ s := by rw [mem_range] at hx he; omega
    refine (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hW' x e hxe d) (Ψ0 x e d)).trans (le_of_eq ?_)
    exact (sum_subset (range_subset_range.mpr (by omega)) fun d _ hd => by
      rw [mem_range] at hd; rw [hD x e hxe d (by omega), Nat.cast_zero, zero_div, zero_mul]).symm
  refine (mul_le_mul_of_nonneg_right h1' pE.le).trans (le_trans (le_of_eq ?_) (le_cdv _ _))
  have c1 : ((15 - t : ℕ) : ℚ) = 15 - t := by rw [Nat.cast_sub ht']; norm_num
  have e1 : ((1 : ℚ) / 16) = ((1 : ℕ) : ℚ) / 16 := by norm_num
  have e2 : ((16 : ℚ) - 1 - t) / 16 = ((15 - t : ℕ) : ℚ) / 16 := by rw [c1]; ring
  have e3 : ((0 : ℚ) / 16) = ((0 : ℕ) : ℚ) / 16 := by norm_num
  have e4 : ((1 : ℚ) + t) / 16 = ((1 + t : ℕ) : ℚ) / 16 := by push_cast; ring
  have e5 : ((16 : ℚ) - 0 - (1 + t)) / 16 = ((15 - t : ℕ) : ℚ) / 16 := by rw [c1]; ring
  simp only [hTH, hTO, ht, Φ]
  rw [e1, e2, e3, e4, e5]
  simp only [TP_cast _ _ _ (16 : ℚ) _ (by norm_num)]
  unfold entRev16 TT2
  push_cast
  simp only [sum_mul, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  have e6 : (2 : ℚ) ^ (4 * q + 32) = 16 ^ s * 16 ^ h * 16 ^ o * 2 ^ 32 := by
    rw [← hq, ← pow_add, ← pow_add, pow_add, pow_mul]; norm_num
  rw [e6]; field_simp

/-! ### Packed arithmetic of `rdRevE1` and `rdRevE0` -/

theorem entRev16_le {t s h o q M : ℕ} (ht : t ≤ 15) (hq : s + h + o = q)
    {w : ℕ → ℕ → ℕ → ℕ} (hw : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d ≤ 16 ^ s * 2 ^ 33)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ x j k u, U x j k u ≤ M) (u : ℕ) :
    entRev16 t s h o w U u ≤ 2 ^ (4 * q + 33) * M := by
  unfold entRev16
  have h1 : ∀ x e d, w x e d * TT2 t h o (fun j k => U x j k (min (u + d) 50)) 0 e ≤ w x e d * (16 ^ h * (16 ^ o * M)) :=
    fun x e d => Nat.mul_le_mul_left _ (TT2_le ht h o (fun j k => hU x j k _) 0 e)
  refine (sum_le_sum fun x _ => sum_le_sum fun e _ => sum_le_sum fun d _ => h1 x e d).trans ?_
  have h2 : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d * (16 ^ h * (16 ^ o * M)) =
      (∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) := by
    rw [sum_mul]; refine sum_congr rfl fun x _ => ?_; rw [sum_mul]; refine sum_congr rfl fun e _ => (sum_mul _ _ _).symm
  rw [h2]
  refine (Nat.mul_le_mul_right _ hw).trans (le_of_eq ?_)
  have e16 : 16 ^ s * 2 ^ 33 * (16 ^ h * (16 ^ o * M)) = 2 ^ (4 * q + 33) * M := by
    rw [← hq, pow_add, pow_mul, pow_add, pow_add]; norm_num; ring
  exact e16

theorem pack_entRev16 {t s h o : ℕ} {w : ℕ → ℕ → ℕ → ℕ} {U : ℕ → ℕ → ℕ → ℕ → ℕ} :
    ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
      pkD 313 16 (w x e) * TT2 t h o (fun j k => pack 313 66 (pad15Fun (U x j k))) 0 e =
    pack 313 82 (fun r => ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
      ∑ j ∈ range 16, if j ≤ r ∧ r - j < 66 then
        w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U x j' k') (r - j)) 0 e
      else 0) := by
  have hTT : ∀ x e, TT2 t h o (fun j k => pack 313 66 (pad15Fun (U x j k))) 0 e =
      pack 313 66 (fun m => TT2 t h o (fun j k => pad15Fun (U x j k) m) 0 e) := fun x e => by
    unfold pack; exact TT2_sum (range 66) (fun m => (2 ^ 313) ^ m) t h o (fun m j k => pad15Fun (U x j k) m) 0 e
  have hpk16 : ∀ x e, pkD 313 16 (w x e) = pack 313 16 (fun j => w x e (15 - j)) := fun x e => rfl
  refine (sum_congr rfl fun x _ => sum_congr rfl fun e _ => by rw [hTT, hpk16, pack_conv]).trans ?_
  refine (sum_congr rfl fun x _ => pack_sumF 313 82 (s - x + 1) _).trans ?_
  exact pack_sumF 313 82 (s + 1) _

theorem entRev16_slot {t s h o : ℕ} {w : ℕ → ℕ → ℕ → ℕ} {U : ℕ → ℕ → ℕ → ℕ → ℕ} {u : ℕ} (hu : u < 51) :
    (∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ j ∈ range 16,
      if j ≤ 15 + u ∧ 15 + u - j < 66 then
        w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U x j' k') (15 + u - j)) 0 e
      else 0) = entRev16 t s h o w U u := by
  unfold entRev16
  refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun d hd => ?_
  have hd' : d < 16 := mem_range.mp hd
  rw [if_pos (by omega), show 15 - (15 - d) = d by omega, show 15 + u - (15 - d) = u + d by omega]
  have hfe : (fun j' k' => pad15Fun (U x j' k') (u + d)) = fun j k => U x j k (min (u + d) 50) := by
    funext j' k'; exact pad15Fun_shift _ hu hd'
  rw [hfe]

theorem newE_rev1_eq {q t s c h o M : ℕ} (hq28 : q ≤ 28) (ht : t ≤ 15) (hs : s + h + o = q)
    (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ 313)
    {w : ℕ → ℕ → ℕ → ℕ} (hw : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d ≤ 16 ^ s * 2 ^ 33)
    {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hκ : ∀ x e, x + e ≤ s → κ s c x e = pkD 313 16 (w x e))
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c' b' k' u, U c' b' k' u ≤ M) :
    newE (rdRevE1 q (2 ^ (51 * 313) - 1) (ones 313 15)
        (ones 313 51 * (2 ^ (4 * q + 32) - 1)) (ones 313 51 * (2 ^ (313 - (4 * q + 32)) - 1)))
      t κ (fun c' b' k' => pack 313 66 (pad15Fun (U c' b' k'))) s c h o =
    pack 313 66 (pad15Fun (fun u => cdv (entRev16 t s h o w (fun x j k => U (min x 8) (x - min x 8 + j) k) u) (4 * q + 32))) ∧
    ∀ u < 51, cdv (entRev16 t s h o w (fun x j k => U (min x 8) (x - min x 8 + j) k) u) (4 * q + 32) ≤ 2 * M + 1 := by
  set U' : ℕ → ℕ → ℕ → ℕ → ℕ := fun x j k => U (min x 8) (x - min x 8 + j) k
  have hU' : ∀ x j k u, U' x j k u ≤ M := fun x j k u => hU _ _ _ u
  let G : ℕ → ℕ := fun r => ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
    ∑ j ∈ range 16, if j ≤ r ∧ r - j < 66 then
      w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e
    else 0
  have hG_le : ∀ r, G r ≤ 2 ^ (4 * q + 33) * M := fun r => by
    have h1 : ∀ x e, ∑ j ∈ range 16, (if j ≤ r ∧ r - j < 66 then
        w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e else 0) ≤
        (∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) := fun x e => by
      rw [← sum_range_reflect (f := fun j => if j ≤ r ∧ r - j < 66 then
          w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e else 0)]
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      have hd' : d < 16 := mem_range.mp hd
      split_ifs
      · rw [show 15 - (15 - d) = d by omega]
        refine Nat.mul_le_mul_left _ (TT2_le ht h o (fun j' k' => ?_) 0 e)
        unfold pad15Fun; split_ifs <;> exact hU' _ _ _ _
      · exact Nat.zero_le _
    refine (sum_le_sum fun x _ => sum_le_sum fun e _ => h1 x e).trans ?_
    have h2 : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), (∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) =
        (∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) := by
      rw [sum_mul]; refine sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    rw [h2]
    refine (Nat.mul_le_mul_right _ hw).trans (le_of_eq ?_)
    rw [← hs, pow_add, pow_mul, pow_add, pow_add]; norm_num; ring
  have hG_lt : ∀ r < 82, G r < 2 ^ 313 := fun r _ =>
    lt_of_le_of_lt (hG_le r) (Nat.lt_of_add_right_lt hM)
  constructor
  · unfold newE clv
    have heq : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
        κ s c x e * TT2 t h o (fun j k => pack 313 66 (pad15Fun (U (min x 8) j k))) (x - min x 8) e =
        pack 313 82 G := by
      rw [← pack_entRev16]
      refine sum_congr rfl fun x hx => sum_congr rfl fun e he => ?_
      rw [mem_range] at hx he
      rw [hκ x e (by omega)]
      refine congrArg (pkD 313 16 (w x e) * ·) ?_
      have hsh := TT2_shift t h o (fun b k => pack 313 66 (pad15Fun (U (min x 8) b k))) (x - min x 8) 0 e
      rw [add_zero] at hsh; exact hsh.symm
    rw [heq]
    unfold rdRevE1
    rw [force_eq, force_eq, nat_shr, nat_land, show Nat.mul 15 313 = 313 * 15 by decide, pow_mul,
        show (82 : ℕ) = 15 + 67 by rfl, pack_div (a := 15) 67 (fun i hi => hG_lt i (by omega)),
        show 51 * 313 = 313 * 51 by ring, pow_mul,
        show (67 : ℕ) = 51 + 16 by rfl, pack_mod (a := 51) 16 (fun i hi => hG_lt (15 + i) (by omega))]
    have hpk : pack 313 51 (fun u => G (15 + u)) = pack 313 51 (entRev16 t s h o w U') :=
      pack_congr fun u hu => entRev16_slot hu
    rw [hpk, show Nat.add (Nat.mul 4 q) 32 = 4 * q + 32 by rw [Nat.add_eq, Nat.mul_eq]]
    dsimp only
    have hceil_lt : ∀ u < 51, entRev16 t s h o w U' u + (2 ^ (4 * q + 32) - 1) < 2 ^ 313 := fun u _ =>
      lt_of_le_of_lt (Nat.add_le_add (entRev16_le ht hs hw hU' u) (Nat.sub_le _ _)) hM
    rw [pack_ceil_51 (by omega) (by omega) hceil_lt]
    exact pad15_up_eq (by omega) fun u hu => lt_of_le_of_lt (Nat.div_le_self _ _) (hceil_lt u hu)
  · intro u _
    have hle := entRev16_le ht hs hw hU' u
    unfold cdv
    have hdiv : entRev16 t s h o w U' u + (2 ^ (4 * q + 32) - 1) < (2 * M + 2) * 2 ^ (4 * q + 32) := by
      have hpow : 2 ^ (4 * q + 33) = 2 * 2 ^ (4 * q + 32) := by rw [pow_succ]; ring
      have hpos : 0 < 2 ^ (4 * q + 32) := by positivity
      have hsub : 2 ^ (4 * q + 32) - 1 < 2 ^ (4 * q + 32) := Nat.sub_lt hpos (by norm_num)
      rw [hpow] at hle
      calc entRev16 t s h o w U' u + (2 ^ (4 * q + 32) - 1)
          < 2 * 2 ^ (4 * q + 32) * M + 2 ^ (4 * q + 32) := Nat.add_lt_add_of_le_of_lt hle hsub
        _ ≤ (2 * M + 2) * 2 ^ (4 * q + 32) := by rw [add_mul]; nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hdiv)

theorem newE_rev0_eq {q t s c h o M : ℕ} (ht : t ≤ 15) (hs : s + h + o = q)
    (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ 313)
    {w : ℕ → ℕ → ℕ → ℕ} (hw : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d ≤ 16 ^ s * 2 ^ 33)
    {κ : ℕ → ℕ → ℕ → ℕ → ℕ} (hκ : ∀ x e, x + e ≤ s → κ s c x e = pkD 313 16 (w x e))
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c' b' k' u, U c' b' k' u ≤ M) :
    newE (rdRevE0 q (2 ^ 313 - 1)) t κ (fun c' b' k' => pack 313 66 (pad15Fun (U c' b' k'))) s c h o =
      cdv (entRev16 t s h o w (fun x j k => U (min x 8) (x - min x 8 + j) k) 0) (4 * q + 32) := by
  set U' : ℕ → ℕ → ℕ → ℕ → ℕ := fun x j k => U (min x 8) (x - min x 8 + j) k
  have hU' : ∀ x j k u, U' x j k u ≤ M := fun x j k u => hU _ _ _ u
  let G : ℕ → ℕ := fun r => ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
    ∑ j ∈ range 16, if j ≤ r ∧ r - j < 66 then
      w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e
    else 0
  have hG_le : ∀ r, G r ≤ 2 ^ (4 * q + 33) * M := fun r => by
    have h1 : ∀ x e, ∑ j ∈ range 16, (if j ≤ r ∧ r - j < 66 then
        w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e else 0) ≤
        (∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) := fun x e => by
      rw [← sum_range_reflect (f := fun j => if j ≤ r ∧ r - j < 66 then
          w x e (15 - j) * TT2 t h o (fun j' k' => pad15Fun (U' x j' k') (r - j)) 0 e else 0)]
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      have hd' : d < 16 := mem_range.mp hd
      split_ifs
      · rw [show 15 - (15 - d) = d by omega]
        refine Nat.mul_le_mul_left _ (TT2_le ht h o (fun j' k' => ?_) 0 e)
        unfold pad15Fun; split_ifs <;> exact hU' _ _ _ _
      · exact Nat.zero_le _
    refine (sum_le_sum fun x _ => sum_le_sum fun e _ => h1 x e).trans ?_
    have h2 : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), (∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) =
        (∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w x e d) * (16 ^ h * (16 ^ o * M)) := by
      rw [sum_mul]; refine sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    rw [h2]
    refine (Nat.mul_le_mul_right _ hw).trans (le_of_eq ?_)
    rw [← hs, pow_add, pow_mul, pow_add, pow_add]; norm_num; ring
  have hG_lt : ∀ r < 82, G r < 2 ^ 313 := fun r _ =>
    lt_of_le_of_lt (hG_le r) (Nat.lt_of_add_right_lt hM)
  unfold newE clv
  have heq : ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1),
      κ s c x e * TT2 t h o (fun j k => pack 313 66 (pad15Fun (U (min x 8) j k))) (x - min x 8) e =
      pack 313 82 G := by
    rw [← pack_entRev16]
    refine sum_congr rfl fun x hx => sum_congr rfl fun e he => ?_
    rw [mem_range] at hx he
    rw [hκ x e (by omega)]
    refine congrArg (pkD 313 16 (w x e) * ·) ?_
    have hsh := TT2_shift t h o (fun b k => pack 313 66 (pad15Fun (U (min x 8) b k))) (x - min x 8) 0 e
    rw [add_zero] at hsh; exact hsh.symm
  rw [heq]
  unfold rdRevE0
  rw [force_eq, nat_shr, nat_shr, nat_land, nat_shl, Nat.add_eq, Nat.sub_eq, one_mul,
      show Nat.mul 15 313 = 313 * 15 by decide, pow_mul,
      show (82 : ℕ) = 15 + 67 by rfl, pack_div (a := 15) 67 (fun i hi => hG_lt i (by omega))]
  have hmod : pack 313 67 (fun i => G (15 + i)) % 2 ^ 313 = G 15 := by
    have h1 := pack_mod (W := 313) (a := 1) (b := 66) (f := fun i => G (15 + i)) (fun i hi => hG_lt (15 + i) (by omega))
    simpa [pack_succ, pack_zero] using h1
  have hG15 : G 15 = entRev16 t s h o w U' 0 := entRev16_slot (u := 0) (by omega)
  rw [hmod, hG15, Nat.add_eq, Nat.mul_eq]
  rfl

/-! ### Reverse Round-1 and Round-0 model definitions and bounds -/

/-- Round-1 reverse expectation (starting from prefix score `u` before Round 1). -/
noncomputable def o13R1 {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth 11) (u : ℕ) : ℚ :=
  umean (I → L16) fun r => umean (I → Om1) fun v =>
    shr dg1 p t l r v ^ 2 *
      o13Mid k 11 (fun i => nxO (p i) (r i)) (nxO t l) π
        (min (u + sc8 (scE 255) (oM p t).card (shr dg1 p t l r v)) 50)

theorem o13R1_nn {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth 11) (u : ℕ) : 0 ≤ o13R1 k p t l π u :=
  umean_nonneg fun _ => umean_nonneg fun _ => mul_nonneg (sq_nonneg _) (o13Mid_nn k 11 _ _ _ _)

/-- Round-0 reverse expectation (starting from score `0` before Round 0). -/
noncomputable def o13R0 {I : Type} [Fintype I] [DecidableEq I] (k : ℕ)
    {ng g : ℕ} (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth 11) : ℚ :=
  umean (I → L16) fun r => umean (I → Fin g × Om0) fun z =>
    shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2) ^ 2 *
      o13R1 k (fun i => P512E.nx (w i) (r i)) (P512E.nx tw l0) l π
        (min (sc8 (scE 255) (oM (fun i => ow0' (w i) (z i).1) (ow0' tw te)).card
          (shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2))) 50)

/-- Full start expectation averaged over first-owner groups `w : I → Fin ng`. -/
noncomputable def o13Start (I : Type) [Fintype I] [DecidableEq I] (k ng g : ℕ)
    (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth 11) : ℚ :=
  umean (I → Fin ng) fun w => o13R0 k w tw te l0 l π

def BdRev1 (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → ℕ) (t : ℕ), (∀ i, p i < 512) → t < 512 → ∀ (l : L16) (π : Pth 11), ∀ u < 51,
    o13R1 k p t l π u * 2 ^ 165 ≤
      U (min (cm 512 p t).card 8) ((cm 32 p t).card - min (cm 512 p t).card 8) (cm 4 p t \ cm 32 p t).card u

def BdRev0 (I : Type) [Fintype I] [DecidableEq I] (k ng g : ℕ) (U : ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth 11),
    o13R0 k w tw te l0 l π * 2 ^ 165 ≤
      U (cm 32 (fun i => (w i).val) tw.val).card (cm 2 (fun i => (w i).val) tw.val \ cm 32 (fun i => (w i).val) tw.val).card

theorem bdRev1_ok {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ} (hI : Fintype.card I = q)
    {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s →
      ∀ x e, x + e ≤ s → ∀ d, lwU dg1 2 (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w s c x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : BdRevMid I k 11 U) :
    BdRev1 I k (fun c b h u => cdv (entRev16 1 (c + b) h (q - (c + b) - h) (w (c + b) c) (fun x j k => U (min x 8) (x - min x 8 + j) k) u) (4 * q + 32)) := by
  intro p t hp ht l π u _
  have sub := sub32 (c := 4) (by norm_num) p t
  have c3 := card3 sub
  have hM := card_oM hp ht
  have hMs : (oM p t).card ≤ (cm 32 p t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
  have st := stepRev16 (I := I) (Λ := oM p t → Om1) 8 l (t := 1) (by revert l; decide +kernel) (by norm_num)
    sub rfl rfl rfl (c3.trans hI)
    (fun r z => fa8 dg1 2 (oM p t) l r z) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1)
    (fun r z => sc8 (scE 255) (oM p t).card (fr4 dg1 (oM p t) l r z))
    (fun r u' => o13Mid k 11 (fun i => nxO (p i) (r i)) (nxO t l) π u') (fun r u' => o13Mid_nn k 11 _ _ _ _)
    (w := w (cm 32 p t).card (min (oM p t).card 8))
    (fun x e hx d => lw (oM p t) l _ (by omega) (Fintype.card_coe _) x e hx d)
    (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k)
    (fun r u' hu' => by
      have h := hU (fun i => nxO (p i) (r i)) (nxO t l) π u' hu'
      obtain ⟨a, b, c⟩ := cls_vl (fun i => nxO (p i) (r i)) (nxO t l)
      simp only [vl_nxO] at a b c
      obtain ⟨a', b', c'⟩ := state1 p t r l
      rw [a, b, c, a', b', c'] at h
      refine h.trans (le_of_eq ?_)
      congr 2 <;> omega) u
  beta_reduce
  rw [← hM, show min (oM p t).card 8 + ((cm 32 p t).card - min (oM p t).card 8) = (cm 32 p t).card by omega,
      show q - (cm 32 p t).card - (cm 4 p t \ cm 32 p t).card = ((cm 4 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  unfold o13R1
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (oM p t) (A := Om1), ← umean_restrict_finset (cm 32 p t) (A := Om1)]
  refine umean_mono fun v => ?_
  exact mul_le_mul_of_nonneg_right (fa8_ge _ _ _ _ _ _).1 (o13Mid_nn k 11 _ _ _ _)

theorem bdRev0_ok {I : Type} [Fintype I] [DecidableEq I] {k q ng g : ℕ}
    (hI : Fintype.card I = q) (hg : ng ≤ 32) (hg2 : g = 1 ∨ g = 2)
    {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 →
      ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
        lwG dg0 2 (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w0 s (g - 1) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w0 s c x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : BdRev1 I k U) :
    BdRev0 I k ng g (fun s h => cdv (entRev16 3 s h (q - s - h) (w0 s (g - 1)) (fun x j k => U (min x 8) (x - min x 8 + j) k) 0) (4 * q + 32)) := by
  intro w tw te l0 l π
  set p : I → ℕ := fun i => (w i).val
  set t : ℕ := tw.val
  have sub := sub32 (c := 2) (by norm_num) p t
  have c3 := card3 sub
  have ne : Nonempty (Fin g) := ⟨te⟩
  set M : (cm 32 p t → Fin g × Om0) → Finset (cm 32 p t) := fun z => univ.filter fun i => (z i).1 = te
  have st := stepRev16 (I := I) (Λ := cm 32 p t → Fin g × Om0) 4 l0 (t := 3) (by revert l0; decide +kernel) (by norm_num)
    sub rfl rfl rfl (c3.trans hI)
    (fun r z => fa8 dg0 2 (M z) l0 r fun i => (z i.val).2) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1)
    (fun r z => sc8 (scE 255) (M z).card (fr4 dg0 (M z) l0 r fun i => (z i.val).2))
    (fun r u' => o13R1 k (fun i => P512E.nx (p i) (r i)) (P512E.nx t l0) l π u') (fun r u' => o13R1_nn k _ _ _ _ _)
    (w := w0 (cm 32 p t).card (g - 1))
    (fun x e hx d => by
      refine le_trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)) (lw te (cm 32 p t) l0 hg2 _ (by omega) (Fintype.card_coe _) x e hx d)
      unfold lwG lwU
      rw [umean_comm]
      rw [← umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv (cm 32 p t) (Fin g) Om0).symm, umean_prod]
      refine umean_congr fun c => ?_
      rw [umean_comm]
      refine umean_congr fun r => ?_
      refine Eq.trans ?_ (umean_restrict_finset (univ.filter fun i => c i = te) (A := Om0) _)
      rfl)
    (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k)
    (fun r u' hu' => by
      have h := hU (fun i => P512E.nx (p i) (r i)) (P512E.nx t l0) (fun _ => nx_lt _ _) (nx_lt _ _) l π u' hu'
      obtain ⟨a', b', _⟩ := state0 p t r l0
      have d' := card_sdiff_add_card_eq_card (sub32 (c := 4) (by norm_num) (fun i => P512E.nx (p i) (r i)) (P512E.nx t l0))
      rw [a', b'] at h
      refine h.trans (le_of_eq ?_)
      congr 2 <;> omega) 0
  beta_reduce
  rw [show q - (cm 32 p t).card - (cm 2 p t \ cm 32 p t).card = ((cm 2 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  unfold o13R0
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (cm 32 p t) (A := Fin g × Om0)]
  refine umean_mono fun z => ?_
  obtain ⟨a, b⟩ := oM_eq hg w tw te (fun i => (z i).1) rfl dg0 l0 r fun i => (z i).2
  rw [a, b, zero_add]
  exact mul_le_mul_of_nonneg_right (fa8_ge dg0 2 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2).1 (o13R1_nn k _ _ _ _ _)

/-! ### Part 5: `startO13` binomial identity and top-level `o13Start_bound` -/

def C3 (q h o : ℕ) : ℕ := if h + o ≤ q then q.choose h * (q - h).choose o else 0

theorem C3_succ (q h o : ℕ) :
    C3 (q + 1) h o = C3 q h o + (if 0 < h then C3 q (h - 1) o else 0) + (if 0 < o then C3 q h (o - 1) else 0) := by
  unfold C3
  cases h with
  | zero =>
    cases o with
    | zero => simp
    | succ o' =>
      by_cases h1 : o' + 1 ≤ q
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        simp [Nat.choose_succ_succ, add_comm]
      · by_cases h2 : o' + 1 = q + 1
        · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
          have : o' = q := by omega
          subst this; simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  | succ h' =>
    cases o with
    | zero =>
      by_cases h1 : h' + 1 ≤ q
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        simp [Nat.choose_succ_succ, add_comm]
      · by_cases h2 : h' + 1 = q + 1
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
          have : h' = q := by omega
          subst this; simp
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    | succ o' =>
      by_cases h1 : h' + 1 + (o' + 1) ≤ q
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        have heq : q + 1 - (h' + 1) = (q - (h' + 1)) + 1 := by omega
        have heq2 : q - h' = (q - (h' + 1)) + 1 := by omega
        rw [heq, heq2, Nat.choose_succ_succ q h', Nat.choose_succ_succ (q - (h' + 1)) o']
        ring
      · by_cases h2 : h' + 1 + (o' + 1) = q + 1
        · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
          simp only [Nat.add_sub_cancel]
          have hq' : q - (h' + 1) = o' := by omega
          have hq2 : q - h' = o' + 1 := by omega
          have hq3 : q + 1 - (h' + 1) = o' + 1 := by omega
          rw [hq', hq2, hq3, Nat.choose_self, Nat.choose_self, Nat.choose_succ_succ q h']
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]

theorem TP_eq_binom (b c : ℕ) : ∀ (q : ℕ) (F : ℕ → ℕ → ℕ) (s0 h0 : ℕ),
    ((TP 1 b c)^[q] F) s0 h0 =
      ∑ h ∈ range (q + 1), (q.choose h * b ^ h) *
        ∑ o ∈ range (q - h + 1), ((q - h).choose o * c ^ o) * F (s0 + (q - h - o)) (h0 + h) := by
  intro q
  induction q with
  | zero => intro F s0 h0; simp
  | succ q ih =>
    intro F s0 h0
    rw [Function.iterate_succ_apply']
    change 1 * ((TP 1 b c)^[q] F) (s0 + 1) h0 + b * ((TP 1 b c)^[q] F) s0 (h0 + 1) + c * ((TP 1 b c)^[q] F) s0 h0 = _
    rw [ih F (s0 + 1) h0, ih F s0 (h0 + 1), ih F s0 h0]
    -- Rewrite all sums in terms of `C3` over `range (q + 2) × range (q + 2)`
    have hform : ∀ n s h',
        (∑ h ∈ range (n + 1), (n.choose h * b ^ h) *
          ∑ o ∈ range (n - h + 1), ((n - h).choose o * c ^ o) * F (s + (n - h - o)) (h' + h)) =
        ∑ h ∈ range (n + 1), ∑ o ∈ range (n + 1), C3 n h o * b ^ h * c ^ o * F (s + (n - h - o)) (h' + h) := fun n s h' => by
      refine sum_congr rfl fun h hh => ?_
      rw [mem_range] at hh
      rw [mul_sum]
      symm
      refine (sum_subset (s₁ := range (n - h + 1)) (s₂ := range (n + 1)) (range_subset_range.mpr (by omega)) fun o ho hno => by
        rw [mem_range] at ho hno; unfold C3; rw [if_neg (by omega)]; simp).symm.trans ?_
      refine sum_congr rfl fun o ho => ?_
      rw [mem_range] at ho
      unfold C3; rw [if_pos (by omega)]; ring
    rw [hform q (s0 + 1) h0, hform q s0 (h0 + 1), hform q s0 h0, hform (q + 1) s0 h0]
    have hpad : ∀ (g : ℕ → ℕ → ℕ),
        (∀ h o, h + o > q → g h o = 0) →
        ∑ h ∈ range (q + 1), ∑ o ∈ range (q + 1), g h o =
        ∑ h ∈ range (q + 2), ∑ o ∈ range (q + 2), g h o := fun g hg => by
      refine (sum_subset (s₁ := range (q + 1)) (s₂ := range (q + 2)) (range_subset_range.mpr (by omega)) fun h hh hnh => by
        rw [mem_range] at hh hnh; exact sum_eq_zero fun o _ => hg h o (by omega)).trans ?_
      refine sum_congr rfl fun h _ => ?_
      exact sum_subset (s₁ := range (q + 1)) (s₂ := range (q + 2)) (range_subset_range.mpr (by omega)) fun o ho hno => by
        rw [mem_range] at ho hno; exact hg h o (by omega)
    have h1 : 1 * (∑ h ∈ range (q + 1), ∑ o ∈ range (q + 1), C3 q h o * b ^ h * c ^ o * F (s0 + 1 + (q - h - o)) (h0 + h)) =
        ∑ h ∈ range (q + 2), ∑ o ∈ range (q + 2), C3 q h o * b ^ h * c ^ o * F (s0 + (q + 1 - h - o)) (h0 + h) := by
      rw [one_mul, hpad _ (fun h o hgt => by unfold C3; rw [if_neg (by omega)]; simp)]
      refine sum_congr rfl fun h _ => sum_congr rfl fun o _ => ?_
      by_cases hle : h + o ≤ q
      · rw [show s0 + 1 + (q - h - o) = s0 + (q + 1 - h - o) by omega]
      · unfold C3; rw [if_neg hle]; simp
    have h2 : b * (∑ h ∈ range (q + 1), ∑ o ∈ range (q + 1), C3 q h o * b ^ h * c ^ o * F (s0 + (q - h - o)) (h0 + 1 + h)) =
        ∑ h ∈ range (q + 2), ∑ o ∈ range (q + 2), (if 0 < h then C3 q (h - 1) o else 0) * b ^ h * c ^ o * F (s0 + (q + 1 - h - o)) (h0 + h) := by
      rw [mul_sum, sum_range_succ' _ (q + 1)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, sum_const_zero, add_zero]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum, sum_range_succ _ (q + 1)]
      have hz : (if 0 < h + 1 then C3 q (h + 1 - 1) (q + 1) else 0) * b ^ (h + 1) * c ^ (q + 1) * F (s0 + (q + 1 - (h + 1) - (q + 1))) (h0 + (h + 1)) = 0 := by
        unfold C3; rw [if_pos (by omega), if_neg (by omega)]; simp
      rw [hz, add_zero]
      refine sum_congr rfl fun o _ => ?_
      rw [if_pos (by omega), Nat.add_sub_cancel, pow_succ, show q + 1 - (h + 1) = q - h by omega, show h0 + 1 + h = h0 + (h + 1) by omega]
      ring
    have h3 : c * (∑ h ∈ range (q + 1), ∑ o ∈ range (q + 1), C3 q h o * b ^ h * c ^ o * F (s0 + (q - h - o)) (h0 + h)) =
        ∑ h ∈ range (q + 2), ∑ o ∈ range (q + 2), (if 0 < o then C3 q h (o - 1) else 0) * b ^ h * c ^ o * F (s0 + (q + 1 - h - o)) (h0 + h) := by
      rw [mul_sum, sum_range_succ _ (q + 1)]
      have hz : ∑ o ∈ range (q + 2), (if 0 < o then C3 q (q + 1) (o - 1) else 0) * b ^ (q + 1) * c ^ o * F (s0 + (q + 1 - (q + 1) - o)) (h0 + (q + 1)) = 0 :=
        sum_eq_zero fun o _ => by split_ifs; unfold C3; rw [if_neg (by omega)]; simp; simp
      rw [hz, add_zero]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum, sum_range_succ' _ (q + 1)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      refine sum_congr rfl fun o _ => ?_
      rw [if_pos (by omega), Nat.add_sub_cancel, pow_succ, show q + 1 - h - (o + 1) = q - h - o by omega]
      ring
    rw [h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [C3_succ q h o]; ring

theorem startO13_eq {q bW cW : ℕ} (F : ℕ → ℕ → ℕ → ℕ) :
    startO13 (chT q) q bW cW (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => F c (q - h - o) h) =
      ((TP 1 bW cW)^[q] (F 0)) 0 0 := by
  rw [TP_eq_binom]
  unfold startO13
  rw [sumv_eq]
  refine sum_congr rfl fun h hh => ?_
  have hh' : h ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hh)
  dsimp only
  rw [chT_nth le_rfl, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, nth_rl _ _ (by omega), sumv_eq]
  congr 1
  refine sum_congr rfl fun o ho => ?_
  have ho' : o ≤ q - h := Nat.lt_succ_iff.mp (mem_range.mp ho)
  rw [chT_nth (by omega : q - h ≤ q), Nat.mul_eq, Nat.mul_eq, Nat.pow_eq,
      nth_rl _ _ (by omega), nth_rl _ _ (by omega), zero_add, zero_add]

/-- Unpack `KB28` and `JB28` laws via `lw1_ok`/`lw0_ok` and `KB28c`/`JB28c`. -/
theorem KB28_spec {q : ℕ} (hq : q ≤ 28) :
    ∃ w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
      KOK 313 q (fun s => min s 8 + 1) KB28 w ∧
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s →
        ∀ x e, x + e ≤ s → ∀ d, lwU dg1 2 (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ) := by
  obtain ⟨K, w, hK, hKOK, hlw⟩ := lw1_ok (wB (le_refl 28))
  have hKB := KB28c
  rw [← P512E.ot1.2.1, ← P512E.ot1.2.2, hK] at hKB
  have hKe : K = KB28 := eq4_ok (bN_ok hKB)
  subst hKe
  exact ⟨w, ⟨fun s hs => hKOK.sh s (hs.trans hq), fun s hs => hKOK.mass s (hs.trans hq), hKOK.top⟩,
    fun M l s hs => hlw M l s (hs.trans hq)⟩

theorem JB28_spec {q : ℕ} (hq : q ≤ 28) :
    ∃ w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
      KOK 313 q (fun _ => 2) JB28 w ∧
      ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 →
        ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d,
          lwG dg0 2 (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (g - 1) x e d : ℕ) := by
  obtain ⟨K, w, hK, hKOK, hlw⟩ := lw0_ok (wB (le_refl 28))
  have hJB := JB28c
  rw [← P512E.ot0.2.1, ← P512E.ot0.2.2, hK] at hJB
  have hKe : K = JB28 := eq4_ok (bN_ok hJB)
  subst hKe
  exact ⟨w, ⟨fun s hs => hKOK.sh s (hs.trans hq), fun s hs => hKOK.mass s (hs.trans hq), hKOK.top⟩,
    fun e0 Z _ _ l hg s hs => hlw e0 Z l hg s (hs.trans hq)⟩

/-- Common tail from a verified round-11 table `Vm` through `cvRev`, Round 1, Round 0, `startO13`, and the final `ble` check. -/
theorem o13Tail_sound {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ}
    (hk : k < 2) (hI : Fintype.card I = q) (hq8 : 8 ≤ q) (hq : q ≤ 28)
    {Vm : List (List (List ℕ))}
    (hlen : Vm.length = 9) (hVm : Rep q Vm (fun c b h => pack 275 62 (pad11Fun (UMid k q 11 c b h))))
    (hchk :
      (force2 (chT q) fun C =>
       force (Nat.sub (Nat.shiftLeft 1 275) 1) fun mask275 =>
       force (Nat.sub (Nat.shiftLeft 1 313) 1) fun mask313 =>
       force (Nat.sub (Nat.shiftLeft 1 (Nat.mul 51 313)) 1) fun mask51_313 =>
       force (ones 313 15) fun ones15_313 =>
       force (ones 313 51) fun ones51_313 =>
       let shE := Nat.add (Nat.mul 4 q) 32
       force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 shE) 1)) fun addE =>
       force (Nat.mul ones51_313 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 313 shE)) 1)) fun mskE =>
       let bW := if Nat.beq k 0 then 7 else 15
       let cW := if Nat.beq k 0 then 8 else 16
       let U := if Nat.beq k 0 then 16 else 32
       force3 (cvRev mask275 ones15_313 Vm) fun V1 =>
       rndE (rdRevE1 q mask51_313 ones15_313 addE mskE) q 14 2 14 1 KB28 V1 fun R1 =>
       force3 (arr q R1) fun V0' =>
       rndE (rdRevE0 q mask313) q 12 4 12 3 JB28 V0' fun R0 =>
       let st := startO13 C q bW cW R0
       if Nat.ble (Nat.shiftLeft st 155) (Nat.mul (o13B k q) (Nat.pow U q)) then 1 else 0) = 1) :
    ∀ (tw : Fin (if k = 0 then 16 else 32)) (te : Fin 1) (l0 l : L16) (π : Pth 11),
      o13Start I k (if k = 0 then 16 else 32) 1 tw te l0 l π ≤ (o13B k q : ℚ) / 2 ^ 320 := by
  -- Evaluate `force`s
  simp only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq, Nat.pow_eq] at hchk
  -- Step 1: `cvRev`
  have hlt165 : ∀ c b h u, c ≤ 8 → c + b + h ≤ q → u < 51 → UMid k q 11 c b h u < 2 ^ 165 :=
    fun c b h u hc hcbh hu => lt_of_le_of_lt (UMid_le hk hq 11 le_rfl c b h u hc hcbh hu) (pow164_add_lt le_rfl)
  have hV1 : RepE q (cvRev (2 ^ 275 - 1) (ones 313 15) Vm)
      (fun c b h => pack 313 66 (pad15Fun (UMid k q 11 c b h))) := cvRev_eq hq8 hlt165 hlen hVm
  -- Step 2: `KB28` + Round 1
  obtain ⟨w1, hK1, hlw1⟩ := KB28_spec hq
  have hM1 : 2 ^ (4 * q + 33) * 2 ^ 165 + 2 ^ (4 * q + 32) < 2 ^ 313 := by
    have h2 : 2 ^ (4 * q + 33) ≤ 2 ^ 145 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (4 * q + 32) ≤ 2 ^ 145 * 2 ^ 165 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    calc 2 ^ (4 * q + 33) * 2 ^ 165 + 2 ^ (4 * q + 32)
        ≤ 2 ^ 145 * 2 ^ 165 + 2 ^ 145 * 2 ^ 165 := Nat.add_le_add (Nat.mul_le_mul_right _ h2) h3
      _ = 2 ^ 311 := by rw [← two_mul, ← pow_add, ← pow_succ']
      _ < 2 ^ 313 := Nat.pow_lt_pow_right (by omega) (by omega)
  -- Guard `UMid` outside range so `hU1` holds unconditionally
  let UmidG : ℕ → ℕ → ℕ → ℕ → ℕ := fun c b h u => if c ≤ 8 ∧ c + b + h ≤ q ∧ u < 51 then UMid k q 11 c b h u else 0
  have hUmidG_le : ∀ c b h u, UmidG c b h u ≤ 2 ^ 165 := fun c b h u => by
    unfold UmidG; split_ifs with hr
    · exact (lt_of_le_of_lt (UMid_le hk hq 11 le_rfl c b h u hr.1 hr.2.1 hr.2.2) (pow164_add_lt le_rfl)).le
    · exact Nat.zero_le _
  have hV1' : RepE q (cvRev (2 ^ 275 - 1) (ones 313 15) Vm)
      (fun c b h => pack 313 66 (pad15Fun (UmidG c b h))) := by
    rw [hV1]
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    refine pack_congr fun j _ => ?_
    unfold pad15Fun UmidG; split_ifs <;> first | rfl | omega
  set rd1 := rdRevE1 q (2 ^ (51 * 313) - 1) (ones 313 15)
    (ones 313 51 * (2 ^ (4 * q + 32) - 1)) (ones 313 51 * (2 ^ (313 - (4 * q + 32)) - 1))
  rw [rndE_eq hK1.sh rd1 1 hV1'] at hchk
  let U1G : ℕ → ℕ → ℕ → ℕ → ℕ := fun c b h u =>
    if c ≤ 8 ∧ c + b + h ≤ q then
      cdv (entRev16 1 (c + b) h (q - (c + b) - h) (w1 (c + b) c) (fun x j k' => UmidG (min x 8) (x - min x 8 + j) k') u) (4 * q + 32)
    else 0
  have hArr : RepE q (arr q (rl (q + 1) fun h => rl (q - h + 1) fun o => rl (min (q - h - o) 8 + 1) fun c =>
      newE rd1 1 (fun s c x e => pkD 313 16 (w1 s c x e)) (fun c b h => pack 313 66 (pad15Fun (UmidG c b h))) (q - h - o) c h o))
      (fun c b h => pack 313 66 (pad15Fun (U1G c b h))) := by
    refine (arr_rep _).trans ?_
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    have hcbq : c + b + h ≤ q := by clear hM1; omega
    have hcb : c + b ≤ q := by clear hM1; omega
    have hcm : c < min (c + b) 8 + 1 := by clear hM1; omega
    have hsum_q : c + b + h + (q - (c + b) - h) = q := by clear hM1; omega
    have hN := (newE_rev1_eq (t := 1) (κ := fun s c x e => pkD 313 16 (w1 s c x e)) hq (by norm_num) hsum_q hM1
      (hK1.mass (c + b) hcb c hcm) (fun _ _ _ => rfl) hUmidG_le).1
    refine hN.trans (pack_congr fun j _ => ?_)
    unfold pad15Fun U1G
    split_ifs <;> first | rfl | (clear hM1; omega)
  have hU1G_le : ∀ c b h u, U1G c b h u ≤ 2 * 2 ^ 165 + 1 := fun c b h u => by
    unfold U1G; split_ifs with hr
    · have hcb : c + b ≤ q := by clear hM1; omega
      have hcm : c < min (c + b) 8 + 1 := by clear hM1; omega
      have hsum_q : c + b + h + (q - (c + b) - h) = q := by clear hM1; omega
      by_cases hu : u < 51
      · exact (newE_rev1_eq (t := 1) (κ := fun s c x e => pkD 313 16 (w1 s c x e)) hq (by norm_num) hsum_q hM1
          (hK1.mass (c + b) hcb c hcm) (fun _ _ _ => rfl) hUmidG_le).2 u hu
      · have hle := entRev16_le (t := 1) (U := fun x j k' => UmidG (min x 8) (x - min x 8 + j) k') (by norm_num) hsum_q
          (hK1.mass (c + b) hcb c hcm) (fun x j k' u' => hUmidG_le (min x 8) (x - min x 8 + j) k' u') u
        unfold cdv
        have hdiv : entRev16 1 (c + b) h (q - (c + b) - h) (w1 (c + b) c) (fun x j k' => UmidG (min x 8) (x - min x 8 + j) k') u +
            (2 ^ (4 * q + 32) - 1) < (2 * 2 ^ 165 + 2) * 2 ^ (4 * q + 32) := by
          have hpow : 2 ^ (4 * q + 33) = 2 * 2 ^ (4 * q + 32) := by rw [pow_succ]; ring
          have hpos : 0 < 2 ^ (4 * q + 32) := by positivity
          have hsub : 2 ^ (4 * q + 32) - 1 < 2 ^ (4 * q + 32) := Nat.sub_lt hpos (by norm_num)
          rw [hpow] at hle
          calc entRev16 1 (c + b) h (q - (c + b) - h) (w1 (c + b) c) (fun x j k' => UmidG (min x 8) (x - min x 8 + j) k') u + (2 ^ (4 * q + 32) - 1)
              < 2 * 2 ^ (4 * q + 32) * 2 ^ 165 + 2 ^ (4 * q + 32) := Nat.add_lt_add_of_le_of_lt hle hsub
            _ ≤ (2 * 2 ^ 165 + 2) * 2 ^ (4 * q + 32) := by rw [add_mul]; nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hdiv)
    · exact Nat.zero_le _
  -- Step 3: `JB28` + Round 0
  obtain ⟨w0, hK0, hlw0⟩ := JB28_spec hq
  have hM0 : 2 ^ (4 * q + 33) * (2 * 2 ^ 165 + 1) + 2 ^ (4 * q + 32) < 2 ^ 313 := by
    have h2 : 2 ^ (4 * q + 33) ≤ 2 ^ 145 := Nat.pow_le_pow_right (by decide) (by clear hM1; omega)
    have h3 : 2 ^ (4 * q + 32) ≤ 2 ^ 145 := Nat.pow_le_pow_right (by decide) (by clear hM1; omega)
    have h4 : 2 ^ 145 * (2 * 2 ^ 165 + 1) + 2 ^ 145 = 2 ^ 145 * (2 * 2 ^ 165 + 2) := by ring
    have h5 : 2 * 2 ^ 165 + 2 < 2 ^ 168 := by
      have h2le : (2 : ℕ) ≤ 2 ^ 165 := by
        have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 1 ≤ 165)
        rwa [pow_one] at h1
      calc 2 * 2 ^ 165 + 2 ≤ 3 * 2 ^ 165 := by clear hM1; linarith
        _ < 2 ^ 3 * 2 ^ 165 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = 2 ^ 168 := by rw [← pow_add]
    calc 2 ^ (4 * q + 33) * (2 * 2 ^ 165 + 1) + 2 ^ (4 * q + 32)
        ≤ 2 ^ 145 * (2 * 2 ^ 165 + 1) + 2 ^ 145 := Nat.add_le_add (Nat.mul_le_mul_right _ h2) h3
      _ = 2 ^ 145 * (2 * 2 ^ 165 + 2) := h4
      _ < 2 ^ 145 * 2 ^ 168 := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
      _ = 2 ^ 313 := by rw [← pow_add]
  rw [rndE_eq hK0.sh (rdRevE0 q (2 ^ 313 - 1)) 3 hArr] at hchk
  let U0F : ℕ → ℕ → ℕ → ℕ := fun c s h =>
    cdv (entRev16 3 s h (q - s - h) (w0 s c) (fun x j k' => U1G (min x 8) (x - min x 8 + j) k') 0) (4 * q + 32)
  have hR0 : (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c =>
      newE (rdRevE0 q (2 ^ 313 - 1)) 3 (fun s c x e => pkD 313 16 (w0 s c x e))
        (fun c b h => pack 313 66 (pad15Fun (U1G c b h))) (q - h - o) c h o) =
      rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => U0F c (q - h - o) h := by
    refine rl_congr rfl fun h hh => rl_congr rfl fun o ho => rl_congr rfl fun c hc => ?_
    have hsq : q - h - o + h + o = q := by clear hM1 hM0; omega
    have hle : q - h - o ≤ q := by clear hM1 hM0; omega
    have hN := newE_rev0_eq (t := 3) (κ := fun s c x e => pkD 313 16 (w0 s c x e)) (by norm_num) hsq hM0
      (hK0.mass (q - h - o) hle c hc) (fun _ _ _ => rfl) hU1G_le
    rw [hN]; unfold U0F; congr 2; clear hM1 hM0; omega
  rw [hR0, startO13_eq U0F] at hchk
  -- Extract the verified `ble` inequality
  have hble : (((TP 1 (if Nat.beq k 0 then 7 else 15) (if Nat.beq k 0 then 8 else 16))^[q] (U0F 0)) 0 0) * 2 ^ 155 ≤
      o13B k q * (if Nat.beq k 0 then 16 else 32) ^ q := by
    by_contra hlt
    have hbf : Nat.ble ((((TP 1 (if Nat.beq k 0 then 7 else 15) (if Nat.beq k 0 then 8 else 16))^[q] (U0F 0)) 0 0) * 2 ^ 155)
        (o13B k q * (if Nat.beq k 0 then 16 else 32) ^ q) = false :=
      Bool.eq_false_iff.mpr fun ht => hlt (Nat.le_of_ble_eq_true ht)
    rw [if_neg (by rw [hbf]; decide)] at hchk
    omega
  -- Step 4: Chain model bounds `BdRevMid -> BdRev1 -> BdRev0 -> start_gen`!
  have hBmid : BdRevMid I k 11 UmidG := fun p t l u hu => by
    have h := roundsRevMid_ok hk hI hq 11 p t l u hu
    have h1 : (clA p t).card ≤ (clG p t).card := card_le_card (clA_sub p t)
    have h2 : (clG p t).card ≤ (clL p t).card := card_le_card (clG_sub p t)
    have h3 : (clL p t).card ≤ q := hI ▸ card_le_univ _
    refine h.trans (le_of_eq ?_)
    unfold UmidG; rw [if_pos (by omega)]
  have hB1 : BdRev1 I k U1G := fun p t hp ht l π u hu => by
    have h := bdRev1_ok hI hlw1 hK1.top hBmid p t hp ht l π u hu
    have h1 := card3 (sub32 (c := 4) (by norm_num) p t)
    have h2 := card_oM hp ht
    have h3 : (oM p t).card ≤ (cm 32 p t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
    refine h.trans (le_of_eq ?_)
    unfold U1G; rw [if_pos (by omega)]
  have hB0 : ∀ ng, ng ≤ 32 → BdRev0 I k ng 1 (U0F 0) := fun ng hng =>
    bdRev0_ok hI hng (Or.inl rfl) hlw0 hK0.top hB1
  -- Case split on `k = 0` (`ng = 16, bW = 7, cW = 8`) vs `k = 1` (`ng = 32, bW = 15, cW = 16`)
  have hng_case : ∀ (ng n2 n3 : ℕ), NG ng n2 n3 →
      (((TP 1 n2 n3)^[q] (U0F 0)) 0 0) * 2 ^ 155 ≤ o13B k q * ng ^ q →
      ∀ (tw : Fin ng) (te : Fin 1) (l0 l : L16) (π : Pth 11),
        o13Start I k ng 1 tw te l0 l π ≤ (o13B k q : ℚ) / 2 ^ 320 := fun ng n2 n3 hng hbound tw te l0 l π => by
    have ne : NeZero ng := ⟨hng.pos.ne'⟩
    have hs := start_gen (I := I) 1 n2 tw (fun s h => (U0F 0 s h : ℚ)) (hng.a tw) (hng.b tw)
    have e3 : ((ng : ℚ) - (1 : ℕ) - n2) = n3 := by rw [← hng.c]; push_cast; ring
    rw [hI, e3, TP_mean _ _ _ _ hng.pos.ne'] at hs
    have hle1 : o13Start I k ng 1 tw te l0 l π * 2 ^ 165 ≤ (((TP 1 n2 n3)^[q] (U0F 0)) 0 0 : ℚ) / (ng : ℚ) ^ q := by
      rw [← hs]; unfold o13Start; rw [← umean_mul_right]
      exact umean_mono fun w => hB0 ng hng.le w tw te l0 l π
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℚ) ^ 320 = 2 ^ 165 * 2 ^ 155 := by rw [← pow_add]
    rw [hpow, ← mul_assoc]
    calc o13Start I k ng 1 tw te l0 l π * 2 ^ 165 * 2 ^ 155
        ≤ (((TP 1 n2 n3)^[q] (U0F 0)) 0 0 : ℚ) / (ng : ℚ) ^ q * 2 ^ 155 :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = ((((TP 1 n2 n3)^[q] (U0F 0)) 0 0 * 2 ^ 155 : ℕ) : ℚ) / (ng : ℚ) ^ q := by push_cast; ring
      _ ≤ ((o13B k q * ng ^ q : ℕ) : ℚ) / (ng : ℚ) ^ q :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbound) (by positivity)
      _ = (o13B k q : ℚ) := by
          have hng0 : (ng : ℚ) ≠ 0 := by exact_mod_cast hng.pos.ne'
          push_cast
          exact mul_div_cancel_right₀ _ (pow_ne_zero q hng0)
  rcases (show k = 0 ∨ k = 1 by clear hM1 hM0; omega) with rfl | rfl
  · simp only [Nat.beq_eq.mpr rfl, ↓reduceIte] at hble ⊢
    exact hng_case 16 7 8 ng16 hble
  · simp only [show Nat.beq 1 0 = false by rfl, Bool.false_eq_true, ↓reduceIte] at hble ⊢
    exact hng_case 32 15 16 ng32 hble

theorem o13RunQ_sound {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ}
    (hk : k < 2) (hI : Fintype.card I = q) (hq8 : 8 ≤ q) (hq : q ≤ 28)
    (hrun : o13RunQ k q = 1) :
    ∀ (tw : Fin (if k = 0 then 16 else 32)) (te : Fin 1) (l0 l : L16) (π : Pth 11),
      o13Start I k (if k = 0 then 16 else 32) 1 tw te l0 l π ≤ (o13B k q : ℚ) / 2 ^ 320 := by
  have hlen0 : (o13Init (if k = 0 then V13_0 else V13_1) q).length = 9 := by
    unfold o13Init; simp [rl]; omega
  obtain ⟨Vm, hlenm, hVm, hiter⟩ := iterMid_eq_len hk hq8 hq 11 0 (by omega) _ hlen0 (o13Init_rep hk hq)
  have hVeq : (if Nat.beq k 0 then V13_0 else V13_1) = (if k = 0 then V13_0 else V13_1) := by
    by_cases h : k = 0 <;> simp [h]
  unfold o13RunQ at hrun
  simp only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq, hVeq] at hrun
  rw [hiter] at hrun
  exact o13Tail_sound hk hI hq8 hq hlenm hVm (by
    simpa only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] using hrun)

theorem o13Halves_sound {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ} {M : List (List (List ℕ))}
    (hk : k < 2) (hI : Fintype.card I = q) (hq8 : 8 ≤ q) (hq : q ≤ 28)
    (h1 : o13Half1 k q M = 1) (h2 : o13Half2 k q M = 1) :
    ∀ (tw : Fin (if k = 0 then 16 else 32)) (te : Fin 1) (l0 l : L16) (π : Pth 11),
      o13Start I k (if k = 0 then 16 else 32) 1 tw te l0 l π ≤ (o13B k q : ℚ) / 2 ^ 320 := by
  have hlen0 : (o13Init (if k = 0 then V13_0 else V13_1) q).length = 9 := by
    unfold o13Init; simp [rl]; omega
  obtain ⟨Vm6, hlen6, hVm6, hiter6⟩ := iterMid_eq_len hk hq8 hq 6 0 (by omega) _ hlen0 (o13Init_rep hk hq)
  have hVeq : (if Nat.beq k 0 then V13_0 else V13_1) = (if k = 0 then V13_0 else V13_1) := by
    by_cases h : k = 0 <;> simp [h]
  unfold o13Half1 at h1
  simp only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq, hVeq] at h1
  rw [hiter6] at h1
  have hMeq : Vm6 = M := eq3_ok (bN_ok h1)
  subst hMeq
  obtain ⟨Vm11, hlen11, hVm11, hiter5⟩ := iterMid_eq_len hk hq8 hq 5 6 (by omega) _ hlen6 hVm6
  unfold o13Half2 at h2
  simp only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at h2
  rw [hiter5] at h2
  exact o13Tail_sound hk hI hq8 hq hlen11 hVm11 (by
    simpa only [force_eq, force2_eq, force3_eq, nat_shl, one_mul, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] using h2)

/-- **Top-level certified Round-13 split bound for all `k ∈ {0, 1}` and `q ∈ [13..28]`.** -/
theorem o13Start_bound {I : Type} [Fintype I] [DecidableEq I] {k q : ℕ}
    (hk : k < 2) (h13 : 13 ≤ q) (hq : q ≤ 28) (hI : Fintype.card I = q) :
    ∀ (tw : Fin (if k = 0 then 16 else 32)) (te : Fin 1) (l0 l : L16) (π : Pth 11),
      o13Start I k (if k = 0 then 16 else 32) 1 tw te l0 l π ≤ (o13B k q : ℚ) / 2 ^ 320 := by
  have hk_cases : k = 0 ∨ k = 1 := by omega
  have hq_cases :
      q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨
      q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 26 ∨ q = 27 ∨ q = 28 := by omega
  rcases hk_cases with rfl | rfl
  · rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_13
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_14
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_15
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_16
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_17
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_18
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_19
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_20
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_21
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_0_22
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_23 PWO13.chk2_0_23
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_24 PWO13.chk2_0_24
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_25 PWO13.chk2_0_25
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_26 PWO13.chk2_0_26
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_27 PWO13.chk2_0_27
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_0_28 PWO13.chk2_0_28
  · rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_13
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_14
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_15
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_16
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_17
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_18
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_19
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_20
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_21
    · exact o13RunQ_sound hk hI (by omega) hq PWO13.chk_1_22
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_23 PWO13.chk2_1_23
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_24 PWO13.chk2_1_24
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_25 PWO13.chk2_1_25
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_26 PWO13.chk2_1_26
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_27 PWO13.chk2_1_27
    · exact o13Halves_sound hk hI (by omega) hq PWO13.chk1_1_28 PWO13.chk2_1_28

end PWO13_Thy

