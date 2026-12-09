import ShrincsGolfCandidate.Match.UnsentTab1
import ShrincsGolfCandidate.Match.UnsentBudJoint

/-!
# Joint search cost: tables to whole calls (`UnsentTab2.lean`)

`MoU_rt`: a kernel check `rtU` for the tables of the two halves bounds the moment of the joint search. `joint_tab`: the same for tree `l` of the signer, as the field `joint` of
`Tables` (`UnsentBudGen.lean`). `fts_tab`: for the few-time top, as the field `fts`. The numbers of a tree are one `Jn`.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp Cost

/-- More entries, less chance that no pair is accepted. -/
theorem sv_anti {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : sv R y n' m' ≤ sv R y n m := by
  classical
  have pull : ∀ {a a' : ℕ} (h : a ≤ a') (F : (Fin a → R) → ℝ), (𝔼 g : Fin a' → R, F fun i => g (Fin.castLE h i)) = 𝔼 g, F g := fun h F =>
    ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) _ (Fin.castLE_injective h) F
  unfold sv
  rw [ex_prod, ex_prod, ← pull hn]
  refine ex_le_ex fun f => ?_
  rw [← pull hm]
  refine ex_le_ex fun g => pow_le_pow_of_le_one (by linarith) (by linarith) ?_
  refine card_le_card_of_injOn (fun p => (Fin.castLE hn p.1, Fin.castLE hm p.2)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simpa using hp
  · exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h)) (Fin.castLE_injective hm (congrArg Prod.snd h))

section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {Acc : V → Bool}

/-- **The checker is sound**: `A` and `D` bound the moments of the two halves, as `kind_ok` gives them. -/
theorem MoU_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v, if Acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt) {C : ℕ} {l r : Shp} (hb : Bal fun v => res J.b (π v)) (hc : l.cap = r.cap) (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd π res z l A) (bD : Bd π res z r D) : MoU π res Acc z (join J.b C l r) ≤ J.R / S := by
  have g := J.good (Bool.and_eq_true_iff.1 h).1 hz ha hn rfl rfl
  have x0 : (0 : ℝ) ≤ (J.B : ℝ) / Tt := by positivity
  have anti : ∀ s t, s ≤ t → sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((t + 1) / 2) (t / 2) ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2) :=
    fun s t h => sv_anti g.y0.le g.y1 (by omega) (by omega)
  have s1 : ∀ n m, 0 ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) n m := fun n m => expect_nonneg fun _ _ => pow_nonneg (by linarith [g.y1]) _
  obtain ⟨⟨lA, lD⟩, key⟩ := rtU_ok h hz ha hn rfl rfl mA mD (P := fun s => sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2))
    (le_of_eq (by simp [sv, cnt])) anti fun s hs => (sv_le g.y0.le g.y1 _ _ hs (r := ((2 ^ J.b : ℕ) : ℝ)) (by rw [Fintype.card_fin])).trans (le_of_eq rfl)
  refine MoU_tab hx x0 g.x1 hz rfl g.y0 hb hc mA mD (by omega) (by omega) bA bD _ (fun s _ => le_rfl) (le_trans ?_ key)
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_) _) (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)
  exact mul_nonneg (s1 _ _) (sub_nonneg.2 (cost_mono hz mA mD lA lD s (mem_range.1 hs)))
end

theorem errG_nn {κ : ℝ} (h : 0 ≤ κ) : ∀ s : Shp, 0 ≤ errG κ s
  | .tip _ => le_rfl
  | .join b n l r => add_nonneg (add_nonneg (errG_nn h l) (errG_nn h r)) (add_nonneg (pr_nonneg _) (by positivity))
end ShrincsGolfCandidate.Match

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.Match (errG)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le Jn rtU Bd Mon Tt)

/-- `TIMES` calls weigh at most `2 ^ 9`. -/
theorem zr_times : zr ^ 2097152 ≤ 2 ^ 9 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 9]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Joint search of tree `l`**, for every program `P` with at most the calls of `fullU` on a good hash, and never more than `capU l`: `h` and `hn` are the two kernel checks, `bA` and `bD` come from the tables of the two halves. `M` pays for short lists and twins (`errG_31`). -/
theorem joint_tab {l : Nat} (hl : l < 3) {za zn : ℕ} (ha : za ≤ zr * S) (hzn : zr * S ≤ zn) {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) (hB : J.B = K_HIT_144 * N_SKIP (l + 1))
    {n Y M : ℕ} {tl tr : Tr} (hj : htShape l = .join J.b n tl tr) (hc : (shp tl).cap = (shp tr).cap) (hC : (shp tl).cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd merkleNodeOf rsd zr (shp tl) A) (bD : Bd merkleNodeOf rsd zr (shp tr) D) (hS : 2 ^ 42 ≤ M) (hx : (htN l - 2) + Y < 2 ^ 17)
    (hn : Nat.ble (J.R + M) (pwL za 17 ((htN l - 2) + Y)) = true) (p : HTPos) (nds : List Node) (cr : Nat) (hcr : cr < htCarryT (l + 1))
    {β : Type} (P : OracleComp HashSpec β) (hP : ∀ h, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 →
      S2795.Scheme.compBlocks h P ≤ S2795.Scheme.compBlocks h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, S2795.Scheme.compBlocks h P ≤ capU l) (ch : S2795.Budgets.RCache) (h0 : ∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) : V zSign P ch ≤ zSign ^ ((htN l - 2) + Y) := by
  have hi := up_inj p hl nds
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  have z0 : (0 : ℝ) ≤ zr := zero_le_one.trans zr_one
  have g2 : zr ^ capU l ≤ 2 ^ 9 := (pow_le_pow_right₀ zr_one (capU_le l hl)).trans zr_times
  have e0 : 0 ≤ errG (1 / 2 ^ 126) (shp (htShape l)) := ShrincsGolfCandidate.Match.errG_nn (by positivity) _
  have hS' : (2 : ℝ) ^ 42 ≤ M := by exact_mod_cast hS
  have g3 : errG (1 / 2 ^ 126) (shp (htShape l)) * zr ^ capU l ≤ M / S := by
    refine (mul_le_mul (errG_31 hl) g2 (by positivity) (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right hS' S_pos.le))
    norm_num [S]
  have g4 : ((J.R + M : ℕ) : ℝ) ≤ zr ^ ((htN l - 2) + Y) * S := le_trans (Nat.cast_le.2 (Nat.le_of_ble_eq_true hn)) (pwL_le z0 ha 17 _ hx)
  have g5 : (J.R : ℝ) / S + M / S ≤ zr ^ ((htN l - 2) + Y) := by
    rw [← add_div, div_le_iff₀ S_pos, ← Nat.cast_add]; exact g4
  have hM : ShrincsGolfCandidate.Match.MoU merkleNodeOf rsd (accU (skipOK (l + 1)) (l + 1) cr) zr (shp (htShape l)) ≤ J.R / S := by
    rw [hj] at f3 ⊢
    refine ShrincsGolfCandidate.Match.MoU_rt h zr_one ha hzn ((mean_acc (by omega) hcr).trans ?_) f3.bal.1 hc hC mA mD bA bD
    rw [hB, hit, Tt]
    generalize K_HIT_144 * N_SKIP (l + 1) = B
    norm_num
  rw [zr_eq, ← ENNReal.ofReal_pow z0]
  clear hn
  generalize capU l = C at hh g3
  generalize htShape l = t at hj hi hP hM f1 f2 f3 g3 ⊢
  subst hj
  exact (V_unsent_le _ _ P hi f1 f2 f3 (fun h hg => (hP h hg).trans (searchU_lazy h _ (one_up p l nds) _ _ f2 hg)) hh (fresh_at h0 _ _) (fun _ => h0 ..) zr zr_one).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The few-time tops: at most `2 ^ 20` calls. -/
theorem capF_le : ∀ s < 3, capF s ≤ 1048576 := by decide +kernel

/-- `2 ^ 20` calls weigh at most `2 ^ 5`. -/
theorem zr_capF : zr ^ 1048576 ≤ 2 ^ 5 := by
  rw [zr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 5]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Joint search of the few-time top with `2 ^ (4 + s)` owners**, as `joint_tab`: for every program `P` with at most the calls of `fullU` on a good hash, and never more than
`capF s`. `M` pays for short lists and twins (`errG_fts_28`). -/
theorem fts_tab {s : Nat} (hs : s < 3) {za zn : ℕ} (ha : za ≤ zr * S) (hzn : zr * S ≤ zn) {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) (hB : J.B = K_HIT_144 * N_SKIP 0)
    {n Y M : ℕ} {tl tr : Tr} (hj : ftsShape (4 + s) = .join J.b n tl tr) (hc : (shp tl).cap = (shp tr).cap) (hC : (shp tl).cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd merkleNodeOf rsd zr (shp tl) A) (bD : Bd merkleNodeOf rsd zr (shp tr) D) (hS : 2 ^ 42 ≤ M) (hx : (2 * 2 ^ (4 + s) - 2) + Y < 2 ^ 17)
    (hn : Nat.ble (J.R + M) (pwL za 17 ((2 * 2 ^ (4 + s) - 2) + Y)) = true) (p : HTPos) (hp : p.sh = s) (tops : List (Node × Node)) (cr : Nat) (hcr : cr < htCarryT 0)
    {β : Type} (P : OracleComp HashSpec β) (hP : ∀ h, Gd h (ftsUp p tops) (ftsShape p.uLog) p.uLog 0 →
      S2795.Scheme.compBlocks h P ≤ S2795.Scheme.compBlocks h (fullU (ftsUp p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog))
    (hh : ∀ h, S2795.Scheme.compBlocks h P ≤ capF s) (ch : S2795.Budgets.RCache) (h0 : ∀ k i n a b, ch ((ftsUp p tops).ask k i n a b) = none) :
    V zSign P ch ≤ zSign ^ ((2 * 2 ^ (4 + s) - 2) + Y) := by
  have hu : p.uLog = 4 + s := by rw [← hp]; rfl
  have hi := fts_inj p tops
  rw [hu] at hP hi
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_fts (4 + s) (by omega) (by omega)).1
  have z0 : (0 : ℝ) ≤ zr := zero_le_one.trans zr_one
  have g2 : zr ^ capF s ≤ 2 ^ 5 := (pow_le_pow_right₀ zr_one (capF_le s hs)).trans zr_capF
  have e0 : 0 ≤ errG (1 / 2 ^ 126) (shp (ftsShape (4 + s))) := ShrincsGolfCandidate.Match.errG_nn (by positivity) _
  have hS' : (2 : ℝ) ^ 42 ≤ M := by exact_mod_cast hS
  have g3 : errG (1 / 2 ^ 126) (shp (ftsShape (4 + s))) * zr ^ capF s ≤ M / S := by
    refine (mul_le_mul (errG_fts_28 (by omega) (by omega)) g2 (by positivity) (by positivity)).trans (le_trans ?_ (div_le_div_of_nonneg_right hS' S_pos.le))
    norm_num [S]
  have g4 : ((J.R + M : ℕ) : ℝ) ≤ zr ^ ((2 * 2 ^ (4 + s) - 2) + Y) * S := le_trans (Nat.cast_le.2 (Nat.le_of_ble_eq_true hn)) (pwL_le z0 ha 17 _ hx)
  have g5 : (J.R : ℝ) / S + M / S ≤ zr ^ ((2 * 2 ^ (4 + s) - 2) + Y) := by
    rw [← add_div, div_le_iff₀ S_pos, ← Nat.cast_add]; exact g4
  have hM : ShrincsGolfCandidate.Match.MoU merkleNodeOf rsd (accU (skipOK 0) 0 cr) zr (shp (ftsShape (4 + s))) ≤ J.R / S := by
    rw [hj] at f3 ⊢
    refine ShrincsGolfCandidate.Match.MoU_rt h zr_one ha hzn ((mean_acc (by decide) hcr).trans ?_) f3.bal.1 hc hC mA mD bA bD
    rw [hB, hit, Tt]
    generalize K_HIT_144 * N_SKIP 0 = B
    norm_num
  rw [zr_eq, ← ENNReal.ofReal_pow z0]
  clear hn
  generalize capF s = C at hh g3
  generalize ftsShape (4 + s) = t at hj hi hP hM f1 f2 f3 g3 ⊢
  subst hj
  exact (V_unsent_le _ _ P hi f1 f2 f3 (fun h hg => (hP h hg).trans (searchU_lazy h _ (one_fts_up p tops) _ _ f2 hg)) hh (fresh_at h0 _ _) (fun _ => h0 ..) zr zr_one).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

end ShrincsGolfCandidate.S2769.BudU
