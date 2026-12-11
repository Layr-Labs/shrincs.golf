import ShrincsGolfCandidate.S2795.PathReal
import ShrincsGolfCandidate.S2795.PathFin
/-! # From the model to `PathLe` (`PathLink.lean`) -/
set_option maxRecDepth 100000
namespace P512F
set_option linter.unusedSectionVars false
open P512E hiding ownT cn8 ind_all
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm funProdEquiv)
open ShrincsGolfCandidate.S2795 (Choice owner roundL roundN child pathCov ofPath PathLe card_choice)
open ShrincsGolfCandidate.S2795.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S (Owner Leaf Wd Tape pre load frc clA shift scQ instTape sA)
open P512L (ownT ownT_inj ownT_child SigL cL lst)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Middle rounds of a choice -/
def tp : (k r : ℕ) → Choice → Tape k
  | 0, _, _ => ()
  | k + 1, r, c => ((lf8 c r, wd2 c r), tp k (r + 1) c)
def tpP : (k r : ℕ) → Choice → P512S.Pth k
  | 0, _, _ => ()
  | k + 1, r, c => (lf8 c r, tpP k (r + 1) c)
/-- Owner after `k` middle rounds. -/
def endO : (k : ℕ) → Owner → Tape k → Owner
  | 0, o, _ => o
  | k + 1, o, h => endO k (shift o h.1.1) h.2
def endP : (k : ℕ) → Owner → P512S.Pth k → Owner
  | 0, o, _ => o
  | k + 1, o, l => endP k (shift o l.1) l.2
theorem load_end : ∀ (k : ℕ) (p : I → Owner) (t : Owner) (l : P512S.Pth k) (h : I → Tape k), load k p t l h = (clA (fun i => endO k (p i) (h i)) (endP k t l)).card
  | 0, _, _, _, _ => rfl
  | k + 1, p, t, l, h => load_end k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2
theorem own_step (U : ℕ) (c : Choice) {r : ℕ} (h : 2 ≤ r) (h' : r < 14) : shift (ownT (owner U c r)) (lf8 c r) = ownT (owner U c (r + 1)) := by
  rw [← ownT_child h h', lf8_val h h', owner_succ U c (by omega)]; rfl
theorem end_real (U : ℕ) (c : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → endO k (ownT (owner U c r)) (tp k r c) = ownT (owner U c 14) ∧ endP k (ownT (owner U c r)) (tpP k r c) = ownT (owner U c 14)
  | 0, r, _, h => by rw [add_zero] at h; subst h; exact ⟨rfl, rfl⟩
  | k + 1, r, h2, h => by
    have := end_real U c k (r + 1) (by omega) (by omega)
    rw [← own_step U c h2 (by omega)] at this
    exact this
theorem pre_real {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) (T : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 →
    pre k (fun i => ownT (owner U (H i) r)) (ownT (owner U T r)) (tpP k r T) (fun i => tp k r (H i)) = ∏ j ∈ range k, rs U H (owner U T (r + j)) (T.leaf (r + j)) (r + j)
  | 0, _, _, _ => rfl
  | k + 1, r, h2, h => by
    have ih := pre_real hU H T k (r + 1) (by omega) (by omega)
    have f := rs2 hU H ((owner_lt hU T).2.2 r) h2 (by omega) (lf8 T r)
    rw [lf8_val h2 (by omega)] at f
    rw [prod_range_succ', mul_comm]
    simp only [← own_step U _ h2 (show r < 14 by omega)] at ih
    refine Eq.trans (congrArg₂ (· * ·) f ih) ?_
    exact congrArg _ (prod_congr rfl fun j _ => by rw [show r + 1 + j = r + (j + 1) by omega])

/-! ### A choice as model data -/
/-- Case data: `U = ng * g` first owners, each `m` times among the 64. -/
structure Cs (U m ng g : ℕ) : Prop where
  u : U = 16 ∨ U = 32 ∨ U = 64
  e : (m = 4 ∧ ng = 16 ∧ g = 1 ∧ U = 16) ∨ (m = 2 ∧ ng = 32 ∧ g = 1 ∧ U = 32) ∨ (m = 1 ∧ ng = 32 ∧ g = 2 ∧ U = 64)
theorem Cs.lt {U m ng g : ℕ} (h : Cs U m ng g) (x : ℕ) : x % U % 32 < ng ∧ x % U / 32 < g ∧ (x < 64 → x / U < m) := by
  rcases h.e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
variable {U m ng g k : ℕ}
abbrev Dt (ng g k : ℕ) : Type := Fin ng × L16 × (Fin g × Om0) × ((L16 × Om1) × Tape k) × SigL
def dw (h : Cs U m ng g) (c : Choice) : Fin ng := ⟨c.u.val % U % 32, (h.lt _).1⟩
def de (h : Cs U m ng g) (c : Choice) : Fin g := ⟨c.u.val % U / 32, (h.lt _).2.1⟩
def dat (h : Cs U m ng g) (k : ℕ) (c : Choice) : Dt ng g k := (dw h c, lf16 c 0, (de h c, wd0 c), ((lf16 c 1, wd1 c), tp k 2 c), lst c)
theorem tp_inj {c c' : Choice} : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → tp k r c = tp k r c' → ∀ s, r ≤ s → s < 14 → c.leaf s = c'.leaf s ∧ wd2 c s = wd2 c' s
  | 0, _, _, h, _, s, hs, hs' => by omega
  | k + 1, r, h2, h, e, s, hs, hs' => by
    have e1 : ((lf8 c r, wd2 c r), tp k (r + 1) c) = ((lf8 c' r, wd2 c' r), tp k (r + 1) c') := e
    simp only [Prod.mk.injEq] at e1
    rcases Nat.eq_or_lt_of_le hs with rfl | hs
    · exact ⟨by rw [← lf8_val h2 hs', ← lf8_val h2 hs', e1.1.1], e1.1.2⟩
    · exact tp_inj k (r + 1) (by omega) (by omega) e1.2 s hs hs'
theorem card_tape : ∀ k, Fintype.card (Tape k) = 376 ^ k
  | 0 => rfl
  | k + 1 => by
    have e : Fintype.card (Tape (k + 1)) = Fintype.card ((Leaf × Wd) × Tape k) := rfl
    rw [e, Fintype.card_prod, Fintype.card_prod, P512S.card_wd, Fintype.card_fin, card_tape k, pow_succ]; ring
theorem dat_bij (h : Cs U m ng g) (hk : 2 + k = 14) : Function.Bijective fun c : Choice => ((⟨c.u.val / U, (h.lt _).2.2 c.u.isLt⟩ : Fin m), dat h k c) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun c c' e => ?_, ?_⟩
  · simp only [dat, dw, de, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨e1, e2, l0, ⟨e3, w0⟩, ⟨⟨l1, w1⟩, t⟩, la⟩ := e
    have hu : c.u.val = c'.u.val := by
      rcases h.u with rfl | rfl | rfl <;> omega
    have t' := tp_inj k 2 le_rfl hk t
    have v16 : ∀ (c : Choice) r, r < 2 → (lf16 c r).val = c.leaf r := fun c r hr => Nat.mod_eq_of_lt (by have := leaf_lt c r; rwa [show roundL r = 4 from if_pos hr] at this)
    have lf : ∀ r : Fin 15, c.lf r = c'.lf r ∧ c.wd r = c'.wd r := fun r => by
      rcases lt_or_ge r.val 14 with h14 | h14
      · rcases lt_or_ge r.val 2 with h2 | h2
        · have : r = 0 ∨ r = 1 := by rcases r with ⟨r, hr⟩; simp only [Fin.ext_iff]; change r = 0 ∨ r = 1; simp only at h2; omega
          rcases this with rfl | rfl
          · refine ⟨Fin.ext ?_, W0_inj w0⟩
            rw [← leaf_eq, ← leaf_eq]; exact (v16 c 0 (by omega)).symm.trans ((congrArg Fin.val l0).trans (v16 c' 0 (by omega)))
          · refine ⟨Fin.ext ?_, W1_inj w1⟩
            rw [← leaf_eq, ← leaf_eq]; exact (v16 c 1 (by omega)).symm.trans ((congrArg Fin.val l1).trans (v16 c' 1 (by omega)))
        · obtain ⟨a, b⟩ := t' r.val h2 h14
          refine ⟨Fin.ext (by rw [← leaf_eq, ← leaf_eq]; exact a), ?_⟩
          unfold wd2 at b
          rw [dif_pos ⟨h2, h14⟩, dif_pos ⟨h2, h14⟩] at b
          exact Fin.cast_injective _ (W2_inj b)
      · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
        have := Prod.mk.inj la
        exact ⟨Fin.cast_injective _ this.1, Fin.cast_injective _ this.2⟩
    obtain ⟨u, l, w⟩ := c
    obtain ⟨u', l', w'⟩ := c'
    simp only [Choice.mk.injEq]
    exact ⟨Fin.ext hu, funext fun r => (lf r).1, funext fun r => (lf r).2⟩
  · have c : Fintype.card (Fin m × Dt ng g k) = m * (ng * (16 * ((g * 173) * (((16 * 167) * 376 ^ k) * (4 * 143))))) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_tape k, card0, card1]
      simp only [Fintype.card_prod, Fintype.card_fin]
    obtain rfl : k = 12 := by omega
    rw [card_choice, c]
    rcases h.e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

theorem um_fp {A B : Type} [Fintype A] [Fintype B] (F : (I → A × B) → ℚ) : umean (I → A × B) F = umean (I → A) fun a => umean (I → B) fun b => F fun i => (a i, b i) := by
  rw [← umean_equiv (funProdEquiv I A B).symm, umean_prod]; rfl
/-- The mean over choices as a mean over model data. -/
theorem um_dat (h : Cs U m ng g) (hk : 2 + k = 14) (F : (I → Dt ng g k) → ℚ) : umean (I → Choice) (fun H => F fun i => dat h k (H i)) =
    umean (I → Fin ng) fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => umean (I → SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i) := by
  have ne : Nonempty (I → Fin m) := ⟨fun _ => ⟨0, by rcases h.e with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num⟩⟩
  have e := umean_equiv (Equiv.piCongrRight fun _ : I => Equiv.ofBijective _ (dat_bij h hk)) fun x => F fun i => (x i).2
  refine e.trans ?_
  rw [um_fp]
  refine (umean_const (I → Fin m) (umean (I → Dt ng g k) F)).trans ?_
  simp only [um_fp (I := I), umean_prod]

/-! ### Value of a path -/
variable [NeZero U]
/-- Score of the path `p` under the signatures `H`: rounds 0 to 13, and the owner load of the last one. -/
noncomputable def scH (h : Cs U m ng g) (k : ℕ) (H : I → Choice) (p : ShrincsGolfCandidate.S2795.Pth U) : ℕ :=
  S0 ls scQ (fun i => dw h (H i)) (dw h (pT p)) (de h (pT p)) (lf16 (pT p) 0) (lf16 (pT p) 1) (tpP k 2 (pT p)) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i))

theorem v16 (c : Choice) {r : ℕ} (hr : r < 2) : (lf16 c r).val = c.leaf r := Nat.mod_eq_of_lt (by have := leaf_lt c r; rwa [show roundL r = 4 from if_pos hr] at this)
theorem own1 (h : Cs U m ng g) (c : Choice) : nx (dw h c).val (lf16 c 0) = owner U c 1 := by
  rw [owner_succ U c (by omega)]
  unfold nx; rw [v16 c (by omega)]
  change (c.u.val % U % 32 * 16 + _) % 512 = (c.u.val % U * 2 ^ 4 + _) % 512; omega
theorem own2' (U : ℕ) (c : Choice) : nxO (owner U c 1) (lf16 c 1) = ownT (owner U c 2) := by
  have e : nx (owner U c 1) (lf16 c 1) = owner U c 2 := by
    rw [owner_succ U c (by omega)]; unfold nx; rw [v16 c (by omega)]; rfl
  unfold nxO; rw [e]; rfl
theorem own2 (h : Cs U m ng g) (c : Choice) : nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1) = ownT (owner U c 2) := by rw [own1 h c, own2']
theorem X0_real (h : Cs U m ng g) (hk : 2 + k = 14) (L : ℕ → ℚ) (μ : ℕ) (H : I → Choice) (T : Choice) :
    X0 L μ (fun i => dw h (H i)) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i)) =
      (∏ r ∈ range 14, rs U H (owner U T r) (T.leaf r) r) ^ μ * L (clA (fun i => ownT (owner U (H i) 14)) (ownT (owner U T 14))).card := by
  have a0 : ∀ c, ow0' (dw h c) (de h c) = owner U c 0 := fun c => by
    change c.u.val % U % 32 + 32 * (c.u.val % U / 32) = c.u.val % U; omega
  unfold X0 X1 X2
  simp only [a0, own1 h, own2' U]
  rw [rs0, rs1, v16 T (by omega), v16 T (by omega), pre_real h.u H T k 2 le_rfl hk, load_end, (end_real U T k 2 le_rfl hk).2]
  simp only [(end_real U _ k 2 le_rfl hk).1]
  have e : ∏ r ∈ range 14, rs U H (owner U T r) (T.leaf r) r = rs U H (owner U T 0) (T.leaf 0) 0 * (rs U H (owner U T 1) (T.leaf 1) 1 * ∏ j ∈ range k, rs U H (owner U T (2 + j)) (T.leaf (2 + j)) (2 + j)) := by
    rw [← hk, prod_range_add, prod_range_succ, prod_range_one, mul_assoc]
  rw [e, mul_pow, mul_pow]; ring

/-- **One moment of `pathCov`** over the signatures whose score satisfies `P`. -/
theorem mom_real (h : Cs U m ng g) (hk : 2 + k = 14) {L : ℕ → ℚ} {μ : ℕ} (hL : ∀ (p : I → Owner) (t : Owner), umean (I → SigL) (fun s => cL p t s ^ μ) = L (clA p t).card) {P : ℕ → Prop} {B : ℚ} (hB : MB I ls L scQ μ k ng g P B)
    (p : ShrincsGolfCandidate.S2795.Pth U) : umean (I → Choice) (fun H => if P (scH h k H p) then pathCov U (Set.range H) p ^ μ else 0) ≤ B := by
  set T := pT p with hT
  -- as a function of the model data
  let X : (I → Dt ng g k) → (ℕ → ℚ) → ℚ := fun D L => if P (S0 ls scQ (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2)) then
    X0 L μ (fun i => (D i).1) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => (D i).2.1) (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.1.1, fun i => (D i).2.2.2.1.2) else 0
  let eo : Dt ng g k → Owner := fun d => endO k (nxO (nx d.1.val d.2.1) d.2.2.2.1.1.1) d.2.2.2.1.2
  let tO : Owner := endP k (nxO (nx (dw h T).val (lf16 T 0)) (lf16 T 1)) (tpP k 2 T)
  let F : (I → Dt ng g k) → ℚ := fun D => X D (fun _ => 1) * cL (fun i => eo (D i)) tO (fun i => (D i).2.2.2.2) ^ μ
  have e0 : ∀ c, endO k (nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tp k 2 c) = ownT (owner U c 14) ∧ endP k (nxO (nx (dw h c).val (lf16 c 0)) (lf16 c 1)) (tpP k 2 c) = ownT (owner U c 14) := fun c => by
    rw [own2 h c]; exact end_real U c k 2 le_rfl hk
  have e1 : ∀ H : I → Choice, (if P (scH h k H p) then pathCov U (Set.range H) p ^ μ else 0) = F fun i => dat h k (H i) := fun H => by
    have x := X0_real h hk (fun _ => 1) μ H T
    have c : cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) = rL14 H p := by
      unfold rL14
      exact congrArg₂ (fun a b => cL a b fun i => lst (H i)) (funext fun i => (e0 (H i)).1) (e0 T).2
    change _ = (if P (scH h k H p) then X0 (fun _ => 1) μ (fun i => dw h (H i)) (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T) (fun i => lf16 (H i) 0) (fun i => (de h (H i), wd0 (H i))) (fun i => (lf16 (H i) 1, wd1 (H i)), fun i => tp k 2 (H i)) else 0) * cL (fun i => eo (dat h k (H i))) tO (fun i => (dat h k (H i)).2.2.2.2) ^ μ
    rw [c, x, pathCov_eq, mul_pow, mul_one]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [umean_congr e1, um_dat h hk F]
  refine le_trans (le_of_eq ?_) (hB (dw h T) (de h T) (lf16 T 0) (lf16 T 1) (tpP k 2 T))
  refine umean_congr fun w => umean_congr fun r => umean_congr fun z => umean_congr fun θ => ?_
  simp only [F]
  refine (umean_mul_left (X (fun i => (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) fun _ => 1) fun s => cL (fun i => eo (w i, r i, z i, (θ.1 i, θ.2 i), (0, 0))) tO s ^ μ).trans ?_
  rw [hL]
  simp only [X]
  split_ifs
  · unfold X0 X1 X2; rw [load_end]; simp only [mul_one, mul_assoc]; rfl
  · rw [zero_mul]

/-- **One load**: both moments in the form of `PathLe`. -/
theorem path_of (h : Cs U m ng g) {q t : ℕ} {a b : ℚ} (hA : MB (Fin q) ls P512L.r1 scQ 1 12 ng g (fun z => z < t) a) (hB : MB (Fin q) ls P512L.r2 scQ 2 12 ng g (fun z => t ≤ z) b) : PathLe U q a b := by
  have ne : Nonempty (ShrincsGolfCandidate.S2795.Pth U) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne U)⟩, fun _ => ⟨0, by positivity⟩)⟩
  refine ⟨fun H p => scH h 12 H p < t, ?_, ?_⟩
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => a) fun p => ?_) (umean_const _ a).le)
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (mom_real h (k := 12) rfl (fun p t => by simp only [pow_one]; exact (P512L.r1_eq p t).symm) hA p)
    rw [pow_one]
  · refine (umean_comm _).le.trans (le_trans (umean_mono (g := fun _ => b) fun p => ?_) (umean_const _ b).le)
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (mom_real h (k := 12) rfl (fun p t => by simp only [sq]; exact P512L.lastP_same p t) hB p)
    by_cases c : scH h 12 H p < t
    · rw [if_pos c, if_neg (Nat.not_le.mpr c)]
    · rw [if_neg c, if_pos (Nat.not_lt.mp c)]

theorem c16 : Cs 16 4 16 1 := ⟨by norm_num, by norm_num⟩
theorem c32 : Cs 32 2 32 1 := ⟨by norm_num, by norm_num⟩
theorem c64 : Cs 64 1 32 2 := ⟨by norm_num, by norm_num⟩
/-- **One load, all three numbers of first owners**, from the kernel checks of `PathFin.lean`. -/
theorem path3 {q t t' t'' a a' a'' b b' b'' : ℕ} (A : Ld mA q t t' t'' a a' a'') (B : Ld mB q t t' t'' b b' b'') :
    PathLe 16 q ((a : ℚ) / 2 ^ 140) ((b : ℚ) / 2 ^ 165) ∧ PathLe 32 q ((a' : ℚ) / 2 ^ 140) ((b' : ℚ) / 2 ^ 165) ∧ PathLe 64 q ((a'' : ℚ) / 2 ^ 140) ((b'' : ℚ) / 2 ^ 165) := by
  obtain ⟨a1, a2, a3⟩ := A (I := Fin q) (Fintype.card_fin q)
  obtain ⟨b1, b2, b3⟩ := B (I := Fin q) (Fintype.card_fin q)
  have pA : ∀ t, Pm mA.p t = fun z => z < t := fun t => funext fun z => if_pos rfl
  have pB : ∀ t, Pm mB.p t = fun z => t ≤ z := fun t => funext fun z => if_neg one_ne_zero
  rw [pA] at a1 a2 a3
  rw [pB] at b1 b2 b3
  exact ⟨path_of c16 a1 b1, path_of c32 a2 b2, path_of c64 a3 b3⟩
end
end P512F
