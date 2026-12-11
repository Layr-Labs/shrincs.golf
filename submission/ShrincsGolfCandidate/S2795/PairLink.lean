import ShrincsGolfCandidate.S2795.PathLink
import ShrincsGolfCandidate.S2795.PairR0Load
/-! # From the pair model to `PairLe` (`PairLink.lean`)

`cov_real`: the coverage `cov0` of the model is `pathCov`, for every signature list and every path. `pair_real`: the sum in `PairLe` is the sum that `pair_load` bounds (equality, so no case of two targets is lost). -/
set_option maxRecDepth 100000
namespace P512P
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.S2795 (Choice owner roundL roundN child pathCov ofPath PairLe)
open ShrincsGolfCandidate.S2795.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S
open P512L (ownT ownT_inj ownT_child SigL cL lst)
open P512F (Cn W0 W1 W0_dg W1_dg W0_bij W1_bij rs rs2 um_bij lf16 lf8 lf8_val wd0 wd1 wd2 pT rL14 pathCov_eq own_step Cs dw de dat um_dat um_fp tp v16)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Rounds 0 and 1 -/
/-- One round with 16 leaves, for any coding `N` of the owners as numbers; `G` is the group. -/
theorem cn4 {O Om : Type} [DecidableEq O] (N : O → ℕ) (hN : Function.Injective N) (dg : Om → Fin 4 → ℕ) (p : I → O) (t : O) (G : Finset I) (hG : ∀ i, i ∈ G ↔ N (p i) % 32 = N t % 32) (M : Finset G) (hM : ∀ i, i ∈ M ↔ p i.val = t)
    (l : L16) (r : I → L16) (v : I → Om) (w : Om) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 4), dg (v i) j = dv i j) (h2 : ∀ j : Fin 4, dg w j = dk j) :
    ((∀ j : Fin 4, (∃ i : M, agree1 j l (r i.val.val) ∧ (¬ agree1 (j + 1) l (r i.val.val) ∨ dg w j ≤ dg (v i.val.val) j)) ∨ ∀ x : L16, agree1 j l x → ¬ agree1 (j + 1) l x → ∃ i : G, r i.val = x) ∧
      (M.Nonempty ∨ ∃ i : G, r i.val = l)) ↔ Cn 4 (N t) l (fun i => N (p i)) (fun i => (r i).val) dv dk := by
  have op : ∀ x : L16, (∃ i : G, r i.val = x) ↔ ∃ i, (N (p i) * 2 ^ 4 + (r i).val) % 512 = (N t * 2 ^ 4 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have := (hG i).mp hi
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, (hG i).mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : M, P i.val.val) ↔ ∃ i, N (p i) = N t ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, congrArg N ((hM _).mp hm), h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, (hG i).mpr (by rw [e])⟩, (hM _).mpr (hN e)⟩, h⟩
  unfold Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agree1 d l (r i) ∧ (¬ agree1 (d + 1) l (r i) ∨ dg w ⟨d, hd⟩ ≤ dg (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agree1 j l (r i) ∧ (¬ agree1 (j + 1) l (r i) ∨ dg w j ≤ dg (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · have := ow fun _ => True
    simp only [and_true] at this
    rw [← this]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, trivial⟩, fun ⟨i, _⟩ => ⟨i.val, i.2⟩⟩

variable {U m ng g k : ℕ} [NeZero U]
/-- First owner and round-1 owner of a choice in the model. -/
def ow0 (h : Cs U m ng g) (c : Choice) : Own0 ng g := (dw h c, de h c)
def N0 (t : Own0 ng g) : ℕ := t.1.val + 32 * t.2.val
def N1 (t : Own1 ng) : ℕ := t.1.val * 16 + t.2.val
theorem ng_le (h : Cs U m ng g) : ng ≤ 32 := by rcases h.e with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
theorem N0_inj (h : ng ≤ 32) : Function.Injective (N0 (ng := ng) (g := g)) := fun a b e => by
  have := a.1.isLt; have := b.1.isLt
  unfold N0 at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem N1_inj : Function.Injective (N1 (ng := ng)) := fun a b e => by
  have := a.2.isLt; have := b.2.isLt
  unfold N1 at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem N0_real (h : Cs U m ng g) (c : Choice) : N0 (ow0 h c) = owner U c 0 := by
  change c.u.val % U % 32 + 32 * (c.u.val % U / 32) = c.u.val % U; omega
theorem N1_real (h : Cs U m ng g) (c : Choice) : N1 (nx0 (ow0 h c) (lf16 c 0)) = owner U c 1 := by
  rw [← P512F.own1 h c]
  have := (dw h c).isLt; have := ng_le h; have := (lf16 c 0).isLt
  change (dw h c).val * 16 + (lf16 c 0).val = ((dw h c).val * 16 + (lf16 c 0).val) % 512; omega
theorem nx1_real (h : Cs U m ng g) (c : Choice) : nx1 (nx0 (ow0 h c) (lf16 c 0)) (lf16 c 1) = ownT (owner U c 2) := by
  have e : owner U c 2 = (owner U c 1 * 16 + (lf16 c 1).val) % 512 := by rw [owner_succ U c (by omega), v16 c (by omega)]; rfl
  rw [e, ← N1_real h c]
  have := (lf16 c 1).isLt; have := (lf16 c 0).isLt
  unfold nx1 N1 nx0 ownT
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  omega

theorem rd0 (h : Cs U m ng g) (H : I → Choice) (T : Choice) : frc0 (fun i => ow0 h (H i)) (ow0 h T) (lf16 T 0) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) = rs U H (owner U T 0) (T.leaf 0) 0 := by
  have hn := ng_le h
  unfold frc0 frZ0 rs
  rw [um_bij W0_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  refine (cn4 N0 (N0_inj hn) dig0 (fun i => ow0 h (H i)) (ow0 h T) (c0G _ _) (fun i => ?_) (own0 _ _) (fun i => by simp [own0]) (lf16 T 0) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (W0 k) (fun i d => (H i).digit 0 d) (dgt 0 k.val)
    (fun i j => (W0_dg _ j).trans (digit_eq (H i) 0 j).symm) fun j => W0_dg k j).trans ?_
  · have a := (ow0 h (H i)).1.isLt; have b := (ow0 h T).1.isLt
    simp only [c0G, mem_filter, mem_univ, true_and, N0, Fin.ext_iff]; omega
  · simp only [N0_real, v16 _ (show 0 < 2 by omega)]; rfl
theorem rd1 (h : Cs U m ng g) (H : I → Choice) (T : Choice) : frc1 (fun i => nx0 (ow0 h (H i)) (lf16 (H i) 0)) (nx0 (ow0 h T) (lf16 T 0)) (lf16 T 1) (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) = rs U H (owner U T 1) (T.leaf 1) 1 := by
  unfold frc1 frZ1 rs
  rw [um_bij W1_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  refine (cn4 N1 N1_inj dig1 (fun i => nx0 (ow0 h (H i)) (lf16 (H i) 0)) (nx0 (ow0 h T) (lf16 T 0)) (c1G _ _) (fun i => ?_) (own1 _ _) (fun i => by simp [own1]) (lf16 T 1) (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) (W1 k) (fun i d => (H i).digit 1 d) (dgt 1 k.val)
    (fun i j => (W1_dg _ j).trans (digit_eq (H i) 1 j).symm) fun j => W1_dg k j).trans ?_
  · have a := (nx0 (ow0 h (H i)) (lf16 (H i) 0)).2.isLt; have b := (nx0 (ow0 h T) (lf16 T 0)).2.isLt
    simp only [c1G, mem_filter, mem_univ, true_and, N1, Fin.ext_iff]; omega
  · simp only [N1_real, v16 _ (show 1 < 2 by omega)]; rfl

/-! ### Middle rounds and the last round -/
/-- Signatures and path of the rounds `r`, ..., 13 in the form of `cM`. -/
def tpM : (k r : ℕ) → (I → Choice) → TpM I (I → SigL) k
  | 0, _, H => fun i => lst (H i)
  | k + 1, r, H => (fun i => lf8 (H i) r, fun i => wd2 (H i) r, tpM k (r + 1) H)
def ptM : (k r : ℕ) → Choice → PtM k
  | 0, _, _ => ()
  | k + 1, r, c => (lf8 c r, ptM k (r + 1) c)
theorem cM_real (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) (T : Choice) : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 →
    cM cL k (fun i => ownT (owner U (H i) r)) (ownT (owner U T r)) (ptM k r T) (tpM k r H) =
      (∏ j ∈ range k, rs U H (owner U T (r + j)) (T.leaf (r + j)) (r + j)) * cL (fun i => ownT (owner U (H i) 14)) (ownT (owner U T 14)) fun i => lst (H i)
  | 0, r, _, h => by rw [add_zero] at h; subst h; rw [range_zero, prod_empty, one_mul]; rfl
  | k + 1, r, h2, h => by
    have ih := cM_real hU H T k (r + 1) (by omega) (by omega)
    have f := rs2 hU H ((owner_lt hU T).2.2 r) h2 (by omega) (lf8 T r)
    rw [lf8_val h2 (by omega)] at f
    rw [prod_range_succ', mul_comm (∏ _ ∈ _, _), mul_assoc]
    simp only [← own_step U _ h2 (show r < 14 by omega)] at ih
    refine Eq.trans (congrArg₂ (· * ·) f ih) ?_
    exact congrArg _ (congrArg (· * _) (prod_congr rfl fun j _ => by rw [show r + 1 + j = r + (j + 1) by omega]))

/-! ### A path in the model -/
/-- The path `p` in the model. -/
def mP (h : Cs U m ng g) (k : ℕ) (p : ShrincsGolfCandidate.S2795.Pth U) : Pth0 ng g k := (ow0 h (pT p), lf16 (pT p) 0, lf16 (pT p) 1, ptM k 2 (pT p))
/-- **The model covers what the scheme covers**: opened owners, sent leaves and the guard are all in `pathCov`. -/
theorem cov_real (h : Cs U m ng g) (hk : 2 + k = 14) (H : I → Choice) (p : ShrincsGolfCandidate.S2795.Pth U) :
    cov0 cL (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (fun i => lf16 (H i) 1, fun i => wd1 (H i), tpM k 2 H) (mP h k p) = pathCov U (Set.range H) p := by
  rw [pathCov_eq]
  unfold cov0 P512S.ext mP
  dsimp only
  simp only [nx1_real h]
  rw [rd0 h, rd1 h, cM_real h.u H (pT p) k 2 le_rfl hk]
  have e : ∀ f : ℕ → ℚ, ∏ r ∈ range 14, f r = f 0 * (f 1 * ∏ j ∈ range k, f (2 + j)) := fun f => by rw [← hk, prod_range_add, prod_range_succ, prod_range_one, mul_assoc]
  rw [e]; unfold rL14; ring

theorem card_ptM : ∀ k, Fintype.card (PtM k) = 8 ^ k
  | 0 => rfl
  | k + 1 => by
    have e : Fintype.card (PtM (k + 1)) = Fintype.card (Leaf × PtM k) := rfl
    rw [e, Fintype.card_prod, Fintype.card_fin, card_ptM k, pow_succ]; ring
theorem ptM_inj {c c' : Choice} : ∀ (k r : ℕ), 2 ≤ r → r + k = 14 → ptM k r c = ptM k r c' → ∀ s, r ≤ s → s < 14 → c.leaf s = c'.leaf s
  | 0, _, _, h, _, s, hs, hs' => by omega
  | k + 1, r, h2, h, e, s, hs, hs' => by
    have e1 : (lf8 c r, ptM k (r + 1) c) = (lf8 c' r, ptM k (r + 1) c') := e
    simp only [Prod.mk.injEq] at e1
    rcases Nat.eq_or_lt_of_le hs with rfl | hs
    · rw [← lf8_val h2 hs', ← lf8_val h2 hs', e1.1]
    · exact ptM_inj k (r + 1) (by omega) (by omega) e1.2 s hs hs'
theorem card_pth (U : ℕ) : Fintype.card (ShrincsGolfCandidate.S2795.Pth U) = U * 2 ^ 44 := by
  have c : ∀ r : Fin 14, roundL r.val = if r.val < 2 then 4 else 3 := by decide
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  simp only [Fintype.card_fin, c]
  simp [Fin.prod_univ_succ]
theorem card_pth0 (ng g k : ℕ) : Fintype.card (Pth0 ng g k) = ng * g * (16 * (16 * 8 ^ k)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_ptM]; simp only [Fintype.card_fin]
/-- Different paths of the scheme are different paths of the model, and the model has no others. -/
theorem mP_bij (h : Cs U m ng g) (hk : 2 + k = 14) : Function.Bijective (mP h k) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p p' e => ?_, ?_⟩
  · simp only [mP, Prod.mk.injEq] at e
    obtain ⟨e0, l0, l1, t⟩ := e
    have t' := ptM_inj k 2 le_rfl hk t
    have u0 : owner U (pT p) 0 = owner U (pT p') 0 := by rw [← N0_real h, ← N0_real h, e0]
    have u1 : ∀ p : ShrincsGolfCandidate.S2795.Pth U, owner U (pT p) 0 = p.1.val := fun p => by
      change p.1.val % 64 % U = _
      have := p.1.isLt
      rcases h.u with rfl | rfl | rfl <;> omega
    have lf : ∀ r : Fin 14, (pT p).leaf r = (pT p').leaf r := fun r => by
      rcases lt_or_ge r.val 2 with h2 | h2
      · rcases (show r.val = 0 ∨ r.val = 1 by omega) with e | e <;> rw [e]
        · rw [← v16 _ (by omega), ← v16 _ (by omega), l0]
        · rw [← v16 _ (by omega), ← v16 _ (by omega), l1]
      · exact t' r.val h2 r.isLt
    have l : ∀ (p : ShrincsGolfCandidate.S2795.Pth U) (r : Fin 14), (pT p).leaf r = (p.2 r).val := fun p r => by
      unfold pT Choice.leaf ofPath; simp only [dif_pos (show r.val < 15 by omega), dif_pos r.isLt]
    exact Prod.ext (Fin.ext (by rw [← u1, ← u1, u0])) (funext fun r => Fin.ext (by rw [← l, ← l, lf]))
  · rw [card_pth, card_pth0, show k = 12 by omega]
    rcases h.e with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> norm_num

/-! ### The signatures in the model -/
/-- Rounds 2 to 14 of the model data, read per round. -/
def rdT : (k : ℕ) → (I → Tape k) → (I → SigL) → TpM I (I → SigL) k
  | 0, _, s => s
  | k + 1, d, s => (fun i => (d i).1.1, fun i => (d i).1.2, rdT k (fun i => (d i).2) s)
theorem rdT_tp (H : I → Choice) : ∀ k r, rdT k (fun i => tp k r (H i)) (fun i => lst (H i)) = tpM k r H
  | 0, _ => rfl
  | k + 1, r => by
    change (_, _, rdT k (fun i => tp k (r + 1) (H i)) _) = (_, _, tpM k (r + 1) H)
    rw [rdT_tp H k (r + 1)]; rfl
theorem um_rdT : ∀ (k : ℕ) (F : TpM I (I → SigL) k → ℚ), umean (I → Tape k) (fun d => umean (I → SigL) fun s => F (rdT k d s)) = umean (TpM I (I → SigL) k) F
  | 0, F => by
    have : Nonempty (I → Tape 0) := ⟨fun _ => ()⟩
    exact umean_const (I → Tape 0) (umean (I → SigL) F)
  | k + 1, F => by
    have e1 := um_fp (I := I) (A := Leaf × Wd) (B := Tape k) fun d => umean (I → SigL) fun s => F (rdT (k + 1) d s)
    have e2 := umean_prod (A := I → Leaf) (B := (I → Wd) × TpM I (I → SigL) k) F
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [um_fp]
    refine umean_congr fun r => ?_
    rw [umean_prod]
    exact umean_congr fun v => um_rdT k fun h => F (r, v, h)

/-- **The sum in `PairLe` is the pair sum of the model.** -/
theorem pair_real (h : Cs U m ng g) (hk : 2 + k = 14) : umean (I → Choice) (fun H => umean (ShrincsGolfCandidate.S2795.Pth U) fun p => ∑ p', if p' = p then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') =
    umean (I → Own0 ng g) fun p => umean (I → L16) fun r => umean (I → Wd0) fun v => umean ((I → L16) × (I → Wd1) × TpM I (I → SigL) k) fun x =>
      umean (Pth0 ng g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v x t * cov0 cL p r v x t' := by
  let G : (I → Own0 ng g) → (I → L16) → (I → Wd0) → (I → L16) × (I → Wd1) × TpM I (I → SigL) k → ℚ := fun p r v x =>
    umean (Pth0 ng g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v x t * cov0 cL p r v x t'
  let F : (I → P512F.Dt ng g k) → ℚ := fun D => G (fun i => ((D i).1, (D i).2.2.1.1)) (fun i => (D i).2.1) (fun i => (D i).2.2.1.2)
    (fun i => (D i).2.2.2.1.1.1, fun i => (D i).2.2.2.1.1.2, rdT k (fun i => (D i).2.2.2.1.2) fun i => (D i).2.2.2.2)
  have b := mP_bij h hk
  have e : ∀ H : I → Choice, (umean (ShrincsGolfCandidate.S2795.Pth U) fun p => ∑ p', if p' = p then 0 else pathCov U (Set.range H) p * pathCov U (Set.range H) p') = F fun i => dat h k (H i) := fun H => by
    change _ = G (fun i => ow0 h (H i)) (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (fun i => lf16 (H i) 1, fun i => wd1 (H i), rdT k (fun i => tp k 2 (H i)) fun i => lst (H i))
    rw [rdT_tp]
    refine Eq.trans ?_ (um_bij b _).symm
    refine umean_congr fun p => ?_
    rw [← (Equiv.ofBijective _ b).sum_comp]
    refine sum_congr rfl fun p' _ => ?_
    simp only [Equiv.ofBijective_apply, b.1.eq_iff, cov_real h hk]
  rw [umean_congr e, um_dat h hk F]
  -- order of the means
  have s1 : ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℚ), (umean A fun a => umean B fun b => umean C fun c => f a b c) = umean B fun b => umean A fun a => umean C fun c => f a b c := fun A B C _ _ _ f =>
    ShrincsGolfCandidate.M167_2832.OccDPBridge.umean_comm _
  have e3 : ∀ (w : I → Fin ng) (r : I → L16) (z : I → Fin g × Wd0), (umean (P512E.Th1 I k) fun θ => umean (I → SigL) fun s => F fun i => (w i, r i, z i, (θ.1 i, θ.2 i), s i)) =
      umean ((I → L16) × (I → Wd1) × TpM I (I → SigL) k) (G (fun i => (w i, (z i).1)) r fun i => (z i).2) := fun w r z => by
    rw [umean_prod, um_fp, umean_prod]
    refine umean_congr fun a => ?_
    rw [umean_prod]
    exact umean_congr fun c => um_rdT k fun x => G (fun i => (w i, (z i).1)) r (fun i => (z i).2) (a, c, x)
  refine (umean_congr fun w => umean_congr fun r => umean_congr fun z => e3 w r z).trans ?_
  rw [um_fp]
  refine umean_congr fun w => ?_
  refine Eq.trans (umean_congr fun r => um_fp _) ?_
  exact s1 _ _ _ _

/-- `PairLe` from the pair sum of the model. -/
theorem pairLe_model (h : Cs U m ng g) {q : ℕ} {B : ℚ} (hB : pairSum (I := Fin q) ng g 12 cL ≤ B) : PairLe U q B := by
  rw [pairSum_paths, ← pair_real h (k := 12) rfl] at hB
  unfold PairLe ShrincsGolfCandidate.S2795.avgSig
  refine le_trans (le_of_eq ?_) hB
  unfold umean ShrincsGolfCandidate.S2795.umean
  refine congrArg (· / _) (sum_congr rfl fun H _ => congrArg (· / _) (sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_))
  congr
end
end P512P
