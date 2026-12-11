import ShrincsGolfCandidate.S2795.PathMid
import ShrincsGolfCandidate.S2795.PairLastReal
import ShrincsGolfCandidate.S2795.MeanRound
/-! # Covered share of a path, round by round (`PathReal.lean`)

`rs r`: share of the words of round `r` that the signatures `H` cover, for a target with owner `o` and leaf `l`. `pathCov_eq`: `pathCov` is the product of the rounds. -/
set_option maxRecDepth 100000
namespace P512F
open P512E hiding ownT cn8 ind_all
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod umean_equiv)
open ShrincsGolfCandidate.S2795 (Choice owner roundL roundN digitsOf child coveredAt coveredD coveredLast opened meets pathCov ofPath)
open ShrincsGolfCandidate.S2795.Mean (dgt owner_lt leaf_lt owner_succ leaf_eq digit_eq)
open P512S (Owner Leaf Wd dig agree covZ frZ frc ownM clG clA shift)
open P512L (ownT ownT_inj ownT_child)

/-! ### Words -/
def W0 (k : Fin 173) : Om0 := ⟨(Fin.ofNat 5 (dgt 0 k 0), Fin.ofNat 7 (dgt 0 k 1), Fin.ofNat 9 (dgt 0 k 2), Fin.ofNat 9 (dgt 0 k 3)), by revert k; decide +kernel⟩
def W1 (k : Fin 167) : Om1 := ⟨(Fin.ofNat 7 (dgt 1 k 0), Fin.ofNat 8 (dgt 1 k 1), Fin.ofNat 8 (dgt 1 k 2), Fin.ofNat 5 (dgt 1 k 3)), by revert k; decide +kernel⟩
def W2 (k : Fin 47) : Wd := ⟨(Fin.ofNat 9 (dgt 2 k 0), Fin.ofNat 9 (dgt 2 k 1), Fin.ofNat 7 (dgt 2 k 2)), by revert k; decide +kernel⟩
theorem W0_dg : ∀ k j, dg0 (W0 k) j = dgt 0 k j := by decide +kernel
theorem W1_dg : ∀ k j, dg1 (W1 k) j = dgt 1 k j := by decide +kernel
theorem W2_dg : ∀ k j, dig (W2 k) j = dgt 2 k j := by decide +kernel
theorem W0_inj : Function.Injective W0 := by decide +kernel
theorem W1_inj : Function.Injective W1 := by decide +kernel
theorem W2_inj : Function.Injective W2 := by decide +kernel
theorem W0_bij : Function.Bijective W0 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨W0_inj, by rw [card0, Fintype.card_fin]⟩
theorem W1_bij : Function.Bijective W1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨W1_inj, by rw [card1, Fintype.card_fin]⟩
theorem W2_bij : Function.Bijective W2 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨W2_inj, by rw [P512S.card_wd, Fintype.card_fin]⟩
theorem mid_r {r : ℕ} (h : 2 ≤ r) (h' : r < 14) : roundL r = 3 ∧ roundN r = 47 ∧ ∀ k d, dgt r k d = dgt 2 k d := by
  have c : ShrincsGolfCandidate.S2795.caps r = ShrincsGolfCandidate.S2795.caps 2 ∧ ShrincsGolfCandidate.S2795.roundE r = ShrincsGolfCandidate.S2795.roundE 2 := by
    unfold ShrincsGolfCandidate.S2795.caps ShrincsGolfCandidate.S2795.roundE
    simp only [if_neg (show ¬ r = 0 by omega), if_neg (show ¬ r = 1 by omega), if_neg (show ¬ r < 2 by omega), if_pos h']; exact ⟨rfl, rfl⟩
  refine ⟨by unfold roundL; rw [if_neg (by omega), if_pos h'], by unfold roundN; rw [if_neg (by omega), if_neg (by omega), if_pos h'], fun k d => ?_⟩
  unfold dgt digitsOf ShrincsGolfCandidate.S2795.words; rw [c.1, c.2]

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### One round in numbers -/
/-- Round `r < 14` covers word `k` of a target with owner `o` and leaf `l`; `p`, `lf`, `dv`: owners, leaves, digits of the signatures. -/
def Cn (L o l : ℕ) (p lf : I → ℕ) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) : Prop :=
  (∀ d < L, (∃ i, p i = o ∧ ShrincsGolfCandidate.S2795.agr L d l (lf i) ∧ (¬ ShrincsGolfCandidate.S2795.agr L (d + 1) l (lf i) ∨ dk d ≤ dv i d)) ∨
    ∀ x < 2 ^ L, ShrincsGolfCandidate.S2795.agr L d l x → ¬ ShrincsGolfCandidate.S2795.agr L (d + 1) l x → ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + x) % 512) ∧
  ((∃ i, p i = o) ∨ ∃ i, (p i * 2 ^ L + lf i) % 512 = (o * 2 ^ L + l) % 512)

theorem cn16 {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (p : I → ℕ) (o : ℕ) (l : L16) (r : I → L16) (v : I → Om) (w : Om) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 4), dg (v i) j = dv i j) (h2 : ∀ j : Fin 4, dg w j = dk j) :
    cov4 dg (oM p o) l (fun i => r i.val) (fun i => v i.val.val) w ↔ Cn 4 o l p (fun i => (r i).val) dv dk := by
  have op : ∀ x : L16, (∃ i : cm 32 p o, r i.val = x) ↔ ∃ i, (p i * 2 ^ 4 + (r i).val) % 512 = (o * 2 ^ 4 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have : p i % 32 = o % 32 := (mem_filter.mp hi).2
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : oM p o, P i.val.val) ↔ ∃ i, p i = o ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, (mem_filter.mp hm).2, h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, mem_filter.mpr ⟨mem_univ _, by rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, e⟩⟩, h⟩
  unfold cov4 Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agr d l (r i) ∧ (¬ agr (d + 1) l (r i) ∨ dg w ⟨d, hd⟩ ≤ dg (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agr j l (r i) ∧ (¬ agr (j + 1) l (r i) ∨ dg w j ≤ dg (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, (mem_filter.mp hi).2⟩
    · rintro ⟨i, e⟩; exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, by rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, e⟩⟩

theorem cn8 (p : I → ℕ) (o : ℕ) (hp : ∀ i, p i < 512) (ho : o < 512) (l : Leaf) (r : I → Leaf) (v : I → Wd) (w : Wd) (dv : I → ℕ → ℕ) (dk : ℕ → ℕ) (h1 : ∀ i (j : Fin 3), dig (v i) j = dv i j) (h2 : ∀ j : Fin 3, dig w j = dk j) :
    covZ (ownM (fun i => ownT (p i)) (ownT o)) l (fun i => r i.val) (fun i => v i.val.val) w ↔ Cn 3 o l p (fun i => (r i).val) dv dk := by
  have g : ∀ a, (ownT a).2 = (ownT o).2 ↔ a % 64 = o % 64 := fun a => by unfold ownT; simp only [Prod.mk.injEq, Fin.mk.injEq]; omega
  have op : ∀ x : Leaf, (∃ i : clG (fun i => ownT (p i)) (ownT o), r i.val = x) ↔ ∃ i, (p i * 2 ^ 3 + (r i).val) % 512 = (o * 2 ^ 3 + x.val) % 512 := fun x => by
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have := (g _).mp (mem_filter.mp hi).2
      exact ⟨i, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      have a := (r i).isLt; have b := x.isLt
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, (g _).mpr (by omega)⟩⟩, Fin.ext (by dsimp only; omega)⟩
  have ow : ∀ P : I → Prop, (∃ i : ownM (fun i => ownT (p i)) (ownT o), P i.val.val) ↔ ∃ i, p i = o ∧ P i := fun P => by
    constructor
    · rintro ⟨⟨⟨i, hi⟩, hm⟩, h⟩; exact ⟨i, (ownT_inj (hp i) ho).mp (mem_filter.mp hm).2, h⟩
    · rintro ⟨i, e, h⟩; exact ⟨⟨⟨i, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, mem_filter.mpr ⟨mem_univ _, by beta_reduce; rw [e]⟩⟩, h⟩
  unfold covZ Cn
  refine and_congr ⟨fun h d hd => ?_, fun h j => ?_⟩ (or_congr ?_ (op l))
  · refine (h ⟨d, hd⟩).imp (fun a => ?_) fun a x hx e1 e2 => (op ⟨x, hx⟩).mp (a ⟨x, hx⟩ e1 e2)
    obtain ⟨i, e, a1, a2⟩ := (ow fun i => agree d l (r i) ∧ (¬ agree (d + 1) l (r i) ∨ dig w ⟨d, hd⟩ ≤ dig (v i) ⟨d, hd⟩)).mp a
    refine ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2] at a
  · refine (h j.val j.isLt).imp (fun a => ?_) fun a x e1 e2 => (op x).mpr (a x.val x.isLt e1 e2)
    obtain ⟨i, e, a1, a2⟩ := a
    refine (ow fun i => agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)).mpr ⟨i, e, a1, a2.imp id fun a => ?_⟩
    rwa [h1, h2]
  · have := ow fun _ => True
    simp only [and_true] at this
    rw [← this]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, trivial⟩, fun ⟨i, _⟩ => ⟨i.val, i.2⟩⟩

/-- Real covered share of round `r < 14`. -/
noncomputable def rs (U : ℕ) (H : I → Choice) (o l r : ℕ) : ℚ := umean (Fin (roundN r)) fun k => if Cn (roundL r) o l (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r k.val) then 1 else 0
theorem um_bij {A B : Type} [Fintype A] [Fintype B] {f : A → B} (hf : Function.Bijective f) (g : B → ℚ) : umean B g = umean A fun a => g (f a) := (umean_equiv (Equiv.ofBijective f hf) g).symm

/-- Leaf and word of a signature in round 0, in round 1, in a middle round. -/
def lf16 (c : Choice) (r : ℕ) : L16 := Fin.ofNat 16 (c.leaf r)
def lf8 (c : Choice) (r : ℕ) : Leaf := Fin.ofNat 8 (c.leaf r)
def wd0 (c : Choice) : Om0 := W0 (c.wd 0)
def wd1 (c : Choice) : Om1 := W1 (c.wd 1)
def wd2 (c : Choice) (r : ℕ) : Wd := if h : 2 ≤ r ∧ r < 14 then W2 (Fin.cast (mid_r h.1 h.2).2.1 (c.wd ⟨r, by omega⟩)) else W2 0
theorem rs0 (U : ℕ) (H : I → Choice) (o : ℕ) (l : L16) : shr dg0 (fun i => owner U (H i) 0) o l (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) = rs U H o l 0 := by
  have e : ∀ c : Choice, (lf16 c 0).val = c.leaf 0 := fun c => Nat.mod_eq_of_lt (leaf_lt c 0)
  unfold shr fr4 rs
  rw [um_bij W0_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn16 dg0 _ o l (fun i => lf16 (H i) 0) (fun i => wd0 (H i)) (W0 k) (fun i d => (H i).digit 0 d) (dgt 0 k.val) (fun i j => (W0_dg _ j).trans (digit_eq (H i) 0 j).symm) fun j => W0_dg k j]
  simp only [e]; rfl
theorem rs1 (U : ℕ) (H : I → Choice) (o : ℕ) (l : L16) : shr dg1 (fun i => owner U (H i) 1) o l (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) = rs U H o l 1 := by
  have e : ∀ c : Choice, (lf16 c 1).val = c.leaf 1 := fun c => Nat.mod_eq_of_lt (leaf_lt c 1)
  unfold shr fr4 rs
  rw [um_bij W1_bij]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn16 dg1 _ o l (fun i => lf16 (H i) 1) (fun i => wd1 (H i)) (W1 k) (fun i d => (H i).digit 1 d) (dgt 1 k.val) (fun i j => (W1_dg _ j).trans (digit_eq (H i) 1 j).symm) fun j => W1_dg k j]
  simp only [e]; rfl
theorem lf8_val {r : ℕ} (h : 2 ≤ r) (h' : r < 14) (c : Choice) : (lf8 c r).val = c.leaf r := by
  have := leaf_lt c r
  rw [(mid_r h h').1] at this
  exact Nat.mod_eq_of_lt this
theorem rs2 {U : ℕ} (hU : U = 16 ∨ U = 32 ∨ U = 64) (H : I → Choice) {o r : ℕ} (ho : o < 512) (h : 2 ≤ r) (h' : r < 14) (l : Leaf) : frc (fun i => ownT (owner U (H i) r)) (ownT o) l (fun i => lf8 (H i) r) (fun i => wd2 (H i) r) = rs U H o l r := by
  obtain ⟨a, b, c⟩ := mid_r h h'
  have e : ∀ x : Choice, (lf8 x r).val = x.leaf r := lf8_val h h'
  unfold frc frZ rs
  rw [um_bij W2_bij, um_bij (finCongr b).bijective]
  refine umean_congr fun k => if_congr ?_ rfl rfl
  rw [cn8 (fun i => owner U (H i) r) o (fun i => (owner_lt hU (H i)).2.2 r) ho l (fun i => lf8 (H i) r) (fun i => wd2 (H i) r) (W2 (finCongr b k)) (fun i d => (H i).digit r d) (dgt r k.val) (fun i j => ?_) fun j => ?_, a]
  · simp only [e]
  · unfold wd2; rw [dif_pos ⟨h, h'⟩, W2_dg]
    exact ((digit_eq (H i) ⟨r, by omega⟩ j).trans (c _ _)).symm
  · rw [W2_dg, c]; rfl

/-! ### All rounds -/
/-- Owner and leaf of a path, read from any target on it. -/
def pT {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.S2795.Pth U) : Choice := ofPath p 0 fun _ => 0
theorem pT_leaf {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.S2795.Pth U) (l w) {r : ℕ} (hr : r < 14) : (ofPath p l w).leaf r = (pT p).leaf r := by
  unfold pT Choice.leaf ofPath; simp only [dif_pos (show r < 15 by omega), dif_pos hr]
theorem pT_owner {U : ℕ} [NeZero U] (p : ShrincsGolfCandidate.S2795.Pth U) (l w) : ∀ r ≤ 14, owner U (ofPath p l w) r = owner U (pT p) r
  | 0, _ => rfl
  | r + 1, h => by rw [owner_succ _ _ (by omega), owner_succ _ _ (by omega), pT_owner p l w r (by omega), pT_leaf p l w (by omega)]
/-- Share of the last round. -/
noncomputable def rL14 {U : ℕ} [NeZero U] (H : I → Choice) (p : ShrincsGolfCandidate.S2795.Pth U) : ℚ := P512L.cL (fun i => ownT (owner U (H i) 14)) (ownT (owner U (pT p) 14)) fun i => P512L.lst (H i)

theorem um_pi {n : ℕ} (A : Fin n → Type) [∀ r, Fintype (A r)] (f : ∀ r, A r → ℚ) : umean (∀ r, A r) (fun w => ∏ r, f r (w r)) = ∏ r, umean (A r) (f r) := by
  unfold umean
  rw [← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
theorem ind_all {n : ℕ} (P : Fin n → Prop) : (if ∀ r, P r then (1 : ℚ) else 0) = ∏ r, if P r then 1 else 0 := by
  by_cases h : ∀ r, P r
  · rw [if_pos h]; exact (prod_eq_one fun r _ => if_pos (h r)).symm
  · rw [if_neg h]; obtain ⟨r, hr⟩ := not_forall.mp h; exact (prod_eq_zero (mem_univ r) (if_neg hr)).symm
theorem pathCov_eq {U : ℕ} [NeZero U] (H : I → Choice) (p : ShrincsGolfCandidate.S2795.Pth U) : pathCov U (Set.range H) p = (∏ r ∈ range 14, rs U H (owner U (pT p) r) ((pT p).leaf r) r) * rL14 H p := by
  -- one round
  have c : ∀ l (w : (r : Fin 15) → Fin (roundN r)), coveredD U (Set.range H) (ofPath p l w) ↔ ∀ r : Fin 15, if r.val < 14 then Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r (w r).val) else
      coveredLast U (Set.range H) (ofPath p l w) := fun l w => by
    have one : ∀ r : Fin 15, r.val < 14 → ((coveredAt U (Set.range H) (opened U (Set.range H)) (ofPath p l w) r ∧ (opened U (Set.range H) r (owner U (ofPath p l w) r) ∨ opened U (Set.range H) (r + 1) (owner U (ofPath p l w) (r + 1)))) ↔
        Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r (w r).val)) := fun r hr => by
      have d1 : ∀ d, (ofPath p l w).digit r d = dgt r (w r).val d := fun d => digit_eq _ r d
      unfold coveredAt opened meets Cn
      simp only [Set.exists_range_iff, d1, pT_leaf p l w hr, pT_owner p l w r hr.le, owner_succ _ _ (show r.val < 15 from r.isLt), child]
    constructor
    · intro h r
      split_ifs with hr
      · exact (one r hr).mp (h.1 r hr)
      · exact h.2
    · intro h
      refine ⟨fun r hr => (one ⟨r, by omega⟩ hr).mpr ?_, ?_⟩
      · have := h ⟨r, by omega⟩; rwa [if_pos hr] at this
      · have := h 14; rwa [if_neg (by decide)] at this
  set G : Fin 4 → (r : Fin 15) → Fin (roundN r) → ℚ := fun l r k => if (if r.val < 14 then Cn (roundL r) (owner U (pT p) r) ((pT p).leaf r) (fun i => owner U (H i) r) (fun i => (H i).leaf r) (fun i d => (H i).digit r d) (dgt r k.val) else
      ∀ d < 3, ∃ i, ownT (owner U (H i) 14) = ownT (owner U (pT p) 14) ∧ P512L.meetL d (l, Fin.ofNat 143 k.val) (P512L.lst (H i))) then 1 else 0 with hG
  have e1 : ∀ l (w : (r : Fin 15) → Fin (roundN r)), (if coveredD U (Set.range H) (ofPath p l w) then (1 : ℚ) else 0) = ∏ r, G l r (w r) := fun l w => by
    rw [if_congr (c l w) rfl rfl, ind_all]
    refine prod_congr rfl fun r _ => ?_
    simp only [hG]
    by_cases hr : r.val < 14
    · simp only [hr, if_true]
    · obtain rfl : r = 14 := Fin.ext (by have := r.isLt; change r.val = 14; omega)
      have l2 : P512L.lst (ofPath p l w) = (l, Fin.ofNat 143 (w 14).val) := Prod.ext (Fin.ext (Nat.mod_eq_of_lt l.isLt)) (Fin.ext (Nat.mod_eq_of_lt (w 14).isLt).symm)
      have h14 : ¬ (14 : Fin 15).val < 14 := by decide
      simp only [h14, if_false]
      refine if_congr ?_ rfl rfl
      rw [P512L.covLast_iff, l2, pT_owner p l w 14 le_rfl]
  have e2 : pathCov U (Set.range H) p = umean (Fin 4) fun l => umean ((r : Fin 15) → Fin (roundN r)) fun w => ∏ r, G l r (w r) := by
    refine Eq.trans ?_ (umean_prod (A := Fin 4) (B := (r : Fin 15) → Fin (roundN r)) fun x => ∏ r, G x.1 r (x.2 r))
    unfold pathCov ShrincsGolfCandidate.S2795.umean umean
    refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
    refine Eq.trans ?_ (e1 x.1 x.2); congr
  rw [e2, umean_congr fun l => um_pi _ (G l)]
  simp only [Fin.prod_univ_castSucc (n := 14)]
  have e3 : ∀ l, ∏ r : Fin 14, umean (Fin (roundN r.castSucc)) (G l r.castSucc) = ∏ r ∈ range 14, rs U H (owner U (pT p) r) ((pT p).leaf r) r := fun l => by
    rw [← Fin.prod_univ_eq_prod_range (fun r => rs U H (owner U (pT p) r) ((pT p).leaf r) r) 14]
    refine prod_congr rfl fun r _ => ?_
    have hr : r.castSucc.val < 14 := r.isLt
    simp only [hG, hr, if_true]; rfl
  simp only [e3, umean_mul_left]
  refine congrArg _ ?_
  unfold rL14 P512L.cL
  rw [umean_prod]
  refine umean_congr fun l => ?_
  have h14 : ¬ (Fin.last 14).val < 14 := by decide
  simp only [hG, h14, if_false]
  refine umean_congr fun k => ?_
  have : Fin.ofNat 143 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [this]; congr
end
end P512F
