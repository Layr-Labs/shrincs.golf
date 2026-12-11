import ShrincsGolfCandidate.S2795.PathLw
import ShrincsGolfCandidate.S2795.PairLaw4
/-! # Rounds 0 and 1 on top of the middle rounds: model (`PathChain.lean`)

First owner: `w + 32 * e`, `w < n` the group and `e < g` the owner in it. `S1`, `X1`: score and value of rounds 1 to 14 for owner numbers `p`. -/
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open P512S (Owner Leaf Tape Pth pre load scr mom Bd clA clG clL shift cdv sc8 instTape pre_nonneg)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Owner number from its three digits (highest first) and back. -/
def vl (o : Owner) : ℕ := o.1.val * 64 + o.2.1.val * 8 + o.2.2.val
def nxO (o : ℕ) (x : L16) : Owner := (Fin.ofNat 8 (nx o x / 64), Fin.ofNat 8 (nx o x / 8), Fin.ofNat 8 (nx o x))
theorem nx_lt (o : ℕ) (x : L16) : nx o x < 512 := Nat.mod_lt _ (by norm_num)
theorem vl_nxO (o : ℕ) (x : L16) : vl (nxO o x) = nx o x := by
  have := nx_lt o x
  simp only [vl, nxO, Fin.val_ofNat]; omega
theorem cls_vl (p : I → Owner) (t : Owner) : (clA p t).card = (cm 512 (fun i => vl (p i)) (vl t)).card ∧ (clG p t).card = (cm 64 (fun i => vl (p i)) (vl t)).card ∧ (clL p t).card = (cm 8 (fun i => vl (p i)) (vl t)).card := by
  have k : ∀ a b : Owner, (a = b ↔ vl a % 512 = vl b % 512) ∧ (a.2 = b.2 ↔ vl a % 64 = vl b % 64) ∧ (a.2.2 = b.2.2 ↔ vl a % 8 = vl b % 8) := fun a b => by
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    have := a1.isLt; have := a2.isLt; have := a3.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
    simp only [vl, Prod.mk.injEq, Fin.ext_iff]; omega
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ext i <;> simp only [clA, clG, clL, cm, mem_filter, mem_univ, true_and]
  exacts [(k _ _).1, (k _ _).2.1, (k _ _).2.2]

/-- Signatures with the target's owner, inside its group modulo 32. -/
noncomputable def oM (p : I → ℕ) (t : ℕ) : Finset (cm 32 p t) := univ.filter fun i => p i = t
theorem card_oM {p : I → ℕ} {t : ℕ} (hp : ∀ i, p i < 512) (ht : t < 512) : (oM p t).card = (cm 512 p t).card := by
  refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun a _ b _ h => Subtype.ext h) fun i hi => ?_
  · have h : p i.val = t := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [h]⟩
  · simp only [cm, mem_filter, mem_univ, true_and] at hi
    have e : p i = t := by have := hp i; omega
    exact ⟨⟨i, by simp [cm, e]⟩, by simp [oM, e], rfl⟩
/-- Covered share of a round with 16 leaves. -/
noncomputable def shr {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (p : I → ℕ) (t : ℕ) (l : L16) (r : I → L16) (v : I → Om) : ℚ :=
  fr4 dg (oM p t) l (fun i => r i.val) fun i => v i.val.val
theorem fr4_01 {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) {Z : Type} (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : 0 ≤ fr4 dg M l r v ∧ fr4 dg M l r v ≤ 1 := by
  refine ⟨umean_nonneg fun _ => by split_ifs <;> norm_num, ?_⟩
  unfold fr4 umean
  refine div_le_one_of_le₀ ((sum_le_sum fun _ _ => show _ ≤ (1 : ℚ) by split_ifs <;> norm_num).trans (by simp)) (Nat.cast_nonneg _)
theorem fa8_ge {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) {Z : Type} (m : ℕ) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : fr4 dg M l r v ^ m ≤ fa8 dg m M l r v ∧ 0 ≤ fr4 dg M l r v ^ m := by
  obtain ⟨a, b⟩ := fr4_01 dg M l r v
  refine ⟨?_, pow_nonneg a m⟩
  unfold fa8; split_ifs
  exacts [pow_le_one₀ a b, le_rfl]

/-- Leaves and words of round 1, and the middle rounds. -/
abbrev Th1 (I : Type) (k : ℕ) := (I → L16 × Om1) × (I → Tape k)
variable {k : ℕ} (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m : ℕ)
noncomputable def S2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℕ := scr sc ls k (fun i => nxO (p i) (r i)) (nxO t l) π h
noncomputable def X2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℚ :=
  pre k (fun i => nxO (p i) (r i)) (nxO t l) π h ^ m * L (load k (fun i => nxO (p i) (r i)) (nxO t l) π h)
/-- Score and value from round 1 on. -/
noncomputable def S1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM p t).card (shr dg1 p t l (fun i => (θ.1 i).1) fun i => (θ.1 i).2) + S2 ls sc p t l π (fun i => (θ.1 i).1) θ.2
noncomputable def X1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℚ :=
  shr dg1 p t l (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) ^ m * X2 L m p t l π (fun i => (θ.1 i).1) θ.2
/-- First owner. -/
def ow0' {n g : ℕ} (w : Fin n) (e : Fin g) : ℕ := w.val + 32 * e.val
/-- Score and value of all rounds: `z` holds the owners in the group and the words of round 0. -/
noncomputable def S0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM (fun i => ow0' (w i) (z i).1) (ow0' tw te)).card (shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r fun i => (z i).2) +
    S1 ls sc (fun i => nx (w i) (r i)) (nx tw l0) l π θ
noncomputable def X0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℚ :=
  shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2) ^ m * X1 L m (fun i => nx (w i) (r i)) (nx tw l0) l π θ

/-- `U` bounds the moment from round 1 on, by owner load (at most 8), rest of the group, rest of the class modulo 4. -/
def Bd1 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → ℕ) (t : ℕ), (∀ i, p i < 512) → t < 512 → ∀ (l : L16) (π : Pth k), ∀ i < n, umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1 L m p t l π θ else 0) * 2 ^ E ≤
    U (min (cm 512 p t).card 8) ((cm 32 p t).card - min (cm 512 p t).card 8) (cm 4 p t \ cm 32 p t).card i
/-- The same with round 0, by group size and rest of the parity class. -/
def Bd0 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k ng g : ℕ) (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth k), ∀ i < n,
    umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if min (S0 ls sc w tw te l0 l π r z θ) J = i then X0 L m w tw te l0 l π r z θ else 0) * 2 ^ E ≤
    U (cm 32 (fun i => (w i).val) tw.val).card (cm 2 (fun i => (w i).val) tw.val \ cm 32 (fun i => (w i).val) tw.val).card i

variable {ls L sc m}
theorem X2_nn (hL : ∀ a, 0 ≤ L a) (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : 0 ≤ X2 L m p t l π r h := mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
theorem X1_nn (hL : ∀ a, 0 ≤ L a) (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : 0 ≤ X1 L m p t l π θ := mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X2_nn hL _ _ _ _ _ _)

theorem sub32 {c : ℕ} (hc : c ∣ 32) (p : I → ℕ) (t : ℕ) : cm 32 p t ⊆ cm c p t := fun i hi => by
  simp only [cm, mem_filter, mem_univ, true_and] at hi ⊢
  rw [← Nat.mod_mod_of_dvd (p i) hc, hi, Nat.mod_mod_of_dvd t hc]
theorem card3 {G C : Finset I} (h : G ⊆ C) : G.card + (C \ G).card + (Cᶜ).card = Fintype.card I := by
  rw [add_comm G.card, card_sdiff_add_card_eq_card h, card_add_card_compl]
/-- Integer step of one round. -/
def U1F (J n q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) (t s c h i : ℕ) : ℕ := cdv (ent16 J n t s h (q - s - h) (w s c) (fun x j k => U (min x 8) (x - min x 8 + j) k) i) (4 * q + 32)

/-- **Round 1.** -/
theorem bd1_ok {q J n E : ℕ} (hI : Fintype.card I = q) (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwU dg1 m (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w s c x e d = 0) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : Bd I sc ls L m J n E k U) : Bd1 I ls L sc m J n E k fun c b h => U1F J n q w U 1 (c + b) c h := by
  intro p t hp ht l π i hi
  have sub := sub32 (c := 4) (by norm_num) p t
  have c3 := card3 sub
  have hM := card_oM hp ht
  have hMs : (oM p t).card ≤ (cm 32 p t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
  have st := step16 (I := I) (Λ := oM p t → Om1) (Θ := I → Tape k) 8 l (t := 1) (by revert l; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg1 m (oM p t) l r z) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1) (fun r z => sc8 (scE 255) (oM p t).card (fr4 dg1 (oM p t) l r z))
    (fun r h => S2 ls sc p t l π r h) (fun r h => X2 L m p t l π r h) (X2_nn hL p t l π)
    (w := w (cm 32 p t).card (min (oM p t).card 8)) (fun x e hx d => lw (oM p t) l _ (by omega) (Fintype.card_coe _) x e hx d) (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k) (fun r i hi => by
      have h := hU (fun i => nxO (p i) (r i)) (nxO t l) π i hi
      obtain ⟨a, b, c⟩ := cls_vl (fun i => nxO (p i) (r i)) (nxO t l)
      simp only [vl_nxO] at a b c
      obtain ⟨a', b', c'⟩ := state1 p t r l
      rw [a, b, c, a', b', c'] at h
      refine (mul_le_mul_of_nonneg_right (le_of_eq (umean_congr fun θ => by
        by_cases hc : min (S2 ls sc p t l π r θ) J = i
        · rw [if_pos hc]; exact (if_pos hc).symm
        · rw [if_neg hc]; exact (if_neg hc).symm)) (by positivity)).trans (h.trans (le_of_eq ?_))
      congr 2
      · omega
      · omega) hi
  beta_reduce
  unfold U1F
  rw [← hM, show min (oM p t).card 8 + ((cm 32 p t).card - min (oM p t).card 8) = (cm 32 p t).card by omega, show q - (cm 32 p t).card - (cm 4 p t \ cm 32 p t).card = ((cm 4 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  have e1 : umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1 L m p t l π θ else 0) = umean (I → L16) fun r => umean (I → Om1) fun v => umean (I → Tape k) fun h =>
      if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then shr dg1 p t l r v ^ m * X2 L m p t l π r h else 0 := by
    rw [umean_prod, ← ShrincsGolfCandidate.M167_2832.OccFirewall.umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv I L16 Om1).symm, umean_prod]; rfl
  rw [e1]
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (oM p t) (A := Om1), ← umean_restrict_finset (cm 32 p t) (A := Om1)]
  refine umean_mono fun v => umean_mono fun h => ?_
  change (if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _) ≤ if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge _ _ _ _ _ _).1 (X2_nn hL _ _ _ _ _ _)
  · exact le_rfl

/-- In a fixed arrangement of groups, the owner class depends on the owners inside the groups only. -/
theorem oM_eq {ng g : ℕ} (hg : ng ≤ 32) (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (e : I → Fin g) {G : Finset I} (hG : G = cm 32 (fun i => (w i).val) tw.val) {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (l : L16) (r : I → L16) (v : I → Om) :
    (oM (fun i => ow0' (w i) (e i)) (ow0' tw te)).card = (univ.filter fun i : G => e i.val = te).card ∧
    shr dg (fun i => ow0' (w i) (e i)) (ow0' tw te) l r v = fr4 dg (univ.filter fun i : G => e i.val = te) l (fun i => r i.val) fun i => v i.val.val := by
  have h : G = cm 32 (fun i => ow0' (w i) (e i)) (ow0' tw te) := by
    rw [hG]; unfold cm ow0'; ext i; simp only [mem_filter, mem_univ, true_and]; omega
  subst h
  have hM : (univ.filter fun i : cm 32 (fun i => ow0' (w i) (e i)) (ow0' tw te) => e i.val = te) = oM (fun i => ow0' (w i) (e i)) (ow0' tw te) := by
    unfold oM; ext i
    simp only [mem_filter, mem_univ, true_and]
    have h1 : ow0' (w i.val) (e i.val) % 32 = ow0' tw te % 32 := (mem_filter.mp i.2).2
    have := (w i.val).isLt; have := tw.isLt
    unfold ow0' at h1 ⊢; rw [Fin.ext_iff]; omega
  unfold shr
  rw [← hM]
  exact ⟨rfl, rfl⟩

/-- **Round 0.** -/
theorem bd0_ok {q J n E ng g : ℕ} (hI : Fintype.card I = q) (hg : ng ≤ 32) (hg2 : g = 1 ∨ g = 2) (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwG dg0 m (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w0 s (g - 1) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w0 s c x e d = 0) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : Bd1 I ls L sc m J n E k U) : Bd0 I ls L sc m J n E k ng g fun s h => U1F J n q w0 U 3 s (g - 1) h := by
  intro w tw te l0 l π i hi
  set p : I → ℕ := fun i => (w i).val with hp
  set t : ℕ := tw.val with ht
  have sub := sub32 (c := 2) (by norm_num) p t
  have c3 := card3 sub
  have ne : Nonempty (Fin g) := ⟨te⟩
  set M : (cm 32 p t → Fin g × Om0) → Finset (cm 32 p t) := fun z => univ.filter fun i => (z i).1 = te with hM
  have st := step16 (I := I) (Λ := cm 32 p t → Fin g × Om0) (Θ := Th1 I k) 4 l0 (t := 3) (by revert l0; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg0 m (M z) l0 r fun i => (z i.val).2) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1) (fun r z => sc8 (scE 255) (M z).card (fr4 dg0 (M z) l0 r fun i => (z i.val).2))
    (fun r θ => S1 ls sc (fun i => nx (p i) (r i)) (nx t l0) l π θ) (fun r θ => X1 L m (fun i => nx (p i) (r i)) (nx t l0) l π θ) (fun r => X1_nn hL _ _ l π)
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
      congr 2
      · omega
      · omega) hi
  beta_reduce
  unfold U1F
  rw [show q - (cm 32 p t).card - (cm 2 p t \ cm 32 p t).card = ((cm 2 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (cm 32 p t) (A := Fin g × Om0)]
  refine umean_mono fun z => umean_mono fun θ => ?_
  obtain ⟨a, b⟩ := oM_eq hg w tw te (fun i => (z i).1) rfl dg0 l0 r fun i => (z i).2
  unfold S0 X0
  rw [a, b]
  change (if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _) ≤ if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge dg0 m (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2).1 (X1_nn hL _ _ _ _ _)
  · exact le_rfl
end
end P512E
