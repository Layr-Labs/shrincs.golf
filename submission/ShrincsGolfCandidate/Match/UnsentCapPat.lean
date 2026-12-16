-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPlantSite1
import ShrincsGolfCandidate.Match.UnsentFail
import ShrincsGolfCandidate.S2795.Tail

/-! # Sequences of failed leaves (`UnsentCapPat.lean`): the proofs of `RedBudFPat.lean` with the failure chances of `UnsentFail.lean` -/

namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Red (WotsLeaf wotsLeafAt TreeN htTreeBits_succ)
open ShrincsGolfCandidate.CodeW (card_choice)
open ShrincsGolfCandidate.S2795.BudF (Good Skip good_not_skip Miss pr pr_miss_le pr_bits pr_add_not pr_le_one pr_mono pr_and_le pr_or_le ov ov_neg ov_pos pr_equiv pr_exists_le pr_false
  pr_le_ov pr_none_le EB pr_EB_le exists_draw fibre_mono fuel_aux total_num)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)

/-! The two cutoff bounds from CodeWCovTail only require NumSheet and
the position codec. Keep them independent of the window certificates. -/
namespace RowTail
export ShrincsGolfCandidate.S2795.Tail (tail_with_cap tail_stirling_ratio tail_num one_add_pow_le_two sum_snd prob_le card_le sum_snd2 fibre_le exists_layer)
export Match2769 (nLeaf bw)

noncomputable def pR (l : Nat) : ℝ := ((2 : ℝ) ^ Match2769.B l)⁻¹ + ((Match2769.q l : ℝ) / 10 ^ 7) ^ 14
theorem pR_nonneg (l : Nat) : 0 ≤ pR l := by unfold pR; positivity

/-- One layer below the top: `n` leaves, limit `k`. -/
theorem layer {l n k E : Nat} (hk : k ≤ Match2769.fw l) (hl : l < 3) (h : (n.choose k : ℝ) * (((2 : ℝ) ^ Match2769.B l)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹) :
    (n.choose k : ℝ) * pR l ^ k ≤ 2 * ((2 : ℝ) ^ E)⁻¹ := by
  refine tail_with_cap (by positivity) h ?_
  have h1 : (((Match2769.fw l : ℚ) * (2 ^ Match2769.B l * (Match2769.q l / 10 ^ 7) ^ 14) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast (Match2769.skip_small l hl).1
  push_cast at h1
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)).trans h1
theorem t0 : ((nLeaf 0).choose (Match2769.fs 0) : ℝ) * pR 0 ^ Match2769.fs 0 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
  layer (by decide) (by decide) (tail_stirling_ratio (a := 9978) (d := 10000) (m := 320) (by decide) (by decide) (by decide)
    Match2769.tail0.1 Match2769.tail0.2.1 Match2769.tail0.2.2.1)
theorem t3s : ((nLeaf 3).choose 1 : ℝ) * pR 3 ^ 1 ≤ 27 / 32 * ((2 : ℝ) ^ 25)⁻¹ := by
  have h : (((Match2769.N 3 : ℚ) * Match2769.pL 3 : ℚ) : ℝ) ≤ ((27 / 32 / 2 ^ 25 : ℚ) : ℝ) := by exact_mod_cast Match2769.tail3.2.2.1
  rw [Nat.choose_one_right, pow_one]
  unfold pR; unfold Match2769.pL at h; push_cast at h
  rw [← one_div, ← one_div, mul_one_div]; exact h
theorem t3w : ((nLeaf 3).choose 6 : ℝ) * pR 3 ^ 6 ≤ ((2 : ℝ) ^ 161)⁻¹ := by
  have h : ((((Nat.choose (Match2769.N 3) 6 : Nat) : ℚ) * Match2769.pL 3 ^ 6 : ℚ) : ℝ) ≤ ((1 / 2 ^ 161 : ℚ) : ℝ) := by exact_mod_cast Match2769.tail3.2.2.2
  unfold Match2769.pL at h; rw [Rat.cast_mul, Rat.cast_natCast] at h; push_cast at h
  unfold pR; rw [← one_div, ← one_div]; exact h

theorem sum_strong : ∑ l : Fin 4, ((nLeaf l.val).choose (Match2769.fs l.val) : ℝ) * pR l.val ^ Match2769.fs l.val ≤ 1 / 2 ^ 24 := by
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add t0 (layer (l := 1) (by decide) (by decide) (tail_num Match2769.tail1.1)))
    (layer (l := 2) (by decide) (by decide) (tail_num Match2769.tail2.1))) t3s).trans (by norm_num)

theorem sum_weak : ∑ l : Fin 4, ((nLeaf l.val).choose (Match2769.fw l.val) : ℝ) * pR l.val ^ Match2769.fw l.val ≤ 1 / 2 ^ 160 := by
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add t0 (layer (l := 1) (by decide) (by decide) (tail_num Match2769.tail1.2)))
    (layer (l := 2) (by decide) (by decide) (tail_num Match2769.tail2.2))) t3w).trans (by norm_num)

theorem loss_strong : Match2769.Zm + ∑ l : Fin 4, bw l.val * (Match2769.fs l.val - 1) ≤ Match2769.Z := by decide +kernel
theorem loss_weak : Match2769.Zw + ∑ l : Fin 4, bw l.val * (Match2769.fw l.val - 1) ≤ Match2769.Z := by decide +kernel
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 1024 ∧ p.lf2.val < 512 ∧ p.lf3.val < 512 :=
  ⟨p.lf0.isLt, p.lf1.isLt.trans_le (by decide), p.lf2.isLt, p.lf3.isLt.trans_le (by decide)⟩

def leaf (l : Fin 4) (p : HTPos) : Fin 4 × Nat := (l, p.nat / 2 ^ htBitOffset l.val)

theorem sum_lw1 : ∑ b : Fin (htN 1), lw 1 b.val = Match2769.Z1 := by decide +kernel
theorem sum_lw3 : ∑ b : Fin (htN 3), lw 3 b.val = Match2769.Z3 := by decide +kernel
theorem lw_le (l lf : Nat) : lw l lf ≤ 6 := by unfold lw; split <;> omega
theorem slot_le (p : HTPos) : p.slot ≤ 36 := Nat.mul_le_mul (lw_le _ _) (lw_le _ _)

theorem ext_pos {p q : HTPos} (h0 : p.lf0.val = q.lf0.val) (h1 : p.lf1.val = q.lf1.val) (h2 : p.lf2.val = q.lf2.val)
    (h3 : p.lf3.val = q.lf3.val) : p = q := by
  cases p; cases q; simp only [HTPos.mk.injEq]; exact ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩

theorem sum_slot : ∑ p : HTPos, p.slot = Match2769.Z := by
  rw [Fintype.sum_equiv htPosEquiv (fun p => p.slot) (fun t => lw 1 t.2.1.val * lw 3 t.2.2.2.val) fun _ => rfl]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_lw3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.sum_mul, sum_lw1]
  decide +kernel

theorem upper {l : Fin 4} {p q : HTPos} (h : leaf l p = leaf l q) :
    p.lf3.val = q.lf3.val ∧ (l.val ≤ 2 → p.lf2.val = q.lf2.val) ∧ (l.val ≤ 1 → p.lf1.val = q.lf1.val) ∧ (l.val = 0 → p.lf0.val = q.lf0.val) := by
  have h := congrArg Prod.snd h
  have := pos_lt p; have := pos_lt q
  fin_cases l <;> simp only [leaf, htBitOffset, HTPos.nat] at h <;> refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp_all <;> omega

theorem g1 : ∑ _b : Fin (htN 0), 36 = 512 * 36 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
theorem g2 : ∑ b : Fin (htN 0) × Fin (htN 1), lw 1 b.2.val * 6 = 512 * Match2769.Z1 * 6 := sum_snd (fun y => lw 1 y.val) sum_lw1
theorem g3 : ∑ b : Fin (htN 0) × Fin (htN 2) × Fin (htN 1), lw 1 b.2.2.val * 6 = 2 ^ 18 * Match2769.Z1 * 6 :=
  (sum_snd2 (fun y => lw 1 y.val) sum_lw1).trans (congrArg (· * Match2769.Z1 * 6) (by decide : htN 0 * htN 2 = 2 ^ 18))

theorem slot_le1 (p : HTPos) : p.slot ≤ lw 1 p.lf1.val * 6 := Nat.mul_le_mul_left _ (lw_le _ _)

theorem fibre (l : Fin 4) (x : Fin 4 × Nat) : ∑ p with leaf l p = x, p.slot ≤ bw l.val := by
  have key := fun {β : Type} [Fintype β] [DecidableEq β] => fibre_le (β := β) (leaf l) x HTPos.slot
  generalize ∑ p with leaf l p = x, p.slot = s at key ⊢
  have hl : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by omega
  rcases hl with hl | hl | hl | hl <;> rw [hl]
  · have h := key (β := Unit) (fun _ => ()) (fun _ => 36) (fun p q hu _ => by
      obtain ⟨h3, h2, h1, h0⟩ := upper hu
      exact ext_pos (h0 hl) (h1 (by omega)) (h2 (by omega)) h3) slot_le
    rwa [Fintype.sum_unique] at h
  · have h := key (fun p => p.lf0) (fun _ => 36) (fun p q hu h => by
      obtain ⟨h3, h2, h1, -⟩ := upper hu
      exact ext_pos (congrArg Fin.val h) (h1 (by omega)) (h2 (by omega)) h3) slot_le
    rwa [g1] at h
  · have h := key (fun p => (p.lf0, p.lf1)) (fun b => lw 1 b.2.val * 6) (fun p q hu h => by
      obtain ⟨h3, h2, -, -⟩ := upper hu
      exact ext_pos (congrArg (fun b => b.1.val) h) (congrArg (fun b => b.2.val) h) (h2 (by omega)) h3) slot_le1
    rwa [g2] at h
  · have h := key (fun p => (p.lf0, p.lf2, p.lf1)) (fun b => lw 1 b.2.2.val * 6) (fun p q hu h =>
      ext_pos (congrArg (fun b => b.1.val) h) (congrArg (fun b => b.2.2.val) h) (congrArg (fun b => b.2.1.val) h) (upper hu).1) slot_le1
    rwa [g3] at h

theorem leaves (l : Fin 4) : (Finset.univ.image (leaf l)).card ≤ nLeaf l.val := by
  have key := fun {β : Type} [Fintype β] [DecidableEq β] => card_le (β := β) (leaf l)
  generalize (Finset.univ.image (leaf l)).card = s at key ⊢
  have hl : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by omega
  rcases hl with hl | hl | hl | hl <;> rw [hl]
  · have h := key (fun p => (p.lf3, p.lf2, p.lf1, p.lf0))
      (fun b => (l, b.2.2.2.val + b.2.2.1.val * 2 ^ 9 + b.2.1.val * 2 ^ 19 + b.1.val * 2 ^ 28)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28
        rw [hl]; exact Nat.div_one _))
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  · have h := key (fun p => (p.lf3, p.lf2, p.lf1)) (fun b => (l, b.2.2.val + b.2.1.val * 2 ^ 10 + b.1.val * 2 ^ 19)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf1.val + p.lf2.val * 2 ^ 10 + p.lf3.val * 2 ^ 19
        rw [hl]; have := pos_lt p; simp only [htBitOffset, HTPos.nat]; omega))
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  · have h := key (fun p => (p.lf3, p.lf2)) (fun b => (l, b.2.val + b.1.val * 2 ^ 9)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf2.val + p.lf3.val * 2 ^ 9
        rw [hl]; have := pos_lt p; simp only [htBitOffset, HTPos.nat]; omega))
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  · have h := key (fun p => p.lf3) (fun b => (l, b.val)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf3.val
        rw [hl]; have := pos_lt p; simp only [htBitOffset, HTPos.nat]; omega))
    rw [Fintype.card_fin] at h
    exact h.trans (by decide +kernel)

theorem pR_eq (l : Nat) : (((1 / 2 ^ Match2769.B l + (Match2769.q l / 10 ^ 7) ^ 14 : ℚ)) : ℝ) = pR l := by unfold pR; push_cast; rw [one_div]

open Classical in
theorem tail_le {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (t : Nat → Nat) {M : Nat} {ε : ℝ}
    (hF : ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤
      ∏ x ∈ F, ENNReal.ofReal ((1 / 2 ^ Match2769.B x.1.val + (Match2769.q x.1.val / 10 ^ 7) ^ 14 : ℚ) : ℝ))
    (h : M + ∑ l : Fin 4, bw l.val * (t l.val - 1) ≤ Match2769.Z)
    (hε : ∑ l : Fin 4, ((nLeaf l.val).choose (t l.val) : ℝ) * pR l.val ^ t l.val ≤ ε) :
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails e) < M | σ] ≤ ENNReal.ofReal ε := by
  simp only [pR_eq] at hF
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hε)
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pR_nonneg _) _)]
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (pR_nonneg _)]
  have := prob_le (M := M) σ fails HTPos.slot leaf (fun l => bw l.val) (fun l => t l.val) (fun l => nLeaf l.val)
    (fun x => ENNReal.ofReal (pR x.1.val)) (fun l => ENNReal.ofReal (pR l.val)) hF (fun _ _ => rfl)
    (fun l => by convert leaves l) (fun l x => by convert fibre l x) (by rw [sum_slot]; exact h)
  exact this

open Classical in
/-- **Failed-leaf tail**, strong and weak tier. -/
theorem core {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat))
    (hF : ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤
      ∏ x ∈ F, ENNReal.ofReal ((1 / 2 ^ Match2769.B x.1.val + (Match2769.q x.1.val / 10 ^ 7) ^ 14 : ℚ) : ℝ)) :
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails e) < Match2769.Zm | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 24 : ℚ) : ℝ) ∧
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails e) < Match2769.Zw | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) :=
  ⟨tail_le σ fails Match2769.fs hF loss_strong (sum_strong.trans (by norm_num)),
    tail_le σ fails Match2769.fw hF loss_weak (sum_weak.trans (by norm_num))⟩

end RowTail

attribute [local instance 10] Classical.propDecidable

theorem finite_wotsLeaf : Finite WotsLeaf :=
  Finite.of_injective (β := (l : Fin 4) × TreeN l.val × Fin (htN l.val)) (fun w => ⟨w.l, w.tree, w.leaf⟩) fun a b h => by cases a; cases b; cases h; rfl
@[instance_reducible] noncomputable def fintypeLeaf : Fintype WotsLeaf := @Fintype.ofFinite _ finite_wotsLeaf
attribute [local instance] fintypeLeaf

theorem below_wotsLeafAt (p : HTPos) (l : Fin 4) : (wotsLeafAt l p).below = p.nat / 2 ^ htBitOffset l.val := by
  have h : ∀ l < 4, htTree l p.nat * 2 ^ htHeight l + p.leafAt l = p.nat / 2 ^ htBitOffset l := fun l hl => by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 992 := p.lf1.isLt
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    have h3 : p.lf3.val < 412 := p.lf3.isLt
    unfold htTree HTPos.nat
    interval_cases l <;> simp only [htHeight, htBitOffset, HTPos.leafAt] <;> omega
  exact h l.val l.isLt

/-! ### Sequences of failed leaves -/

/-- Address of a leaf as in `Security.leafOf`. -/
def key (w : WotsLeaf) : Fin 4 × Nat := (w.l, w.below)

theorem htN_pow : ∀ l < 4, htN l ≤ 2 ^ htHeight l := by decide
theorem key_at (l : Fin 4) (p : HTPos) : key (wotsLeafAt l p) = RowTail.leaf l p := Prod.ext rfl (below_wotsLeafAt p l)

theorem key_inj {w w' : WotsLeaf} (h : key w = key w') : w = w' := by
  obtain ⟨l, t, f⟩ := w; obtain ⟨l', t', f'⟩ := w'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  dsimp only [key] at h1 h2
  subst h1
  simp only [WotsLeaf.below] at h2
  have b1 := lt_of_lt_of_le f.isLt (htN_pow l.val l.isLt)
  have b2 := lt_of_lt_of_le f'.isLt (htN_pow l.val l.isLt)
  generalize 2 ^ htHeight l.val = H at h2 b1 b2
  have e1 : f.val = f'.val := by
    have := congrArg (· % H) h2; simpa [Nat.add_mod, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] using this
  have e2 : t.val = t'.val := Nat.eq_of_mul_eq_mul_right (by omega : 0 < H) (by omega)
  obtain rfl := Fin.ext e1; obtain rfl := Fin.ext e2; rfl

/-- Weight of the positions behind leaf `w`. -/
noncomputable def wS (w : WotsLeaf) : Nat := ∑ p with wotsLeafAt w.l p = w, p.slot

theorem wS_le (w : WotsLeaf) : wS w ≤ RowTail.bw w.l.val := by
  have h1 := fibre_mono (wotsLeafAt w.l) key (RowTail.leaf w.l) (key_at w.l) w HTPos.slot
  have h2 := RowTail.fibre w.l (key w)
  unfold wS
  generalize RowTail.bw w.l.val = B at *
  convert h1.trans h2

theorem sum_wS (l : Fin 4) : ∑ w with w.l = l, wS w = Match2769.Z := by
  rw [← RowTail.sum_slot, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.filter fun w : WotsLeaf => w.l = l) (g := wotsLeafAt l)
    fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.1 hw).2]; rfl

theorem Z_pF {l : Nat} (hl : l < 4) : (Match2769.Z : ℝ≥0∞) * pF l ≤ Match2769.wt l := by
  have h : (((Match2769.Z : ℚ) * Match2769.pL l : ℚ) : ℝ) ≤ ((Match2769.wt l : ℚ) : ℝ) := by exact_mod_cast (Match2769.fresh l hl).2
  have e : ((Match2769.pL l : ℚ) : ℝ) = RowTail.pR l := by rw [← RowTail.pR_eq]; rfl
  rw [Rat.cast_mul, e, Rat.cast_natCast, Rat.cast_natCast] at h
  rw [pF, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Leaves of layers 2 and 3 are not met twice. -/
def Valid : Finset WotsLeaf → List WotsLeaf → Prop
  | _, [] => True
  | D, b :: β => (b ∈ D → b.l.val < 2) ∧ Valid (insert b D) β

/-- All sequences of length `n`. -/
noncomputable def pats : Nat → Finset (List WotsLeaf)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ pats n).image fun x => x.1 :: x.2

theorem mem_pats : ∀ β : List WotsLeaf, β ∈ pats β.length
  | [] => Finset.mem_singleton_self _
  | b :: β => Finset.mem_image.2 ⟨(b, β), Finset.mem_product.2 ⟨Finset.mem_univ _, mem_pats β⟩, rfl⟩

theorem length_pats : ∀ n, ∀ β ∈ pats n, β.length = n
  | 0, β, h => by rw [Finset.mem_singleton.1 h]; rfl
  | n + 1, β, h => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    rw [List.length_cons, length_pats n _ (Finset.mem_product.1 hx).2]

theorem sum_pats (n : Nat) (f : List WotsLeaf → ℝ≥0∞) : ∑ β ∈ pats (n + 1), f β = ∑ b, ∑ β ∈ pats n, f (b :: β) := by
  rw [pats, Finset.sum_image fun x _ y _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2, Finset.sum_product]

/-- Weight of a sequence after the leaves `D`. -/
noncomputable def patW : Finset WotsLeaf → List WotsLeaf → ℝ≥0∞
  | _, [] => 1
  | D, b :: β => wS b * if b ∈ D then (if b.l.val < 2 then patW D β else 0) else pF b.l.val * patW (insert b D) β

/-- Leaves of layer 1 in `D`. -/
noncomputable def ones (D : Finset WotsLeaf) : Nat := (D.filter fun w => w.l.val = 1).card

theorem ones_insert {D : Finset WotsLeaf} {b : WotsLeaf} (hb : b ∉ D) : ones (insert b D) = ones D + if b.l.val = 1 then 1 else 0 := by
  unfold ones; rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem fun hm => hb (Finset.mem_filter.1 hm).1
  · rfl

/-- Weight of a hit on an old leaf. -/
theorem old_le (D : Finset WotsLeaf) (hD : D.card ≤ 25) :
    ∑ b : WotsLeaf, (if b ∈ D then (if b.l.val < 2 then (wS b : ℝ≥0∞) else 0) else 0) ≤ ((25 * 36 + 512 * 36 * ones D : Nat) : ℝ≥0∞) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h : ∀ b ∈ D, (if b.l.val < 2 then (wS b : ℝ≥0∞) else 0) ≤ ((36 + 512 * 36 * if b.l.val = 1 then 1 else 0 : Nat) : ℝ≥0∞) := by
    intro b _
    have hw := wS_le b
    split_ifs with h1 h2 h2
    · rw [h2] at hw; exact_mod_cast hw.trans (by change 512 * 36 ≤ _; omega)
    · rw [show b.l.val = 0 by omega] at hw; exact_mod_cast hw
    · exact bot_le
    · exact bot_le
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← Finset.card_filter]
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right 36 hD) _

/-- Weight of a hit on a new failed leaf. -/
theorem new_le (f : Nat → ℝ≥0∞) : ∑ b : WotsLeaf, (wS b : ℝ≥0∞) * (pF b.l.val * f b.l.val) ≤ ∑ l : Fin 4, (Match2769.wt l.val : ℝ≥0∞) * f l.val := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun b : WotsLeaf => b.l) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.sum_congr rfl (g := fun b : WotsLeaf => (wS b : ℝ≥0∞) * (pF l.val * f l.val)) fun b hb => by rw [(Finset.mem_filter.1 hb).2],
    ← Finset.sum_mul, ← Nat.cast_sum, sum_wS, ← mul_assoc]
  exact mul_le_mul' (Z_pF l.isLt) le_rfl

theorem patsum_le : ∀ (n : Nat) (D : Finset WotsLeaf), D.card + n ≤ 26 → ∑ β ∈ pats n, patW D β ≤ (Match2769.Nc n (ones D) : ℝ≥0∞)
  | 0, D, _ => by rw [pats, Finset.sum_singleton, patW, Match2769.Nc, Nat.cast_one]
  | n + 1, D, h => by
    have ih0 := patsum_le n D (by omega)
    have step : ∀ b : WotsLeaf, ∑ β ∈ pats n, patW D (b :: β) ≤
        (if b ∈ D then (if b.l.val < 2 then (wS b : ℝ≥0∞) else 0) else 0) * Match2769.Nc n (ones D) +
          (wS b : ℝ≥0∞) * (pF b.l.val * Match2769.Nc n (ones D + if b.l.val = 1 then 1 else 0)) := by
      intro b
      simp only [patW, ← Finset.mul_sum]
      by_cases hb : b ∈ D
      · simp only [if_pos hb]
        refine le_trans ?_ le_self_add
        split_ifs
        · exact mul_le_mul' le_rfl ih0
        · rw [Finset.sum_const_zero, mul_zero]; exact bot_le
      · simp only [if_neg hb, zero_mul, zero_add, ← Finset.mul_sum]
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [← ones_insert hb]
        exact patsum_le n (insert b D) (by rw [Finset.card_insert_of_notMem hb]; omega)
    rw [sum_pats]
    refine (Finset.sum_le_sum fun b _ => step b).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    refine (add_le_add (mul_le_mul' (old_le D (by omega)) le_rfl) (new_le fun l => Match2769.Nc n (ones D + if l = 1 then 1 else 0))).trans (le_of_eq ?_)
    rw [Fin.sum_univ_four]
    simp only [Match2769.Nc]
    push_cast
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4).val) = 3 from rfl, if_pos, reduceIte, Nat.add_zero,
      zero_ne_one, OfNat.ofNat_ne_one]
    ring

/-- For a valid sequence, `patW` is the product of the weights and of the failure chances of its leaves. -/
theorem patW_valid : ∀ (β : List WotsLeaf) (D : Finset WotsLeaf), Valid D β →
    (β.map fun b => (wS b : ℝ≥0∞)).prod * ∏ b ∈ β.toFinset \ D, pF b.l.val = patW D β
  | [], D, _ => by rw [patW, List.map_nil, List.prod_nil, List.toFinset_nil, Finset.empty_sdiff, Finset.prod_empty, one_mul]
  | b :: β, D, h => by
    have ih := patW_valid β (insert b D) h.2
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, patW]
    by_cases hb : b ∈ D
    · rw [if_pos hb, if_pos (h.1 hb), mul_assoc, Finset.insert_sdiff_of_mem _ hb]
      rw [Finset.insert_eq_of_mem hb] at ih; rw [ih]
    · rw [if_neg hb, ← ih, Finset.insert_sdiff_of_notMem _ hb, Finset.sdiff_insert]
      have e : insert b (β.toFinset \ D) = insert b ((β.toFinset \ D).erase b) := by ext x; by_cases hx : x = b <;> simp [hx]
      rw [e, Finset.prod_insert (Finset.notMem_erase _ _)]; ring

end ShrincsGolfCandidate.S2769.CapU
