import ShrincsGolfCandidate.Match.UnsentFail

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

attribute [local instance 10] Classical.propDecidable

theorem finite_wotsLeaf : Finite WotsLeaf :=
  Finite.of_injective (β := (l : Fin 4) × TreeN l.val × Fin (htN l.val)) (fun w => ⟨w.l, w.tree, w.leaf⟩) fun a b h => by cases a; cases b; cases h; rfl
noncomputable def fintypeLeaf : Fintype WotsLeaf := @Fintype.ofFinite _ finite_wotsLeaf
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
theorem key_at (l : Fin 4) (p : HTPos) : key (wotsLeafAt l p) = S2769.Tail.leaf l p := Prod.ext rfl (below_wotsLeafAt p l)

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

theorem wS_le (w : WotsLeaf) : wS w ≤ S2769.Tail.bw w.l.val := by
  have h1 := fibre_mono (wotsLeafAt w.l) key (S2769.Tail.leaf w.l) (key_at w.l) w HTPos.slot
  have h2 := S2769.Tail.fibre w.l (key w)
  unfold wS
  generalize S2769.Tail.bw w.l.val = B at *
  convert h1.trans h2

theorem sum_wS (l : Fin 4) : ∑ w with w.l = l, wS w = Match2769.Z := by
  rw [← S2769.Tail.sum_slot, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.filter fun w : WotsLeaf => w.l = l) (g := wotsLeafAt l)
    fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.1 hw).2]; rfl

theorem Z_pF {l : Nat} (hl : l < 4) : (Match2769.Z : ℝ≥0∞) * pF l ≤ Match2769.wt l := by
  have h : (((Match2769.Z : ℚ) * Match2769.pL l : ℚ) : ℝ) ≤ ((Match2769.wt l : ℚ) : ℝ) := by exact_mod_cast (Match2769.fresh l hl).2
  have e : ((Match2769.pL l : ℚ) : ℝ) = S2769.Tail.pR l := by rw [← S2769.Tail.pR_eq]; rfl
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
