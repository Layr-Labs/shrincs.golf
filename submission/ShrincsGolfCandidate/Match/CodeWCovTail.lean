import ShrincsGolfCandidate.Match.CodeWCovGame
import ShrincsGolfCandidate.S2795.Tail
/-! # Failed leaves at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovTail.lean` (`CodeWCovTail.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Tail

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.S2795.Tail (tail_with_cap tail_stirling_ratio tail_num one_add_pow_le_two sum_snd prob_le card_le sum_snd2 fibre_le exists_layer)
export Match2769 (nLeaf bw)

noncomputable def pR (l : Nat) : ℝ := ((2 : ℝ) ^ Sheet.B l)⁻¹ + ((Sheet.q l : ℝ) / 10 ^ 7) ^ 14
theorem pR_nonneg (l : Nat) : 0 ≤ pR l := by unfold pR; positivity

/-- One layer below the top: `n` leaves, limit `k`. -/
theorem layer {l n k E : Nat} (hk : k ≤ Match2769.fw l) (hl : l < 3) (h : (n.choose k : ℝ) * (((2 : ℝ) ^ Sheet.B l)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹) :
    (n.choose k : ℝ) * pR l ^ k ≤ 2 * ((2 : ℝ) ^ E)⁻¹ := by
  refine tail_with_cap (by positivity) h ?_
  have h1 : (((Match2769.fw l : ℚ) * (2 ^ Sheet.B l * (Sheet.q l / 10 ^ 7) ^ 14) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast (Match2769.skip_small l hl).1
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

theorem loss_strong : Sheet.Zm + ∑ l : Fin 4, bw l.val * (Match2769.fs l.val - 1) ≤ Sheet.Z := by decide +kernel
theorem loss_weak : Sheet.Zw + ∑ l : Fin 4, bw l.val * (Match2769.fw l.val - 1) ≤ Sheet.Z := by decide +kernel
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 1024 ∧ p.lf2.val < 512 ∧ p.lf3.val < 512 :=
  ⟨p.lf0.isLt, p.lf1.isLt.trans_le (by decide), p.lf2.isLt, p.lf3.isLt.trans_le (by decide)⟩

section General
variable {P X : Type} [Fintype P] [DecidableEq X]

end General

def leaf (l : Fin 4) (p : HTPos) : Fin 4 × Nat := (l, p.nat / 2 ^ htBitOffset l.val)

theorem sum_lw1 : ∑ b : Fin (htN 1), lw 1 b.val = Sheet.Z1 := by decide +kernel
theorem sum_lw3 : ∑ b : Fin (htN 3), lw 3 b.val = Sheet.Z3 := by decide +kernel
theorem lw_le (l lf : Nat) : lw l lf ≤ 6 := by unfold lw; split <;> omega
theorem slot_le (p : HTPos) : p.slot ≤ 36 := Nat.mul_le_mul (lw_le _ _) (lw_le _ _)

theorem ext_pos {p q : HTPos} (h0 : p.lf0.val = q.lf0.val) (h1 : p.lf1.val = q.lf1.val) (h2 : p.lf2.val = q.lf2.val)
    (h3 : p.lf3.val = q.lf3.val) : p = q := by
  cases p; cases q; simp only [HTPos.mk.injEq]; exact ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩

theorem sum_slot : ∑ p : HTPos, p.slot = Sheet.Z := by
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
theorem g2 : ∑ b : Fin (htN 0) × Fin (htN 1), lw 1 b.2.val * 6 = 512 * Sheet.Z1 * 6 := sum_snd (fun y => lw 1 y.val) sum_lw1
theorem g3 : ∑ b : Fin (htN 0) × Fin (htN 2) × Fin (htN 1), lw 1 b.2.2.val * 6 = 2 ^ 18 * Sheet.Z1 * 6 :=
  (sum_snd2 (fun y => lw 1 y.val) sum_lw1).trans (congrArg (· * Sheet.Z1 * 6) (by decide : htN 0 * htN 2 = 2 ^ 18))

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

theorem pR_eq (l : Nat) : (((1 / 2 ^ Sheet.B l + (Sheet.q l / 10 ^ 7) ^ 14 : ℚ)) : ℝ) = pR l := by unfold pR; push_cast; rw [one_div]

open Classical in
theorem tail_le {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (t : Nat → Nat) {M : Nat} {ε : ℝ}
    (hF : ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤
      ∏ x ∈ F, ENNReal.ofReal ((1 / 2 ^ Sheet.B x.1.val + (Sheet.q x.1.val / 10 ^ 7) ^ 14 : ℚ) : ℝ))
    (h : M + ∑ l : Fin 4, bw l.val * (t l.val - 1) ≤ Sheet.Z)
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
      ∏ x ∈ F, ENNReal.ofReal ((1 / 2 ^ Sheet.B x.1.val + (Sheet.q x.1.val / 10 ^ 7) ^ 14 : ℚ) : ℝ)) :
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails e) < Sheet.Zm | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 24 : ℚ) : ℝ) ∧
    Pr[fun e => wgt (Finset.univ.filter fun p => ∀ l, leaf l p ∉ fails e) < Sheet.Zw | σ] ≤ ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) :=
  ⟨tail_le σ fails Match2769.fs hF loss_strong (sum_strong.trans (by norm_num)),
    tail_le σ fails Match2769.fw hF loss_weak (sum_weak.trans (by norm_num))⟩

end ShrincsGolfCandidate.KeyW.Tail

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- The usable positions keep enough weight (`Tail.lean`). -/
theorem alive_tail {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (h : FailLaw σ fails) :
    Pr[fun e => wgt (alive (fails e)) < Sheet.Zm | σ] ≤ ofQ (1 / 2 ^ 24) ∧
    Pr[fun e => wgt (alive (fails e)) < Sheet.Zw | σ] ≤ ofQ (1 / 2 ^ 160) := Tail.core σ fails h

end ShrincsGolfCandidate.KeyW.Security
