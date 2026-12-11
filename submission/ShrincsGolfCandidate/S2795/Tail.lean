import ShrincsGolfCandidate.S2795.Pos
import ShrincsGolfCandidate.S2795.TailNum

/-!
# Failed leaves and the weight of the usable positions (`Tail.lean`)

If the usable weight is below the limit, then in some layer `l` at least `t l` leaves failed. The union bound over the sets of
`t l` leaves needs only a bound on joint failures, not independence. The definitions of `Security.lean` (`leafOf`, `alive`,
`pLeaf`, `FailLaw`, `ofQ`) are written out in `core`, so `Security.lean` can import this file.
-/

namespace ShrincsGolfCandidate.S2795.Tail

open ShrincsGolf OracleComp OracleSpec
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

/-! ### General part -/

section General
variable {P X : Type} [Fintype P] [DecidableEq X]

open Classical in
/-- Lost weight: below `M`, some layer has at least `t l` failed leaves. -/
theorem exists_layer (w : P → Nat) (leaf : Fin 4 → P → X) (F : Set X) (bw t : Fin 4 → Nat) {M : Nat}
    (hb : ∀ l x, ∑ p with leaf l p = x, w p ≤ bw l) (h : M + ∑ l, bw l * (t l - 1) ≤ ∑ p, w p)
    (hlt : ∑ p with ∀ l, leaf l p ∉ F, w p < M) :
    ∃ l, t l ≤ ((Finset.univ.image (leaf l)).filter (· ∈ F)).card := by
  by_contra hno
  push Not at hno
  have hlayer : ∀ l, ∑ p with leaf l p ∈ F, w p ≤ bw l * (t l - 1) := fun l => by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ.image (leaf l)).filter (· ∈ F)) (g := leaf l)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), (Finset.mem_filter.mp hp).2⟩)]
    refine (Finset.sum_le_card_nsmul _ _ (bw l) fun x _ => ?_).trans ?_
    · refine (Finset.sum_le_sum_of_subset fun p hp => ?_).trans (hb l x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    · rw [smul_eq_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hno l))
  have hdead : ∑ p with ¬ ∀ l, leaf l p ∉ F, w p ≤ ∑ l, ∑ p with leaf l p ∈ F, w p := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hp
    · exact Nat.zero_le _
    · push Not at hp
      obtain ⟨l, hl⟩ := hp
      exact (if_pos hl).ge.trans (Finset.single_le_sum (f := fun l => if leaf l p ∈ F then w p else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => ∀ l, leaf l p ∉ F) w
  have := hdead.trans (Finset.sum_le_sum fun l _ => hlayer l)
  omega

open Classical in
/-- Union bound over the layers and the sets of `t l` leaves. -/
theorem prob_le {Env : Type} (σ : ProbComp Env) (fails : Env → Set X) (w : P → Nat) (leaf : Fin 4 → P → X)
    (bw t n : Fin 4 → Nat) (c : X → ℝ≥0∞) (pr : Fin 4 → ℝ≥0∞) {M : Nat}
    (hF : ∀ F : Finset X, Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤ ∏ x ∈ F, c x) (hc : ∀ l p, c (leaf l p) = pr l)
    (hn : ∀ l, (Finset.univ.image (leaf l)).card ≤ n l)
    (hb : ∀ l x, ∑ p with leaf l p = x, w p ≤ bw l) (h : M + ∑ l, bw l * (t l - 1) ≤ ∑ p, w p) :
    Pr[fun e => ∑ p with ∀ l, leaf l p ∉ fails e, w p < M | σ] ≤ ∑ l, ((n l).choose (t l) : ℝ≥0∞) * pr l ^ t l := by
  have h1 : Pr[fun e => ∑ p with ∀ l, leaf l p ∉ fails e, w p < M | σ] ≤
      Pr[fun e => ∃ l ∈ (Finset.univ : Finset (Fin 4)), ∃ S ∈ (Finset.univ.image (leaf l)).powersetCard (t l), ∀ x ∈ S, x ∈ fails e | σ] := by
    refine probEvent_mono fun e _ he => ?_
    obtain ⟨l, hl⟩ := exists_layer w leaf (fails e) bw t hb h he
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hl
    exact ⟨l, Finset.mem_univ l, S, Finset.mem_powersetCard.mpr ⟨hS.trans (Finset.filter_subset _ _), hcard⟩,
      fun x hx => (Finset.mem_filter.mp (hS hx)).2⟩
  refine h1.trans ((probEvent_exists_finset_le_sum _ σ _).trans (Finset.sum_le_sum fun l _ => ?_))
  refine (probEvent_exists_finset_le_sum _ σ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (pr l ^ t l) fun S hS => ?_).trans ?_
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    refine (hF S).trans (le_of_eq ?_)
    rw [Finset.prod_congr rfl (g := fun _ => pr l), Finset.prod_const, hcard]
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (hsub hx)
    exact hc l p
  · rw [Finset.card_powersetCard, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast Nat.choose_le_choose (t l) (hn l)) le_rfl

/-- Weight behind leaf `x`, if the leaf and `f p` determine `p`. -/
theorem fibre_le {β : Type} [Fintype β] [DecidableEq β] (u : P → X) (x : X) (w : P → Nat) (f : P → β) (g : β → Nat)
    (hf : ∀ p q, u p = u q → f p = f q → p = q) (hw : ∀ p, w p ≤ g (f p)) : ∑ p with u p = x, w p ≤ ∑ b, g b :=
  (Finset.sum_le_sum fun p _ => hw p).trans ((Finset.sum_image (f := g) (g := f) fun p hp q hq h =>
    hf p q ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h).ge.trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))

theorem card_le {β : Type} [Fintype β] [DecidableEq β] (u : P → X) (f : P → β) (g : β → X) (h : ∀ p, u p = g (f p)) :
    (Finset.univ.image u).card ≤ Fintype.card β := by
  refine (Finset.card_le_card (t := Finset.univ.image g) fun x hx => ?_).trans Finset.card_image_le
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨f p, Finset.mem_univ _, (h p).symm⟩

end General

/-! ### The hypertree -/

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

/-- Largest weight behind one leaf. -/
def bw : Nat → Nat | 0 => 36 | 1 => 512 * 36 | 2 => 512 * Sheet.Z1 * 6 | _ => 2 ^ 18 * Sheet.Z1 * 6

theorem upper {l : Fin 4} {p q : HTPos} (h : leaf l p = leaf l q) :
    p.lf3.val = q.lf3.val ∧ (l.val ≤ 2 → p.lf2.val = q.lf2.val) ∧ (l.val ≤ 1 → p.lf1.val = q.lf1.val) ∧ (l.val = 0 → p.lf0.val = q.lf0.val) := by
  have h := congrArg Prod.snd h
  have := p.lt; have := q.lt
  fin_cases l <;> simp only [leaf, htBitOffset, HTPos.nat] at h <;> refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp_all <;> omega

theorem g1 : ∑ _b : Fin (htN 0), 36 = 512 * 36 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
theorem sum_snd {a b s : Nat} (f : Fin b → Nat) (h : ∑ y, f y = s) : ∑ x : Fin a × Fin b, f x.2 * 6 = a * s * 6 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
theorem sum_snd2 {a c b s : Nat} (f : Fin b → Nat) (h : ∑ y, f y = s) : ∑ x : Fin a × Fin c × Fin b, f x.2.2 * 6 = a * c * s * 6 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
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
        rw [hl]; have := p.lt; simp only [htBitOffset, HTPos.nat]; omega))
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  · have h := key (fun p => (p.lf3, p.lf2)) (fun b => (l, b.2.val + b.1.val * 2 ^ 9)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf2.val + p.lf3.val * 2 ^ 9
        rw [hl]; have := p.lt; simp only [htBitOffset, HTPos.nat]; omega))
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  · have h := key (fun p => p.lf3) (fun b => (l, b.val)) (fun p => Prod.ext rfl (by
        change p.nat / 2 ^ htBitOffset l.val = p.lf3.val
        rw [hl]; have := p.lt; simp only [htBitOffset, HTPos.nat]; omega))
    rw [Fintype.card_fin] at h
    exact h.trans (by decide +kernel)

theorem loss_strong : Sheet.Zm + ∑ l : Fin 4, bw l.val * (failStrong l.val - 1) ≤ Sheet.Z := by decide +kernel
theorem loss_weak : Sheet.Zw + ∑ l : Fin 4, bw l.val * (failWeak l.val - 1) ≤ Sheet.Z := by decide +kernel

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
  ⟨tail_le σ fails failStrong hF loss_strong (sum_strong.trans (by norm_num)),
    tail_le σ fails failWeak hF loss_weak (sum_weak.trans (by norm_num))⟩

end ShrincsGolfCandidate.S2795.Tail
