import ShrincsGolfCandidate.RhoB2.PairLocalIdentities
import ShrincsGolfCandidate.RhoB2.PairTables

/-!
# RHO-B2 · leaf-tree symmetry: local counts depend only on the LCA depth (`F3` cross-visitor identity)

* `TreeAut σ`: a leaf permutation preserving every prefix relation; `xorAut m` and the subtree flip
  `subAut` are tree automorphisms;
* every pair of leaves diverging at depth `d` is mapped to the canonical pair `(0, 2^(5-d))`
  (`canon_exists`);
* `locf`, `locf2`, `locJ`, `locF` are invariant under tree automorphisms, hence
  `locF n ℓ ℓ' v x = locF n 0 (canon d) v x` (**`F3` cross-visitor identity**: the single-target cover
  count with `x` priors pinned at a depth-`d` leaf is a function of `(n, v, x, d)`), and similarly for
  `J`, `f`, `f2`;
* `tablesSound_of_canonical`: RHO-B1 only has to certify the tables at the canonical leaves.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

/-- A leaf permutation preserving all root-to-depth-`j` prefix relations. -/
def TreeAut (σ : Fin 64 ≃ Fin 64) : Prop :=
  ∀ (j : ℕ) (a b : Fin 64), sharesPrefix j (σ a) (σ b) ↔ sharesPrefix j a b

theorem TreeAut.divergesAt {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (j : Fin 6) (a b : Fin 64) :
    divergesAt j (σ a) (σ b) ↔ divergesAt j a b := by
  unfold RhoB2.divergesAt; rw [h, h]

theorem TreeAut.reqV {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (ℓ ℓ' : Fin 64) (x y : Fin 7 → ℕ) (i : Fin 7) :
    RhoB2.reqV (σ ℓ, x) (σ ℓ', y) i ↔ RhoB2.reqV (ℓ, x) (ℓ', y) i := by
  unfold RhoB2.reqV
  by_cases hi : i.val < 6
  · simp only [hi, ↓reduceDIte]
    rw [h.divergesAt, h]
  · simp only [hi, ↓reduceDIte]
    rw [σ.injective.eq_iff]

theorem TreeAut.trans {σ τ : Fin 64 ≃ Fin 64} (h1 : TreeAut σ) (h2 : TreeAut τ) : TreeAut (σ.trans τ) := by
  intro j a b; simp only [Equiv.trans_apply]; rw [h2, h1]

/-! ### Invariance of the local counts -/

section Invariance

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

def liftLR (σ : Fin 64 ≃ Fin 64) : LR C ≃ LR C := Equiv.prodCongr σ (Equiv.refl C)

theorem hitL_aut {ι : Type*} [Fintype ι] (σ : Fin 64 ≃ Fin 64) (p : ι → LR C) (ℓ : Fin 64) :
    hitL (fun a => liftLR σ (p a)) (σ ℓ) = hitL p ℓ := by
  unfold hitL liftLR
  apply Finset.sum_congr rfl; intro a _
  simp [σ.injective.eq_iff]

theorem covAll_aut {ι : Type*} {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (ℓ : Fin 64) (e : C) (p : ι → LR C) :
    covAll dig (σ ℓ, e) (fun a => liftLR σ (p a)) ↔ covAll dig (ℓ, e) p := by
  unfold covAll req liftLR
  apply forall_congr'; intro i
  apply exists_congr; intro a
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact h.reqV ℓ (p a).1 (dig e) (dig (p a).2) i

/-- Reindex a sum over prior families along a leaf permutation. -/
theorem sum_arrow_aut {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (σ : Fin 64 ≃ Fin 64)
    (F : (ι → LR C) → M) : ∑ p : ι → LR C, F (fun a => liftLR σ (p a)) = ∑ p : ι → LR C, F p :=
  Fintype.sum_equiv ((Equiv.refl ι).arrowCongr (liftLR σ)) _ _ (fun _ => rfl)

theorem locF_aut {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (n : ℕ) (ℓ ℓ' : Fin 64) (v x : ℕ) :
    locF dig n (σ ℓ) (σ ℓ') v x = locF dig n ℓ ℓ' v x := by
  unfold locF
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [← sum_arrow_aut σ]
  apply Finset.sum_congr rfl; intro p _
  simp only [hitL_aut, covAll_aut dig h]

theorem locf_aut {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    locf dig n (σ ℓ) v = locf dig n ℓ v := by
  unfold locf
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [← sum_arrow_aut σ]
  apply Finset.sum_congr rfl; intro p _
  simp only [hitL_aut, covAll_aut dig h]

theorem locJ_aut {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (n : ℕ) (ℓ1 ℓ2 : Fin 64) (v1 v2 : ℕ) :
    locJ dig n (σ ℓ1) (σ ℓ2) v1 v2 = locJ dig n ℓ1 ℓ2 v1 v2 := by
  unfold locJ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e1 _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e2 _
  rw [← sum_arrow_aut σ]
  apply Finset.sum_congr rfl; intro p _
  simp only [hitL_aut, covAll_aut dig h]

theorem locf2_aut {σ : Fin 64 ≃ Fin 64} (h : TreeAut σ) (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    locf2 dig n (σ ℓ) v = locf2 dig n ℓ v := locJ_aut dig h n ℓ ℓ v v

end Invariance

/-! ### Tree automorphisms: `xor` masks and subtree flips -/

theorem xor_div_two_pow (a m k : ℕ) : (a ^^^ m) / 2 ^ k = (a / 2 ^ k) ^^^ (m / 2 ^ k) := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib]

theorem xor_cancel_iff (a b m : ℕ) : a ^^^ m = b ^^^ m ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ m) h
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
  · intro h; rw [h]

theorem xor_lt64 (a m : Fin 64) : a.val ^^^ m.val < 64 :=
  Nat.xor_lt_two_pow (n := 6) a.isLt m.isLt

/-- `a ↦ a xor m`. -/
def xorAut (m : Fin 64) : Fin 64 ≃ Fin 64 where
  toFun a := ⟨a.val ^^^ m.val, xor_lt64 a m⟩
  invFun a := ⟨a.val ^^^ m.val, xor_lt64 a m⟩
  left_inv a := Fin.ext (by simp [Nat.xor_assoc, Nat.xor_self])
  right_inv a := Fin.ext (by simp [Nat.xor_assoc, Nat.xor_self])

theorem xorAut_apply (m a : Fin 64) : (xorAut m a).val = a.val ^^^ m.val := rfl

theorem xorAut_tree (m : Fin 64) : TreeAut (xorAut m) := by
  intro j a b
  unfold sharesPrefix
  rw [xorAut_apply, xorAut_apply, xor_div_two_pow, xor_div_two_pow, xor_cancel_iff]

/-- `xor` by a mask below depth `d+1` keeps the depth-`(d+1)` prefix. -/
theorem sharesPrefix_xor_low (d : ℕ) (hd : d ≤ 5) (a m : Fin 64) (hm : m.val < 2 ^ (5 - d)) (j : ℕ)
    (hj : j ≤ d + 1) : sharesPrefix j (xorAut m a) a := by
  unfold sharesPrefix
  rw [xorAut_apply, xor_div_two_pow]
  have : m.val / 2 ^ (6 - j) = 0 := by
    rw [Nat.div_eq_zero_iff_lt (by positivity)]
    calc m.val < 2 ^ (5 - d) := hm
      _ ≤ 2 ^ (6 - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [this, Nat.xor_zero]

/-- Flip the mask `m` (below depth `d+1`) inside the depth-`(d+1)` subtree containing `w`. -/
def subFun (d : ℕ) (w m : Fin 64) (a : Fin 64) : Fin 64 :=
  if sharesPrefix (d + 1) a w then xorAut m a else a

theorem subFun_invol (d : ℕ) (hd : d ≤ 5) (w m : Fin 64) (hm : m.val < 2 ^ (5 - d)) (a : Fin 64) :
    subFun d w m (subFun d w m a) = a := by
  unfold subFun
  by_cases ha : sharesPrefix (d + 1) a w
  · rw [if_pos ha]
    have h2 : sharesPrefix (d + 1) (xorAut m a) w :=
      sharesPrefix_trans (sharesPrefix_xor_low d hd a m hm (d + 1) le_rfl) ha
    rw [if_pos h2]
    exact (xorAut m).left_inv a
  · rw [if_neg ha, if_neg ha]

def subAut (d : ℕ) (hd : d ≤ 5) (w m : Fin 64) (hm : m.val < 2 ^ (5 - d)) : Fin 64 ≃ Fin 64 where
  toFun := subFun d w m
  invFun := subFun d w m
  left_inv := subFun_invol d hd w m hm
  right_inv := subFun_invol d hd w m hm

theorem sharesPrefix_le6 {j : ℕ} {a b : Fin 64} (hj : 6 < j) : sharesPrefix j a b ↔ sharesPrefix 6 a b := by
  unfold sharesPrefix; rw [show 6 - j = 0 by omega]

theorem subAut_tree (d : ℕ) (hd : d ≤ 5) (w m : Fin 64) (hm : m.val < 2 ^ (5 - d)) :
    TreeAut (subAut d hd w m hm) := by
  intro j a b
  show sharesPrefix j (subFun d w m a) (subFun d w m b) ↔ sharesPrefix j a b
  have hlow : ∀ x : Fin 64, ∀ k, k ≤ d + 1 → sharesPrefix k (xorAut m x) x :=
    fun x k hk => sharesPrefix_xor_low d hd x m hm k hk
  -- reduce `j > 6` to `j = 6`
  wlog hj6 : j ≤ 6 generalizing j
  · rw [sharesPrefix_le6 (j := j) (a := subFun d w m a) (b := subFun d w m b) (by omega),
      sharesPrefix_le6 (j := j) (a := a) (b := b) (by omega)]
    exact this 6 le_rfl
  unfold subFun
  by_cases ha : sharesPrefix (d + 1) a w <;> by_cases hb : sharesPrefix (d + 1) b w
  · rw [if_pos ha, if_pos hb]; exact xorAut_tree m j a b
  · rw [if_pos ha, if_neg hb]
    by_cases hj : j ≤ d + 1
    · constructor
      · intro h; exact sharesPrefix_trans ((sharesPrefix_symm _ _ _).mp (hlow a j hj)) h
      · intro h; exact sharesPrefix_trans (hlow a j hj) h
    · have nab : ¬ sharesPrefix j a b := fun h =>
        hb (sharesPrefix_trans ((sharesPrefix_symm _ _ _).mp (sharesPrefix_mono (by omega) hj6 h)) ha)
      have nab' : ¬ sharesPrefix j (xorAut m a) b := fun h =>
        hb (sharesPrefix_trans ((sharesPrefix_symm _ _ _).mp (sharesPrefix_mono (by omega) hj6 h))
          (sharesPrefix_trans (hlow a (d + 1) le_rfl) ha))
      exact ⟨fun h => absurd h nab', fun h => absurd h nab⟩
  · rw [if_neg ha, if_pos hb]
    by_cases hj : j ≤ d + 1
    · constructor
      · intro h; exact sharesPrefix_trans h (hlow b j hj)
      · intro h; exact sharesPrefix_trans h ((sharesPrefix_symm _ _ _).mp (hlow b j hj))
    · have nab : ¬ sharesPrefix j a b := fun h =>
        ha (sharesPrefix_trans (sharesPrefix_mono (by omega) hj6 h) hb)
      have nab' : ¬ sharesPrefix j a (xorAut m b) := fun h =>
        ha (sharesPrefix_trans (sharesPrefix_mono (by omega) hj6 h)
          (sharesPrefix_trans (hlow b (d + 1) le_rfl) hb))
      exact ⟨fun h => absurd h nab', fun h => absurd h nab⟩
  · rw [if_neg ha, if_neg hb]

/-! ### Canonical pair of leaves at LCA depth `d` -/

/-- `2^(5-d)`: diverges from leaf `0` exactly at depth `d`. -/
def canon (d : Fin 6) : Fin 64 := ⟨2 ^ (5 - d.val), by
  calc 2 ^ (5 - d.val) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ < 64 := by norm_num⟩

theorem canon_div (d : Fin 6) : divergesAt d (canon d) 0 := by
  unfold divergesAt sharesPrefix canon
  simp only [Fin.val_zero, Nat.zero_div]
  constructor
  · rw [Nat.div_eq_zero_iff_lt (by positivity)]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · rw [show 6 - (d.val + 1) = 5 - d.val by omega, Nat.div_self (by positivity)]
    omega

theorem canon_exists (d : Fin 6) (ℓ ℓ' : Fin 64) (h : divergesAt d ℓ' ℓ) :
    ∃ σ : Fin 64 ≃ Fin 64, TreeAut σ ∧ σ ℓ = 0 ∧ σ ℓ' = canon d := by
  set w := xorAut ℓ ℓ' with hw
  have h0 : xorAut ℓ ℓ = 0 := Fin.ext (by simp [xorAut_apply, Nat.xor_self])
  have hdw : divergesAt d w 0 := by
    rw [hw, ← h0]; exact ((xorAut_tree ℓ).divergesAt d ℓ' ℓ).mpr h
  have hdc := canon_div d
  -- `w` and `canon d` share the depth-`(d+1)` prefix
  have hsh : sharesPrefix (d.val + 1) w (canon d) := by
    have a1 := hdw.1
    have a2 := hdc.1
    unfold sharesPrefix at a1 a2 ⊢
    have hn1 := hdw.2
    have hn2 := hdc.2
    unfold sharesPrefix at hn1 hn2
    simp only [Fin.val_zero, Nat.zero_div] at a1 a2 hn1 hn2
    rw [show 6 - (d.val + 1) = 5 - d.val by omega] at hn1 hn2 ⊢
    have e1 : 6 - d.val = (5 - d.val) + 1 := by omega
    rw [e1, pow_succ, ← Nat.div_div_eq_div_mul] at a1 a2
    have b1 : w.val / 2 ^ (5 - d.val) < 2 := by
      by_contra hc
      have : w.val / 2 ^ (5 - d.val) / 2 ≥ 1 := by omega
      omega
    have b2 : (canon d).val / 2 ^ (5 - d.val) < 2 := by
      by_contra hc
      have : (canon d).val / 2 ^ (5 - d.val) / 2 ≥ 1 := by omega
      omega
    omega
  set m : Fin 64 := xorAut (canon d) w with hmd
  have hm : m.val < 2 ^ (5 - d.val) := by
    have := sharesPrefix_xor_low 0 (by omega) 0 0 (by simp) 0 (by omega)
    have e : m.val / 2 ^ (5 - d.val) = 0 := by
      rw [hmd, xorAut_apply, xor_div_two_pow]
      unfold sharesPrefix at hsh
      rw [show 6 - (d.val + 1) = 5 - d.val by omega] at hsh
      rw [hsh, Nat.xor_self]
    rwa [Nat.div_eq_zero_iff_lt (by positivity)] at e
  refine ⟨(xorAut ℓ).trans (subAut d.val (by omega) w m hm),
    (xorAut_tree ℓ).trans (subAut_tree d.val (by omega) w m hm), ?_, ?_⟩
  · show subFun d.val w m (xorAut ℓ ℓ) = 0
    rw [h0]; unfold subFun
    rw [if_neg (fun hc => hdw.2 ((sharesPrefix_symm _ _ _).mp hc))]
  · show subFun d.val w m (xorAut ℓ ℓ') = canon d
    rw [← hw]; unfold subFun
    rw [if_pos (show sharesPrefix (d.val + 1) w w from rfl)]
    apply Fin.ext
    show (ℓ'.val ^^^ ℓ.val) ^^^ ((ℓ'.val ^^^ ℓ.val) ^^^ (canon d).val) = (canon d).val
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ### Depth invariance (the cross-visitor identity) and canonical table obligations -/

section Depth

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- **`F3` cross-visitor identity**: `x` priors pinned at a leaf diverging at depth `d`. -/
theorem locF_depth_invariant (n : ℕ) {d : Fin 6} {ℓ ℓ' : Fin 64} (h : divergesAt d ℓ' ℓ) (v x : ℕ) :
    locF dig n ℓ ℓ' v x = locF dig n 0 (canon d) v x := by
  obtain ⟨σ, hσ, h1, h2⟩ := canon_exists d ℓ ℓ' h
  rw [← locF_aut dig hσ, h1, h2]

theorem locJ_depth_invariant (n : ℕ) {d : Fin 6} {ℓ1 ℓ2 : Fin 64} (h : divergesAt d ℓ2 ℓ1) (v1 v2 : ℕ) :
    locJ dig n ℓ1 ℓ2 v1 v2 = locJ dig n 0 (canon d) v1 v2 := by
  obtain ⟨σ, hσ, h1, h2⟩ := canon_exists d ℓ1 ℓ2 h
  rw [← locJ_aut dig hσ, h1, h2]

theorem locf_leaf_invariant (n : ℕ) (ℓ : Fin 64) (v : ℕ) : locf dig n ℓ v = locf dig n 0 v := by
  have h0 : xorAut ℓ ℓ = 0 := Fin.ext (by simp [xorAut_apply, Nat.xor_self])
  rw [← locf_aut dig (xorAut_tree ℓ), h0]

theorem locf2_leaf_invariant (n : ℕ) (ℓ : Fin 64) (v : ℕ) : locf2 dig n ℓ v = locf2 dig n 0 v := by
  have h0 : xorAut ℓ ℓ = 0 := Fin.ext (by simp [xorAut_apply, Nat.xor_self])
  rw [← locf2_aut dig (xorAut_tree ℓ), h0]

/-- **RHO-B1 needs only the canonical leaves** `(0, canon d)`. -/
theorem tablesSound_of_canonical (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ n v, 1 ≤ n → n ≤ 10 → 1 ≤ v → v ≤ n →
      locf dig n 0 v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 1) * fUb n v)
    (hf2 : ∀ n v, 1 ≤ n → n ≤ 10 → 1 ≤ v → v ≤ n →
      locf2 dig n 0 v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 2) * f2Ub n v)
    (hJ : ∀ n v1 v2 (d : Fin 6), n ≤ 10 → 1 ≤ v1 → 1 ≤ v2 → v1 + v2 ≤ n →
      locJ dig n 0 (canon d) v1 v2 * 2 ^ K ≤ cfg2 n v1 v2 * Fintype.card C ^ (n + 2) * JUb n v1 v2 d.val)
    (hF3 : ∀ n v x (d : Fin 6), n ≤ 10 → 1 ≤ v → v + x ≤ n →
      locF dig n 0 (canon d) v x * 2 ^ K ≤ cfg2 n v x * Fintype.card C ^ (n + 1) * F3Ub n v x d.val) :
    TablesSound dig K fUb f2Ub JUb F3Ub where
  f n v ℓ h1 h2 h3 h4 := by rw [locf_leaf_invariant]; exact hf n v h1 h2 h3 h4
  f2 n v ℓ h1 h2 h3 h4 := by rw [locf2_leaf_invariant]; exact hf2 n v h1 h2 h3 h4
  J n v1 v2 ℓ1 ℓ2 d h1 h2 h3 h4 hd := by rw [locJ_depth_invariant dig n hd]; exact hJ n v1 v2 d h1 h2 h3 h4
  F3 n v x ℓ ℓ' d h1 h2 h3 hd := by rw [locF_depth_invariant dig n hd]; exact hF3 n v x d h1 h2 h3

end Depth

end ShrincsGolfCandidate.RhoB2
