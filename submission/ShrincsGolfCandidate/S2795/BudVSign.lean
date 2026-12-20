-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudVLayer
import ShrincsGolfCandidate.S2795.BudVDigest

/-! # Signing moment: the digest loop and `V_signIdeal_le_proof` (`BudVSign.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

abbrev Skip (b3 : List Nat) (b2 : List (Nat × Nat)) (p : HTPos) : Prop := p.lf3.val ∈ b3 ∨ (p.lf3.val, p.lf2.val) ∈ b2
abbrev Old (dl : List (Nat × Nat × Nat)) (p : HTPos) : Prop := (p.lf3.val, p.lf2.val, p.lf1.val) ∈ dl

structure Inv (r0 : RVal) (msg : Message) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) (dl : List (Nat × Nat × Nat)) (c : RCache) : Prop where
  msg : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg (rAt r0 s) msg) = none
  up : ∀ p, ¬ Skip b3 b2 p → ∀ l, 2 ≤ l → l < 4 → ∀ q, cov l p q → c q = none
  low : ∀ p, ¬ Skip b3 b2 p → ¬ Old dl p → ∀ l, l < 2 → ∀ q, cov l p q → c q = none
  len : b3.length + b2.length ≤ rej
  old : dl.length ≤ rej

theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS) (e : rAt r0 s = rAt r0 s') : s = s' := by
  unfold rAt at e
  have h := congrArg BitVec.toNat (add_left_cancel e)
  have b : M_FTS < 2 ^ R_BITS := by decide
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hs.trans b), Nat.mod_eq_of_lt (hs'.trans b)] at h

variable {r0 : RVal} {msg : Message} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)} {dl : List (Nat × Nat × Nat)} {c : RCache}

theorem cov_ne {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) (r : RVal) (m : Message) : q ≠ wireHMsg r m := by
  rintro rfl
  have := tag_cov h
  rw [queryTag_wireHMsg] at this; exact absurd this (by decide)

theorem Inv.digest (h : Inv r0 msg trial rej b3 b2 dl c) (ht : trial < M_FTS) (u : BitVec 256) :
    Inv r0 msg (trial + 1) rej b3 b2 dl (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := by
  refine ⟨fun s hs hb => ?_, fun p hp l h2 h4 q hq => ?_, fun p hp hd l hl q hq => ?_, h.len, h.old⟩
  · rw [QueryCache.cacheQuery_of_ne]
    · exact h.msg s (by omega) hb
    · intro e; have := rAt_inj hb ht (wireHMsg_inj e).1; omega
  · rw [QueryCache.cacheQuery_of_ne _ _ (cov_ne hq _ _)]; exact h.up p hp l h2 h4 q hq
  · rw [QueryCache.cacheQuery_of_ne _ _ (cov_ne hq _ _)]; exact h.low p hp hd l hl q hq

theorem Inv.reject {c0 : RCache} (h : Inv r0 msg trial rej b3 b2 dl c0) (g : HTPos) {l0 : Nat} (hl0 : l0 < 4) (hs : Sub c0 g (l0 + 1) c) :
    ∃ dl', Inv r0 msg trial (rej + 1) (if l0 = 3 then g.lf3.val :: b3 else b3) (if l0 = 2 then (g.lf3.val, g.lf2.val) :: b2 else b2) dl' c := by
  have keep : ∀ q, c0 q = none → 2 ≤ queryTag q → (∀ l ≤ l0, ¬ cov l g q) → c q = none := fun q h0 h2 hn =>
    hs q h0 (by rintro (hl | ⟨l, hl, hc⟩); exacts [by rw [Low] at hl; omega, hn l (by omega) hc])
  have back : ∀ p, ¬ Skip (if l0 = 3 then g.lf3.val :: b3 else b3) (if l0 = 2 then (g.lf3.val, g.lf2.val) :: b2 else b2) p →
      ¬ Skip b3 b2 p ∧ (l0 = 3 → p.lf3.val ≠ g.lf3.val) ∧ (l0 = 2 → ¬ (p.lf3.val = g.lf3.val ∧ p.lf2.val = g.lf2.val)) := by
    intro p hp
    simp only [Skip, not_or] at hp ⊢
    obtain ⟨p3, p2⟩ := hp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · split_ifs at p3
      · exact fun h => p3 (List.mem_cons_of_mem _ h)
      · exact p3
    · split_ifs at p2
      · exact fun h => p2 (List.mem_cons_of_mem _ h)
      · exact p2
    · intro h3 e; rw [if_pos h3, e] at p3; exact p3 List.mem_cons_self
    · rintro h2 ⟨e3, e2⟩; rw [if_pos h2, e3, e2] at p2; exact p2 List.mem_cons_self
  refine ⟨if l0 < 2 then (g.lf3.val, g.lf2.val, g.lf1.val) :: dl else dl, fun s h1 h2 => ?_, fun p hp l h2 h4 q hq => ?_, fun p hp hd l hl q hq => ?_, ?_, ?_⟩
  · exact keep _ (h.msg s h1 h2) (by rw [queryTag_wireHMsg]; decide) fun l _ hc => cov_ne hc _ _ rfl
  · obtain ⟨hp0, b3', b2'⟩ := back p hp
    refine keep q (h.up p hp0 l h2 h4 q hq) (by rw [tag_cov hq]; decide) fun l' hl' hc => ?_
    obtain ⟨rfl, e1, e2⟩ := cov_inj h4 (by omega) hq hc
    obtain ⟨s3, s2, -⟩ := same_up h4 e1 e2
    by_cases h3 : l0 = 3
    · exact b3' h3 s3
    · exact b2' (by omega) ⟨s3, s2 (by omega)⟩
  · obtain ⟨hp0, b3', b2'⟩ := back p hp
    have hd0 : ¬ Old dl p := by
      simp only [Old] at hd ⊢
      split_ifs at hd
      · exact fun h => hd (List.mem_cons_of_mem _ h)
      · exact hd
    refine keep q (h.low p hp0 hd0 l hl q hq) (by rw [tag_cov hq]; decide) fun l' hl' hc => ?_
    obtain ⟨rfl, e1, e2⟩ := cov_inj (by omega) (by omega) hq hc
    obtain ⟨s3, s2, s1⟩ := same_up (by omega) e1 e2
    by_cases h2 : l0 < 2
    · rw [Old, if_pos h2, s3, s2 (by omega), s1 hl] at hd; exact hd List.mem_cons_self
    · by_cases h3 : l0 = 3
      · exact b3' h3 s3
      · exact b2' (by omega) ⟨s3, s2 (by omega)⟩
  · have := h.len; split_ifs <;> (try simp only [List.length_cons]) <;> omega
  · have := h.old; split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem sum_filter_mono {α : Type} [Fintype α] (f : α → Nat) (S T : α → Prop) [DecidablePred S] [DecidablePred T] (h : ∀ a, S a → T a) :
    ∑ a ∈ Finset.univ.filter S, f a ≤ ∑ a ∈ Finset.univ.filter T, f a :=
  Finset.sum_le_sum_of_subset fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact h a ha

theorem sum_filter_or {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (S T U : α → Prop) [DecidablePred S] [DecidablePred T] [DecidablePred U]
    (h : ∀ a, U a → S a ∨ T a) : ∑ a ∈ Finset.univ.filter U, f a ≤ ∑ a ∈ Finset.univ.filter S, f a + ∑ a ∈ Finset.univ.filter T, f a := by
  rw [← Finset.sum_union_inter, ← Finset.filter_or]
  exact (sum_filter_mono f U _ h).trans (Nat.le_add_right _ _)

theorem wgt_list' {β : Type} [DecidableEq β] (f : HTPos → β) (C D : Nat) (h : ∀ x, wgt (Finset.univ.filter fun p => f p = x) * C ≤ D) (xs : List β)
    (S : HTPos → Prop) [DecidablePred S] (hS : ∀ p, S p → f p ∈ xs) : wgt (Finset.univ.filter S) * C ≤ xs.length * D :=
  (Nat.mul_le_mul_right C (sum_filter_mono HTPos.slot S _ hS)).trans (wgt_list f C D h xs)

theorem skip_share (hl : b3.length + b2.length ≤ rej) (X : ℝ≥0∞) :
    ∑ p, shr p * (if Skip b3 b2 p then X else 0) ≤ qE (rej * (6 / Sheet.Z3)) * X := by
  have h3 := wgt_list' (fun p => p.lf3.val) Sheet.Z3 (6 * Sheet.Z) wgt_top b3 (fun p => p.lf3.val ∈ b3) fun _ h => h
  have h2 := wgt_list' (fun p => (p.lf3.val, p.lf2.val)) Sheet.Z3 (6 * Sheet.Z) (fun x => (Nat.mul_le_mul_right _
    (sum_filter_mono HTPos.slot _ (fun p => p.lf3.val = x.1) fun p hp => congrArg Prod.fst hp)).trans (wgt_top x.1)) b2
    (fun p => (p.lf3.val, p.lf2.val) ∈ b2) fun _ h => h
  have h : wgt (Finset.univ.filter (Skip b3 b2)) * Sheet.Z3 ≤ rej * (6 * Sheet.Z) := by
    have e : wgt (Finset.univ.filter (Skip b3 b2)) ≤ wgt (Finset.univ.filter fun p => p.lf3.val ∈ b3) +
        wgt (Finset.univ.filter fun p => (p.lf3.val, p.lf2.val) ∈ b2) := sum_filter_or HTPos.slot _ _ _ fun _ h => h
    have := Nat.mul_le_mul_right Sheet.Z3 e
    have := Nat.mul_le_mul_right (6 * Sheet.Z) hl
    rw [Nat.add_mul] at *
    omega
  refine (shr_set (Skip b3 b2) (by decide) h X).trans (mul_le_mul' (qE_mono (le_of_eq ?_)) le_rfl)
  have hZ : (Sheet.Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have hZ3 : (Sheet.Z3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  push_cast
  field_simp

attribute [local irreducible] signAttemptM

attribute [local irreducible] htTreeM signLoopM

end ShrincsGolfCandidate.S2795.Budgets.SignV
