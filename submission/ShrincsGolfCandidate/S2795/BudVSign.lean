import ShrincsGolfCandidate.S2795.BudVLayer
import ShrincsGolfCandidate.S2795.BudVDigest

/-! # Signing moment: the digest loop and `V_signIdeal_le_proof` (`BudVSign.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

/-! ### What is still unknown after `rej` failed attempts -/

/-- The signer skips position `p`. -/
abbrev Skip (b3 : List Nat) (b2 : List (Nat × Nat)) (p : HTPos) : Prop := p.lf3.val ∈ b3 ∨ (p.lf3.val, p.lf2.val) ∈ b2
/-- An attempt failed on layer 0 or 1 below the same leaf of layer 1. -/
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

/-- After the digest call. -/
theorem Inv.digest (h : Inv r0 msg trial rej b3 b2 dl c) (ht : trial < M_FTS) (u : BitVec 256) :
    Inv r0 msg (trial + 1) rej b3 b2 dl (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := by
  refine ⟨fun s hs hb => ?_, fun p hp l h2 h4 q hq => ?_, fun p hp hd l hl q hq => ?_, h.len, h.old⟩
  · rw [QueryCache.cacheQuery_of_ne]
    · exact h.msg s (by omega) hb
    · intro e; have := rAt_inj hb ht (wireHMsg_inj e).1; omega
  · rw [QueryCache.cacheQuery_of_ne _ _ (cov_ne hq _ _)]; exact h.up p hp l h2 h4 q hq
  · rw [QueryCache.cacheQuery_of_ne _ _ (cov_ne hq _ _)]; exact h.low p hp hd l hl q hq

/-- After an attempt at `g` that failed on layer `l0`. -/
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

/-! ### Weights of the skipped and the old positions -/

theorem sum_filter_mono {α : Type} [Fintype α] (f : α → Nat) (S T : α → Prop) [DecidablePred S] [DecidablePred T] (h : ∀ a, S a → T a) :
    ∑ a ∈ Finset.univ.filter S, f a ≤ ∑ a ∈ Finset.univ.filter T, f a :=
  Finset.sum_le_sum_of_subset fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact h a ha

theorem sum_filter_or {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (S T U : α → Prop) [DecidablePred S] [DecidablePred T] [DecidablePred U]
    (h : ∀ a, U a → S a ∨ T a) : ∑ a ∈ Finset.univ.filter U, f a ≤ ∑ a ∈ Finset.univ.filter S, f a + ∑ a ∈ Finset.univ.filter T, f a := by
  rw [← Finset.sum_union_inter, ← Finset.filter_or]
  exact (sum_filter_mono f U _ h).trans (Nat.le_add_right _ _)

/-- `wgt_list` for any way to decide membership. -/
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

theorem old_share (hl : dl.length ≤ rej) (X : ℝ≥0∞) :
    ∑ p, shr p * (if Old dl p then X else 0) ≤ qE (rej * (6 / Sheet.Z3) * (6 / Sheet.Z1) / 512) * X := by
  have h := wgt_list' (fun p => (p.lf3.val, p.lf2.val, p.lf1.val)) 1 (512 * 36) (fun x => by
    rw [Nat.mul_one]
    refine (sum_filter_mono HTPos.slot _ (fun p => p.lf3.val = x.1 ∧ p.lf2.val = x.2.1 ∧ p.lf1.val = x.2.2) fun p hp => ?_).trans
      (wgt_low x.1 x.2.1 x.2.2)
    subst hp; exact ⟨rfl, rfl, rfl⟩) dl (Old dl) fun _ h => h
  refine (shr_set (Old dl) Nat.one_pos (h.trans (Nat.mul_le_mul_right _ hl)) X).trans (mul_le_mul' (qE_mono (le_of_eq ?_)) le_rfl)
  have e : (Sheet.Z : ℚ) = 2 ^ 18 * Sheet.Z1 * Sheet.Z3 := by rw [Sheet.Z]; push_cast; rfl
  have hZ1 : (Sheet.Z1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have hZ3 : (Sheet.Z3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  push_cast
  rw [e]
  field_simp
  ring

/-! ### The loop -/

theorem U_one : ∀ j ≤ 26, 1 ≤ Sheet.Uq j := by decide +kernel
theorem U_nn (j : Nat) : 0 ≤ Sheet.Uq j := by unfold Sheet.Uq; positivity
theorem z_le3 : ∀ s < 3, Sheet.z (1 + s) ≤ Sheet.z 3 := by decide +kernel
theorem ab_nn : 0 ≤ Sheet.a0 ∧ 0 ≤ Sheet.b0 ∧ 0 ≤ Sheet.a2 ∧ 0 ≤ Sheet.b2 ∧ 0 ≤ Sheet.zF ∧ 0 ≤ Sheet.ZR := by decide +kernel

/-- One level of the sheet's potential. -/
theorem level_le {j : Nat} (hj : j < 26) (b3 : List Nat) (b2 : List (Nat × Nat)) (dl : List (Nat × Nat × Nat)) (h1 : b3.length + b2.length ≤ j)
    (h2 : dl.length ≤ j) (B : HTPos → ℝ≥0∞)
    (hB : ∀ p, B p ≤ if Skip b3 b2 p then qE (Sheet.Uq j) else qE (Sheet.z (1 + p.sh)) *
      if Old dl p then qE (Sheet.a2 + Sheet.b2 * Sheet.Uq (j + 1)) else qE (Sheet.a0 + Sheet.b0 * Sheet.Uq (j + 1))) :
    zSign * (qE (1 - Sheet.acc) * qE (Sheet.Uq j) + qE Sheet.acc * ∑ p, shr p * B p) ≤ qE (Sheet.Uq j) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ab_nn
  have u0 := U_nn j
  have u1 := U_nn (j + 1)
  have z3 := z_nn 3
  have hZ1 : (0 : ℚ) ≤ 6 / Sheet.Z1 := by positivity
  have hZ3 : (0 : ℚ) ≤ 6 / Sheet.Z3 := by positivity
  have hs : ∑ p, shr p * B p ≤ qE ((j * (6 / Sheet.Z3) : ℚ) * Sheet.Uq j + Sheet.zF * (Sheet.a0 + Sheet.b0 * Sheet.Uq (j + 1)) +
      (j * (6 / Sheet.Z3) * (6 / Sheet.Z1) / 512 : ℚ) * (Sheet.z 3 * (Sheet.a2 + Sheet.b2 * Sheet.Uq (j + 1)))) := by
    rw [qE_add (by positivity) (by positivity), qE_add (by positivity) (by positivity), qE_mul (by positivity), qE_mul n5,
      qE_mul (a := (j * (6 / Sheet.Z3) * (6 / Sheet.Z1) / 512 : ℚ)) (by positivity)]
    refine le_trans ?_ (add_le_add (add_le_add (skip_share h1 _) (shr_fts _)) (old_share h2 _))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul' le_rfl ((hB p).trans ?_)
    split_ifs
    · exact le_self_add.trans le_self_add
    · exact le_self_add.trans le_self_add
    · rw [qE_mul z3]; exact (mul_le_mul' (qE_mono (z_le3 _ (sh_lt p))) le_rfl).trans le_add_self
    · exact le_add_self.trans le_self_add
  refine (mul_le_mul' zSign_le (add_le_add le_rfl (mul_le_mul' le_rfl hs))).trans ?_
  have h3 := sub_nonneg.mpr acc_le
  have h4 := acc_nn
  rw [← qE_mul h3, ← qE_mul h4, ← qE_add (by positivity) (by positivity), ← qE_mul n6]
  exact qE_mono (Sheet.level.2 j hj)

attribute [local irreducible] signAttemptM

theorem V_loop (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) (r0 : RVal) : ∀ fuel trial rej b3 b2 dl c, trial + fuel ≤ M_FTS →
    rej ≤ REJ_CAP → Inv r0 msg trial rej b3 b2 dl c → V zSign (signLoopM seed msg lv3 r0 fuel trial rej b3 b2) c ≤ qE (Sheet.Uq rej) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej b3 b2 dl c _ hr _
    rw [signLoopM, V_pure, ← qE_one]
    exact qE_mono (U_one rej (hr.trans (by decide)))
  | succ fuel ih =>
    intro trial rej b3 b2 dl c hb hr hinv
    have hr26 : rej < 26 := Nat.lt_succ_of_le hr
    have ht : ∀ x, (fun lf3 => (authTopStrip (topSib lv3 lf3)).2) x < HMSG_T := fun x => Nat.mod_lt _ (by decide)
    rw [signLoopM, V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.msg trial le_rfl (by omega))]
    refine le_trans (mul_le_mul' le_rfl (ev_digest _ ht (qE (Sheet.Uq rej)) (fun p => if Skip b3 b2 p then qE (Sheet.Uq rej) else qE (Sheet.z (1 + p.sh)) *
      if Old dl p then qE (Sheet.a2 + Sheet.b2 * Sheet.Uq (rej + 1)) else qE (Sheet.a0 + Sheet.b0 * Sheet.Uq (rej + 1))) _ fun u => ?_))
      (level_le hr26 b3 b2 dl hinv.len hinv.old _ fun p => le_rfl)
    have hinv' := hinv.digest (by omega) u
    dsimp only
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib lv3 lf3)).2) u with
    | none => exact ih (trial + 1) rej b3 b2 dl _ (by omega) hr hinv'
    | some gd =>
      rw [Option.elim_some]
      dsimp only
      have hsk : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true ↔ Skip b3 b2 gd.pos := by
        simp only [Bool.or_eq_true, List.contains_iff_mem]
      by_cases hS : Skip b3 b2 gd.pos
      · rw [if_pos (hsk.mpr hS), if_pos hS]
        exact ih (trial + 1) rej b3 b2 dl _ (by omega) hr hinv'
      · rw [if_neg fun h => hS (hsk.mp h), if_neg hS]
        have hX := U_nn (rej + 1)
        have att := fun L0 hfr => V_attempt seed lv3 (rAt r0 trial) gd (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) L0 hfr
          (fun res => match res with
            | .inr sig => pure (some sig)
            | .inl l =>
                let b3' := if l = 3 then gd.pos.lf3.val :: b3 else b3
                let b2' := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2
                if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg lv3 r0 fuel (trial + 1) (rej + 1) b3' b2')
          (Sheet.Uq (rej + 1)) hX (fun l c1 hl hs => by
            dsimp only
            by_cases hc : rej + 1 > REJ_CAP
            · rw [if_pos hc, V_pure, ← qE_one]; exact qE_mono (U_one _ hr26)
            · rw [if_neg hc]
              obtain ⟨dl', hi⟩ := hinv'.reject gd.pos hl hs
              exact ih (trial + 1) (rej + 1) _ _ dl' c1 (by omega) (by omega) hi)
          (fun s c1 => by dsimp only; rw [V_pure])
        by_cases hD : Old dl gd.pos
        · rw [if_pos hD]
          refine (att 2 fun l h2 h4 q hq => hinv'.up _ hS l h2 h4 q hq).trans (mul_le_mul' le_rfl (qE_mono (hb4_2 hX)))
        · rw [if_neg hD]
          refine (att 0 fun l _ h4 q hq => ?_).trans (mul_le_mul' le_rfl (qE_mono (hb4_0 hX)))
          by_cases h2 : 2 ≤ l
          · exact hinv'.up _ hS l h2 h4 q hq
          · exact hinv'.low _ hS hD l (by omega) q hq

attribute [local irreducible] htTreeM signLoopM

/-- **Signing moment**: `E[2^(16 N / BUDGET_SIGN)] ≤ 2^16` for the compressions `N` of one signature. -/
theorem V_signIdeal_le_proof (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := by
  have e : signIdeal sk msg = (do let y ← htTreeM (skSeedOf sk) 3 0 none []; let a ← hQuery (wirePrfMsg (skPrfOf sk) msg); pure (y.1, a)) >>= fun x =>
      signLoopM (skSeedOf sk) msg x.1 (rOfAns x.2) M_FTS 0 0 [] [] := by
    rw [signIdeal, signWithFuel]
    simp only [bind_assoc, pure_bind]
  have hq : OnlyQueries (fun q => queryTag q < 3)
      (do let y ← htTreeM (skSeedOf sk) 3 0 none []; let a ← hQuery (wirePrfMsg (skPrfOf sk) msg); pure (y.1, a)) :=
    onlyQueries_bind (onlyQueries_mono (fun q (h : queryTag q < 2) => by omega) (low_tree _ _ _ _ _)) fun _ =>
      onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (by rw [queryTag_wirePrfMsg]; decide)) fun _ => onlyQueries_pure _ _
  have hc : ∀ h, compBlocks h (do let y ← htTreeM (skSeedOf sk) 3 0 none []; let a ← hQuery (wirePrfMsg (skPrfOf sk) msg); pure (y.1, a)) ≤ 394595 := by
    intro h
    rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wirePrfMsg, Counts.cost_topTree]
  rw [e]
  refine (V_bind_le zSign _ _ ∅ (qE (Sheet.Uq 0)) fun x hx => ?_).trans ((mul_le_mul' ((V_of_compBlocks_le zSign one_le_zSign _ _ hc ∅).trans top_le) le_rfl).trans ?_)
  · have hf : ∀ q, 3 ≤ queryTag q → x.2 q = none := fun q h => roRun_preserves_fresh hq (fun h' => by omega) ∅ rfl x hx
    exact V_loop _ msg _ _ M_FTS 0 0 [] [] [] x.2 (by omega) (by decide)
      ⟨fun s _ _ => hf _ (by rw [queryTag_wireHMsg]), fun p _ l _ _ q h => hf _ (by rw [tag_cov h]; decide),
        fun p _ _ l _ q h => hf _ (by rw [tag_cov h]; decide), le_rfl, le_rfl⟩
  · rw [← qE_mul (mul_nonneg (z_nn 0) ab_nn.2.2.2.2.2)]
    refine (qE_mono Sheet.moment.1).trans (le_of_eq ?_)
    rw [qE_pow (by norm_num)]
    congr 1
    exact qE_nat 2

end ShrincsGolfCandidate.S2795.Budgets.SignV
