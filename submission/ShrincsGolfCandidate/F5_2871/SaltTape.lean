import ShrincsGolfCandidate.F5_2871.Spec

/-!
# W11A-M19-2867 selective-salt tape (`2^26` folded-salt walk, target-parameterized `H_MSG` carry)

First-accept swap on an `H_MSG` row, cached fibre coupling, and transplant keeping a fresh row
uniform while honouring a memo, parameterized by any fixed `tgt : HMsgTarget`.
-/

namespace ShrincsGolfCandidate.F5_2871.Selective
open ShrincsGolf Requests BgsCode Spec OracleComp OracleSpec OracleComp.EvalDist
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false

theorem findCtrAux_spec' (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel ∧ ∀ y, ctr ≤ y → y < x → pred y = false
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx
      exact ⟨hp, le_refl _, by omega, fun y hy hyx => by omega⟩
    · have ih := findCtrAux_spec' pred fuel (ctr + 1) x h
      refine ⟨ih.1, by omega, by omega, fun y hy hyx => ?_⟩
      rcases Nat.eq_or_lt_of_le hy with rfl | hlt
      · simpa using hp
      · exact ih.2.2.2 y hlt hyx

theorem findCtrAux_none' (pred : Nat → Bool) :
    ∀ (fuel ctr : Nat), findCtrAux pred fuel ctr = none → ∀ y, ctr ≤ y → y < ctr + fuel → pred y = false
  | 0, _, _, y, hy, hlt => by omega
  | fuel + 1, ctr, h, y, hy, hlt => by
    unfold findCtrAux at h
    split_ifs at h with hp
    rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
    · simpa using hp
    · exact findCtrAux_none' pred fuel (ctr + 1) h y hlt' (by omega)

abbrev Answer := BitVec 256
abbrev Counter := Fin (2 ^ 26)
abbrev Answers := Counter → Answer
abbrev Good (tgt : HMsgTarget) := {a : Answer // hmsgAcceptFor tgt a = true}

noncomputable def first (tgt : HMsgTarget) (base : Answers) : Option Counter :=
  (findCtrAux (fun c => hmsgAcceptFor tgt (base (Fin.ofNat _ c))) (2 ^ 26) 0).map (Fin.ofNat _)

theorem first_good {tgt : HMsgTarget} {base : Answers} {k : Counter} (hit : first tgt base = some k) :
    hmsgAcceptFor tgt (base k) = true := by
  unfold first at hit
  cases h : findCtrAux (fun c => hmsgAcceptFor tgt (base (Fin.ofNat _ c))) (2 ^ 26) 0 with
  | none => rw [h] at hit; contradiction
  | some c =>
    simp only [h, Option.map_some, Option.some.injEq] at hit
    rw [← hit]; exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {tgt : HMsgTarget} {a b : Answers}
    (bits : ∀ c : Counter, hmsgAcceptFor tgt (a c) = hmsgAcceptFor tgt (b c)) :
    first tgt a = first tgt b := by
  unfold first
  congr 2
  funext c; exact bits _

noncomputable def swapRow (tgt : HMsgTarget) (base : Answers) (g : Good tgt) : Answers × Good tgt :=
  match h : first tgt base with
  | none => (base, g)
  | some k => (Function.update base k g.val, ⟨base k, first_good h⟩)

theorem swap_none {tgt : HMsgTarget} {base : Answers} (g : Good tgt) (h : first tgt base = none) :
    swapRow tgt base g = (base, g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x; rw [h] at x; cases x

theorem swap_some {tgt : HMsgTarget} {base : Answers} (g : Good tgt) {k : Counter}
    (h : first tgt base = some k) :
    swapRow tgt base g = (Function.update base k g.val, ⟨base k, first_good h⟩) := by
  unfold swapRow
  split
  · rename_i x; rw [h] at x; cases x
  · rename_i c x; have eq := Option.some.inj (x.symm.trans h); subst c; rfl

theorem swapRow_accept (tgt : HMsgTarget) (base : Answers) (g : Good tgt) (c : Counter) :
    hmsgAcceptFor tgt ((swapRow tgt base g).1 c) = hmsgAcceptFor tgt (base c) := by
  classical
  cases h : first tgt base with
  | none => rw [swap_none g h]
  | some k =>
    rw [swap_some g h]
    change hmsgAcceptFor tgt (Function.update base k g.val c) = _
    by_cases e : c = k
    · subst c; rw [Function.update_self, g.property, first_good h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (tgt : HMsgTarget) (base : Answers) (g : Good tgt) :
    first tgt (swapRow tgt base g).1 = first tgt base :=
  first_same (swapRow_accept tgt base g)

theorem swapRow_involutive (tgt : HMsgTarget) :
    Function.Involutive (fun v : Answers × Good tgt => swapRow tgt v.1 v.2) := by
  classical
  rintro ⟨base, g⟩
  change swapRow tgt (swapRow tgt base g).1 (swapRow tgt base g).2 = (base, g)
  cases h : first tgt base with
  | none => rw [swap_none g h]; exact swap_none _ h
  | some k =>
    have eq := swapRow_first tgt base g
    rw [swap_some g h, h] at eq
    rw [swap_some g h, swap_some _ eq]
    apply Prod.ext
    · funext c
      by_cases e : c = k
      · subst c; exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext; exact Function.update_self _ _ _

noncomputable def rowEquiv (tgt : HMsgTarget) : Answers × Good tgt ≃ Answers × Good tgt where
  toFun v := swapRow tgt v.1 v.2
  invFun v := swapRow tgt v.1 v.2
  left_inv := swapRow_involutive tgt
  right_inv := swapRow_involutive tgt

theorem swapRow_count (tgt : HMsgTarget) (event : Answers × Good tgt → Prop) :
    Nat.card {v : Answers × Good tgt // event (swapRow tgt v.1 v.2)} =
      Nat.card {v : Answers × Good tgt // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv (rowEquiv tgt) (fun _ => Iff.rfl))

theorem unchanged_unless_winner (tgt : HMsgTarget) (base : Answers) (g : Good tgt) (c : Counter)
    (miss : first tgt base ≠ some c) :
    (swapRow tgt base g).1 c = base c := by
  classical
  cases h : first tgt base with
  | none => rw [swap_none g h]
  | some k =>
    rw [swap_some g h]
    have ne : c ≠ k := fun e => by subst e; exact miss h
    exact Function.update_of_ne ne _ _

theorem cached_negative_unchanged (tgt : HMsgTarget) (base : Answers) (g : Good tgt) (c : Counter)
    (reject : hmsgAcceptFor tgt (base c) = false) :
    (swapRow tgt base g).1 c = base c :=
  unchanged_unless_winner tgt base g c (fun hit => by rw [first_good hit] at reject; cases reject)

theorem winner_is_tape (tgt : HMsgTarget) (base : Answers) (g : Good tgt) (k : Counter)
    (win : first tgt base = some k) :
    (swapRow tgt base g).1 k = g.val := by
  classical
  rw [swap_some g win]; exact Function.update_self _ _ _

abbrev Consistent (cache : Counter → Option Answer) := {t : Answers // ∀ k a, cache k = some a → t k = a}

noncomputable def exposed (tgt : HMsgTarget) (cache : Counter → Option Answer) (base : Answers) : Prop :=
  ∃ k, first tgt base = some k ∧ (cache k).isSome

private theorem swapRow_consistent (tgt : HMsgTarget) (cache : Counter → Option Answer)
    (r : Consistent cache) (g : Good tgt) (safe : ¬exposed tgt cache r.val) :
    ∀ c a, cache c = some a → (swapRow tgt r.val g).1 c = a := by
  intro c a seen
  have miss : first tgt r.val ≠ some c := fun hit => safe ⟨c, hit, by rw [seen]; rfl⟩
  rw [unchanged_unless_winner tgt r.val g c miss]
  exact r.property c a seen

noncomputable def swapCache (tgt : HMsgTarget) {cache : Counter → Option Answer}
    (v : Consistent cache × Good tgt) : Consistent cache × Good tgt := by
  classical
  exact if h : exposed tgt cache v.1.val then v
        else (⟨(swapRow tgt v.1.val v.2).1, swapRow_consistent tgt cache v.1 v.2 h⟩,
              (swapRow tgt v.1.val v.2).2)

theorem swapCache_involutive (tgt : HMsgTarget) (cache : Counter → Option Answer) :
    Function.Involutive (swapCache tgt (cache := cache)) := by
  classical
  rintro ⟨r, g⟩
  by_cases h : exposed tgt cache r.val
  · simp [swapCache, h]
  · have step : swapCache tgt (r, g) =
        (⟨(swapRow tgt r.val g).1, swapRow_consistent tgt cache r g h⟩,
         (swapRow tgt r.val g).2) := by simp [swapCache, h]
    have safe' : ¬exposed tgt cache (swapRow tgt r.val g).1 := by
      rintro ⟨k, hit, seen⟩; exact h ⟨k, (swapRow_first tgt r.val g).symm.trans hit, seen⟩
    rw [step]
    have back : swapCache tgt (⟨(swapRow tgt r.val g).1, swapRow_consistent tgt cache r g h⟩,
        (swapRow tgt r.val g).2) =
        (⟨(swapRow tgt (swapRow tgt r.val g).1 (swapRow tgt r.val g).2).1,
          swapRow_consistent tgt cache ⟨(swapRow tgt r.val g).1, swapRow_consistent tgt cache r g h⟩ (swapRow tgt r.val g).2 safe'⟩,
         (swapRow tgt (swapRow tgt r.val g).1 (swapRow tgt r.val g).2).2) := by
      simp [swapCache, safe']
    rw [back]
    have inv : swapRow tgt (swapRow tgt r.val g).1 (swapRow tgt r.val g).2 = (r.val, g) :=
      swapRow_involutive tgt (r.val, g)
    have inv1 : (swapRow tgt (swapRow tgt r.val g).1 (swapRow tgt r.val g).2).1 = r.val := congrArg Prod.fst inv
    have inv2 : (swapRow tgt (swapRow tgt r.val g).1 (swapRow tgt r.val g).2).2 = g := congrArg Prod.snd inv
    exact Prod.ext (Subtype.ext inv1) inv2

noncomputable def cacheEquiv (tgt : HMsgTarget) (cache : Counter → Option Answer) :
    Consistent cache × Good tgt ≃ Consistent cache × Good tgt where
  toFun := swapCache tgt
  invFun := swapCache tgt
  left_inv := swapCache_involutive tgt cache
  right_inv := swapCache_involutive tgt cache

theorem conditional_count (tgt : HMsgTarget) (cache : Counter → Option Answer)
    (E : Consistent cache × Good tgt → Prop) :
    Nat.card {x : Consistent cache × Good tgt // E (swapCache tgt x)} =
      Nat.card {x : Consistent cache × Good tgt // E x} :=
  Nat.card_congr (Equiv.subtypeEquiv (cacheEquiv tgt cache) (fun _ => Iff.rfl))

theorem revealed_winner (tgt : HMsgTarget) (cache : Counter → Option Answer)
    (v : Consistent cache × Good tgt) (k : Counter)
    (firstK : first tgt v.1.val = some k) (hidden : cache k = none) :
    (swapCache tgt v).1.val k = v.2.val := by
  classical
  have off : ¬exposed tgt cache v.1.val := by
    rintro ⟨c, fc, old⟩
    have eq := Option.some.inj (fc.symm.trans firstK)
    subst c; rw [hidden] at old; cases old
  unfold swapCache
  rw [dif_neg off]
  exact winner_is_tape tgt _ _ k firstK

theorem bad_requires_prior_accept {tgt : HMsgTarget} {cache : Counter → Option Answer}
    {r : Consistent cache} (bad : exposed tgt cache r.val) :
    ∃ c a, cache c = some a ∧ hmsgAcceptFor tgt a = true := by
  obtain ⟨c, fc, seen⟩ := bad
  cases he : cache c with
  | none => rw [he] at seen; cases seen
  | some a => exact ⟨c, a, he, (congrArg (hmsgAcceptFor tgt) (r.property _ _ he)).symm.trans (first_good fc)⟩

abbrev Memo := Counter → Option Answer
def overlay (memo : Memo) (a : Answers) : Answers := fun c => (memo c).getD (a c)

private theorem first_exists {tgt : HMsgTarget} {a : Answers} {k : Counter}
    (yes : hmsgAcceptFor tgt (a k) = true) : ∃ j, first tgt a = some j := by
  unfold first
  cases h : findCtrAux (fun c => hmsgAcceptFor tgt (a (Fin.ofNat _ c))) (2 ^ 26) 0 with
  | some j => exact ⟨_, rfl⟩
  | none =>
    have hk := findCtrAux_none' _ _ _ h k.val (Nat.zero_le _) (by exact k.isLt)
    have ident : Fin.ofNat (2 ^ 26) k.val = k := by apply Fin.ext; exact Nat.mod_eq_of_lt k.isLt
    rw [ident, yes] at hk
    cases hk

noncomputable def transplant (tgt : HMsgTarget) (memo : Memo) (a : Answers) : Answers :=
  match first tgt (overlay memo a), first tgt a with
  | some k, some j => if memo k = none then a ∘ Equiv.swap k j else a
  | _, _ => a

theorem transplant_accept (tgt : HMsgTarget) (memo : Memo) (a : Answers) (c : Counter) :
    hmsgAcceptFor tgt (transplant tgt memo a c) = hmsgAcceptFor tgt (a c) := by
  classical
  cases hk : first tgt (overlay memo a) with
  | none => simp [transplant, hk]
  | some k =>
    cases hj : first tgt a with
    | none => simp [transplant, hk, hj]
    | some j =>
      by_cases unseen : memo k = none
      · have kyes := first_good hk
        simp only [overlay, unseen, Option.getD_none] at kyes
        have jyes := first_good hj
        by_cases ck : c = k
        · subst c; simp [transplant, hk, hj, unseen, kyes, jyes]
        · by_cases cj : c = j
          · subst c; simp [transplant, hk, hj, unseen, kyes, jyes]
          · simp [transplant, hk, hj, unseen, Equiv.swap_apply_of_ne_of_ne ck cj]
      · simp [transplant, hk, hj, unseen]

theorem overlay_accept {tgt : HMsgTarget} {a b : Answers} (memo : Memo)
    (eq : ∀ c, hmsgAcceptFor tgt (a c) = hmsgAcceptFor tgt (b c)) :
    ∀ c, hmsgAcceptFor tgt (overlay memo a c) = hmsgAcceptFor tgt (overlay memo b c) := by
  intro c; unfold overlay; cases memo c with
  | none => exact eq c
  | some _ => rfl

theorem transplant_involutive (tgt : HMsgTarget) (memo : Memo) :
    Function.Involutive (transplant tgt memo) := by
  classical
  intro a
  have h₁ := first_same (transplant_accept tgt memo a)
  have h₂ := first_same (overlay_accept memo (transplant_accept tgt memo a))
  unfold transplant at h₁ h₂ ⊢
  cases hk : first tgt (overlay memo a) <;> cases hj : first tgt a <;> simp only [hk, hj] at h₁ h₂ ⊢
  rename_i k j
  by_cases unseen : memo k = none
  · simp only [unseen, if_true] at h₁ h₂ ⊢
    simp only [h₂, h₁, unseen, if_true]
    funext c; exact congrArg a (Equiv.swap_apply_self _ _ _)
  · simp only [unseen, if_false] at h₁ h₂ ⊢
    simp [hk, hj, unseen]

noncomputable def transplantEquiv (tgt : HMsgTarget) (memo : Memo) : Answers ≃ Answers :=
  ⟨transplant tgt memo, transplant tgt memo, transplant_involutive tgt memo, transplant_involutive tgt memo⟩

theorem transplant_law (tgt : HMsgTarget) (memo : Memo) :
    𝒮[(overlay memo ∘ transplant tgt memo) <$> ($ᵗ Answers)] =
    𝒮[overlay memo <$> ($ᵗ Answers)] := by
  have uniform := evalSPMF_map_bijective_uniform_cross Answers
    (transplantEquiv tgt memo) (transplantEquiv tgt memo).bijective
  have mapped := congrArg (fun d : SPMF Answers => overlay memo <$> d) uniform
  simpa only [← evalSPMF_map, Functor.map_map, transplantEquiv, Equiv.coe_fn_mk, Function.comp_def] using mapped

noncomputable def conflict (tgt : HMsgTarget) (memo : Memo) (a : Answers) : Prop :=
  exposed tgt memo (overlay memo a)

noncomputable def blindRow (tgt : HMsgTarget) (memo : Memo) (a : Answers) : Answers := by
  classical
  exact if conflict tgt memo a then a else overlay memo (transplant tgt memo a)

theorem blindRow_covered (tgt : HMsgTarget) (memo : Memo) (a : Answers) (k : Counter)
    (win : first tgt (blindRow tgt memo a) = some k) :
    ∃ j, first tgt a = some j ∧ blindRow tgt memo a k = a j := by
  classical
  by_cases bad : conflict tgt memo a
  · exact ⟨k, by simpa [blindRow, bad] using win, by simp [blindRow, bad]⟩
  · rw [blindRow, if_neg bad] at win ⊢
    have kfirst : first tgt (overlay memo a) = some k :=
      (first_same (overlay_accept memo (transplant_accept tgt memo a))).symm.trans win
    have unseen : memo k = none := by
      cases e : memo k with
      | none => rfl
      | some v => exact (bad ⟨k, kfirst, by rw [e]; rfl⟩).elim
    have kyes := first_good kfirst
    simp only [overlay, unseen, Option.getD_none] at kyes
    obtain ⟨j, jfirst⟩ := first_exists kyes
    exact ⟨j, jfirst, by simp [overlay, unseen, transplant, kfirst, jfirst]⟩

theorem overlay_overlay (memo : Memo) (a : Answers) : overlay memo (overlay memo a) = overlay memo a := by
  funext c
  unfold overlay
  cases memo c <;> rfl

theorem conflict_blindRow (tgt : HMsgTarget) (memo : Memo) (a : Answers) :
    conflict tgt memo (blindRow tgt memo a) ↔ conflict tgt memo a := by
  classical
  by_cases bad : conflict tgt memo a
  · simp [blindRow, bad]
  · have eq : blindRow tgt memo a = overlay memo (transplant tgt memo a) := by simp [blindRow, bad]
    have same : first tgt (overlay memo (transplant tgt memo a)) = first tgt (overlay memo a) :=
      first_same (overlay_accept memo (transplant_accept tgt memo a))
    rw [eq]
    unfold conflict exposed
    rw [overlay_overlay, same]

theorem blindRow_keeps (tgt : HMsgTarget) (memo : Memo) (a : Answers) (safe : ¬conflict tgt memo a)
    (c : Counter) (v : Answer) (seen : memo c = some v) : blindRow tgt memo a c = v := by
  classical
  simp [blindRow, safe, overlay, seen]

end ShrincsGolfCandidate.F5_2871.Selective
