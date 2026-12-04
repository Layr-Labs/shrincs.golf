import ShrincsGolfCandidate.V3.Selective2940Cached

namespace ShrincsGolfCandidate.V3.Selective2940
open ShrincsGolf Requests BgsCode OracleComp OracleSpec OracleComp.EvalDist

private theorem findCtrAux_none' (pred : Nat → Bool) :
    ∀ (fuel ctr : Nat), Spec.findCtrAux pred fuel ctr = none → ∀ y, ctr ≤ y → y < ctr + fuel → pred y = false
  | 0, _, _, _, _, hlt => by omega
  | fuel + 1, ctr, h, y, hy, hlt => by
    unfold Spec.findCtrAux at h
    split_ifs at h with hp
    rcases Nat.eq_or_lt_of_le hy with rfl | hlt'
    · simpa using hp
    · exact findCtrAux_none' pred fuel (ctr + 1) h y hlt' (by omega)

set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

abbrev Memo:=Counter→Option Answer
def overlay (memo:Memo) (a:Answers) : Answers := fun c=>(memo c).getD (a c)

private theorem first_exists {a:Answers} {k:Counter} (yes:hmsgAccept (a k)=true) : ∃ j,first a=some j := by
  unfold first
  cases h:Spec.findCtrAux (fun c=>hmsgAccept (a (Fin.ofNat _ c))) (2^25) 0 with
  | some j=>exact ⟨_,rfl⟩
  | none=>
    have hk:=findCtrAux_none' _ _ _ h k.val (Nat.zero_le _) (by exact k.isLt)
    have ident:Fin.ofNat (2^25) k.val=k:=by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
    rw [ident,yes] at hk
    cases hk

noncomputable def transplant (memo:Memo) (a:Answers) : Answers :=
  match first (overlay memo a),first a with
  | some k,some j=> if memo k=none then a ∘ Equiv.swap k j else a
  | _,_=>a

theorem transplant_accept (memo:Memo) (a:Answers) (c:Counter) :
    hmsgAccept (transplant memo a c)=hmsgAccept (a c) := by
  classical
  cases hk:first (overlay memo a) with
  | none=>simp [transplant,hk]
  | some k=>
    cases hj:first a with
    | none=>simp [transplant,hk,hj]
    | some j=>
      by_cases unseen:memo k=none
      · have kyes:=first_good hk
        simp only [overlay,unseen,Option.getD_none] at kyes
        have jyes:=first_good hj
        by_cases ck:c=k
        · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
        · by_cases cj:c=j
          · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
          · simp [transplant,hk,hj,unseen,Equiv.swap_apply_of_ne_of_ne ck cj]
      · simp [transplant,hk,hj,unseen]

theorem overlay_accept {a b:Answers} (memo:Memo)
    (eq:∀c,hmsgAccept (a c)=hmsgAccept (b c)) :
    ∀c,hmsgAccept (overlay memo a c)=hmsgAccept (overlay memo b c) := by
  intro c;unfold overlay;cases memo c with
  | none=>exact eq c
  | some _=>rfl

theorem transplant_involutive (memo:Memo) : Function.Involutive (transplant memo) := by
  classical
  intro a
  have h₁:=first_same (transplant_accept memo a)
  have h₂:=first_same (overlay_accept memo (transplant_accept memo a))
  unfold transplant at h₁ h₂ ⊢
  cases hk:first (overlay memo a) <;> cases hj:first a <;> simp only [hk,hj] at h₁ h₂ ⊢
  rename_i k j
  by_cases unseen:memo k=none
  · simp only [unseen,if_true] at h₁ h₂ ⊢
    simp only [h₂,h₁,unseen,if_true]
    funext c;exact congrArg a (Equiv.swap_apply_self _ _ _)
  · simp only [unseen,if_false] at h₁ h₂ ⊢
    simp [hk,hj,unseen]

noncomputable def transplantEquiv (memo:Memo) : Answers ≃ Answers :=
  ⟨transplant memo,transplant memo,transplant_involutive memo,transplant_involutive memo⟩

/-- Every fresh full table remains exactly uniform after exchanging the two accepting
    coordinates. Cached cells are then read through the ordinary memo overlay. -/
theorem transplant_law (memo:Memo) :
    𝒮[(overlay memo ∘ transplant memo) <$> ($ᵗ Answers)] =
    𝒮[overlay memo <$> ($ᵗ Answers)] := by
  have uniform:=evalSPMF_map_bijective_uniform_cross Answers (transplantEquiv memo) (transplantEquiv memo).bijective
  have mapped:=congrArg (fun d:SPMF Answers=>overlay memo <$> d) uniform
  simpa only [←evalSPMF_map,Functor.map_map,transplantEquiv,Equiv.coe_fn_mk,Function.comp_def] using mapped

noncomputable def conflict (memo:Memo) (a:Answers):Prop := exposed memo (overlay memo a)

/-- On the bad branch use the unmodified offline tape. This keeps every actual opening
    below a member of the independent tape's signing history, including bad runs. -/
noncomputable def blindRow (memo:Memo) (a:Answers):Answers := by
  classical
  exact if conflict memo a then a else overlay memo (transplant memo a)

theorem blindRow_covered (memo:Memo) (a:Answers) (k:Counter) (win:first (blindRow memo a)=some k) :
    ∃ j, first a=some j ∧ blindRow memo a k=a j := by
  classical
  by_cases bad:conflict memo a
  · exact ⟨k,by simpa [blindRow,bad] using win,by simp [blindRow,bad]⟩
  · rw [blindRow,if_neg bad] at win ⊢
    have kfirst:first (overlay memo a)=some k:=(first_same (overlay_accept memo (transplant_accept memo a))).symm.trans win
    have unseen:memo k=none:=by
      cases e:memo k with
      | none=>rfl
      | some v=>exact (bad ⟨k,kfirst,by rw [e];rfl⟩).elim
    have kyes:=first_good kfirst
    simp only [overlay,unseen,Option.getD_none] at kyes
    obtain ⟨j,jfirst⟩:=first_exists kyes
    exact ⟨j,jfirst,by simp [overlay,unseen,transplant,kfirst,jfirst]⟩

end ShrincsGolfCandidate.V3.Selective2940
