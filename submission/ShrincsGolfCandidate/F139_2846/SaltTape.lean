import ShrincsGolfCandidate.F139_2846.Spec

/-!
# F139_2846 selective-salt tape (`2^25` folded-salt walk)

First-accept swap on an `H_MSG` row, cached fibre coupling, and transplant keeping a fresh row
uniform while honouring a memo.
-/

namespace ShrincsGolfCandidate.F139_2846.Selective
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

abbrev Answer:=BitVec 256
abbrev Counter:=Fin (2^25)
abbrev Answers:=Counter→Answer
variable (accept : Answer → Bool)

abbrev Good := {a : Answer // accept a = true}

noncomputable def first (base:Answers) : Option Counter :=
  (findCtrAux (fun c=>accept (base (Fin.ofNat _ c))) (2^25) 0).map (Fin.ofNat _)

theorem first_good {base:Answers} {k:Counter} (hit:first accept base=some k) : accept (base k)=true := by
  unfold first at hit
  cases h:findCtrAux (fun c=>accept (base (Fin.ofNat _ c))) (2^25) 0 with
  | none=>rw [h] at hit; contradiction
  | some c=>
    simp only [h,Option.map_some,Option.some.injEq] at hit
    rw [←hit];exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {a b:Answers} (bits:∀ c:Counter,accept (a c)=accept (b c)) : first accept a=first accept b := by
  unfold first
  congr 2
  funext c;exact bits _

noncomputable def swapRow (base:Answers) (g:(Good accept)) : Answers×(Good accept) :=
  match h:first accept base with
  | none=>(base,g)
  | some k=>(Function.update base k g.val,⟨base k,first_good accept h⟩)

theorem swap_none {base:Answers} (g:(Good accept)) (h:first accept base=none) : swapRow accept base g=(base,g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x;rw [h] at x;cases x

theorem swap_some {base:Answers} (g:(Good accept)) {k:Counter} (h:first accept base=some k) :
    swapRow accept base g=(Function.update base k g.val,⟨base k,first_good accept h⟩) := by
  unfold swapRow
  split
  · rename_i x;rw [h] at x;cases x
  · rename_i c x;have eq:=Option.some.inj (x.symm.trans h);subst c;rfl

theorem swapRow_accept (base:Answers) (g:(Good accept)) (c:Counter) :
    accept ((swapRow accept base g).1 c)=accept (base c) := by
  classical
  cases h:first accept base with
  | none=>rw [swap_none accept g h]
  | some k=>
    rw [swap_some accept g h]
    change accept (Function.update base k g.val c)=_
    by_cases e:c=k
    · subst c;rw [Function.update_self,g.property,first_good accept h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (base:Answers) (g:(Good accept)) : first accept (swapRow accept base g).1=first accept base :=
  first_same accept (swapRow_accept accept base g)

theorem swapRow_involutive : Function.Involutive (fun v:Answers×(Good accept)=>swapRow accept v.1 v.2) := by
  classical
  rintro ⟨base,g⟩
  change swapRow accept (swapRow accept base g).1 (swapRow accept base g).2=(base,g)
  cases h:first accept base with
  | none=>rw [swap_none accept g h];exact swap_none accept _ h
  | some k=>
    have eq:=swapRow_first accept base g
    rw [swap_some accept g h,h] at eq
    rw [swap_some accept g h,swap_some accept _ eq]
    apply Prod.ext
    · funext c
      by_cases e:c=k
      · subst c;exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext;exact Function.update_self _ _ _

noncomputable def rowEquiv : Answers×(Good accept) ≃ Answers×(Good accept) where
  toFun v:=swapRow accept v.1 v.2
  invFun v:=swapRow accept v.1 v.2
  left_inv := swapRow_involutive accept
  right_inv := swapRow_involutive accept

/-- The entire product-uniform law is preserved, even when several counters pass. -/
theorem swapRow_count (event:Answers×(Good accept)→Prop) :
    Nat.card {v:Answers×(Good accept) // event (swapRow accept v.1 v.2)} = Nat.card {v:Answers×(Good accept) // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv (rowEquiv accept) (fun _=>Iff.rfl))

theorem unchanged_unless_winner (base:Answers) (g:(Good accept)) (c:Counter) (miss:first accept base≠some c) :
    (swapRow accept base g).1 c=base c := by
  cases h:first accept base with
  | none=>rw [swap_none accept g h]
  | some k=>
    have neq:c≠k:=by rintro rfl;exact miss h
    rw [swap_some accept g h];exact Function.update_of_ne neq _ _

theorem cached_negative_unchanged (base:Answers) (g:(Good accept)) (c:Counter) (reject:accept (base c)=false) :
    (swapRow accept base g).1 c=base c :=
  unchanged_unless_winner accept base g c (fun h=>Bool.noConfusion (reject.symm.trans (first_good accept h)))

theorem winner_is_tape (base:Answers) (g:(Good accept)) (k:Counter) (win:first accept base=some k) :
    (swapRow accept base g).1 k=g.val := by rw [swap_some accept g win];exact Function.update_self _ _ _

/-- A cache fibre on a single finite H_MSG row. Missing entries are truly unconstrained. -/
abbrev Consistent (cache:Counter→Option Answer) := {t:Answers // ∀ k a, cache k=some a → t k=a}

noncomputable def exposed (cache:Counter→Option Answer) (base:Answers) : Prop :=
  ∃ k,first accept base=some k ∧ (cache k).isSome=true

private theorem swap_respects {cache:Counter→Option Answer} (base:Consistent cache) (g:(Good accept))
    (fresh:¬exposed accept cache base.val) : ∀ k a,cache k=some a → (swapRow accept base.val g).1 k=a := by
  intro k a seen
  have miss:first accept base.val≠some k:=fun firstK=>fresh ⟨k,firstK,by rw [seen];rfl⟩
  exact (unchanged_unless_winner accept _ _ _ miss).trans (base.property k a seen)

/-- On an already opened winner the coupling is the identity. On every other fibre
    it exchanges exactly the first accepting answer and the independent good answer. -/
noncomputable def swapCache {cache:Counter→Option Answer} (v:Consistent cache × (Good accept)) : Consistent cache × (Good accept) := by
  classical
  exact if h:exposed accept cache v.1.val then v else
    (⟨(swapRow accept v.1.val v.2).1,swap_respects accept v.1 v.2 h⟩,(swapRow accept v.1.val v.2).2)

theorem swapCache_involutive (cache:Counter→Option Answer) : Function.Involutive (swapCache accept (cache:=cache)) := by
  classical
  rintro ⟨r,g⟩
  by_cases e:exposed accept cache r.val
  · simp [swapCache,e]
  · let z:=swapRow accept r.val g
    have same:first accept z.1=first accept r.val:=swapRow_first accept _ _
    have hidden:¬exposed accept cache z.1:=by unfold exposed;rw [same];exact e
    have twice:swapRow accept z.1 z.2=(r.val,g):=swapRow_involutive accept (r.val,g)
    have into : swapCache accept (r,g)=(⟨z.1,swap_respects accept r g e⟩,z.2):=dif_neg e
    rw [into]
    change (if _h:exposed accept cache z.1 then _ else _)=(r,g)
    rw [dif_neg hidden]
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst twice
    · change (swapRow accept z.1 z.2).2=g
      exact congrArg (fun a:Answers×(Good accept)=>a.2) twice

noncomputable def cacheEquiv (cache:Counter→Option Answer) : Consistent cache × (Good accept) ≃ Consistent cache × (Good accept) :=
  ⟨swapCache accept,swapCache accept,swapCache_involutive accept cache,swapCache_involutive accept cache⟩

/-- Equality of the probability of every event on a fixed finite memo, without an independence
    assumption about that memo. This form works for tables with no successful counter. -/
theorem conditional_count (cache:Counter→Option Answer) (E:Consistent cache×(Good accept)→Prop) :
    Nat.card {x:Consistent cache×(Good accept) // E (swapCache accept x)}=Nat.card {x:Consistent cache×(Good accept) // E x} :=
  Nat.card_congr (Equiv.subtypeEquiv (cacheEquiv accept cache) (fun _=>Iff.rfl))

theorem revealed_winner (cache:Counter→Option Answer) (v:Consistent cache×(Good accept)) (k:Counter)
    (firstK:first accept v.1.val=some k) (hidden:cache k=none) :
    (swapCache accept v).1.val k=v.2.val := by
  classical
  have off:¬exposed accept cache v.1.val:=by
    rintro ⟨c,fc,old⟩
    have eq:=Option.some.inj (fc.symm.trans firstK)
    subst c;rw [hidden] at old;cases old
  unfold swapCache
  rw [dif_neg off]
  exact winner_is_tape accept _ _ k firstK

/-- Every conflicting memo entry necessarily contains an accepting raw answer. -/
theorem bad_requires_prior_accept {cache:Counter→Option Answer} {r:Consistent cache} (bad:exposed accept cache r.val) :
    ∃ c a,cache c=some a ∧ accept a=true := by
  obtain ⟨c,fc,seen⟩:=bad
  cases he:cache c with
  | none=>rw [he] at seen;cases seen
  | some a=>exact ⟨c,a,he,(congrArg accept (r.property _ _ he)).symm.trans (first_good accept fc)⟩

abbrev Memo:=Counter→Option Answer
def overlay (memo:Memo) (a:Answers) : Answers := fun c=>(memo c).getD (a c)

private theorem first_exists {a:Answers} {k:Counter} (yes:accept (a k)=true) : ∃ j,first accept a=some j := by
  unfold first
  cases h:findCtrAux (fun c=>accept (a (Fin.ofNat _ c))) (2^25) 0 with
  | some j=>exact ⟨_,rfl⟩
  | none=>
    have hk:=findCtrAux_none' _ _ _ h k.val (Nat.zero_le _) (by exact k.isLt)
    have ident:Fin.ofNat (2^25) k.val=k:=by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
    rw [ident,yes] at hk
    cases hk

noncomputable def transplant (memo:Memo) (a:Answers) : Answers :=
  match first accept (overlay memo a),first accept a with
  | some k,some j=> if memo k=none then a ∘ Equiv.swap k j else a
  | _,_=>a

theorem transplant_accept (memo:Memo) (a:Answers) (c:Counter) :
    accept (transplant accept memo a c)=accept (a c) := by
  classical
  cases hk:first accept (overlay memo a) with
  | none=>simp [transplant,hk]
  | some k=>
    cases hj:first accept a with
    | none=>simp [transplant,hk,hj]
    | some j=>
      by_cases unseen:memo k=none
      · have kyes:=first_good accept hk
        simp only [overlay,unseen,Option.getD_none] at kyes
        have jyes:=first_good accept hj
        by_cases ck:c=k
        · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
        · by_cases cj:c=j
          · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
          · simp [transplant,hk,hj,unseen,Equiv.swap_apply_of_ne_of_ne ck cj]
      · simp [transplant,hk,hj,unseen]

theorem overlay_accept {a b:Answers} (memo:Memo)
    (eq:∀c,accept (a c)=accept (b c)) :
    ∀c,accept (overlay memo a c)=accept (overlay memo b c) := by
  intro c;unfold overlay;cases memo c with
  | none=>exact eq c
  | some _=>rfl

theorem transplant_involutive (memo:Memo) : Function.Involutive (transplant accept memo) := by
  classical
  intro a
  have h₁:=first_same accept (transplant_accept accept memo a)
  have h₂:=first_same accept (overlay_accept accept memo (transplant_accept accept memo a))
  unfold transplant at h₁ h₂ ⊢
  cases hk:first accept (overlay memo a) <;> cases hj:first accept a <;> simp only [hk,hj] at h₁ h₂ ⊢
  rename_i k j
  by_cases unseen:memo k=none
  · simp only [unseen,if_true] at h₁ h₂ ⊢
    simp only [h₂,h₁,unseen,if_true]
    funext c;exact congrArg a (Equiv.swap_apply_self _ _ _)
  · simp only [unseen,if_false] at h₁ h₂ ⊢
    simp [hk,hj,unseen]

noncomputable def transplantEquiv (memo:Memo) : Answers ≃ Answers :=
  ⟨transplant accept memo,transplant accept memo,transplant_involutive accept memo,transplant_involutive accept memo⟩

/-- Every fresh full table remains exactly uniform after exchanging the two accepting
    coordinates. Cached cells are then read through the ordinary memo overlay. -/
theorem transplant_law (memo:Memo) :
    𝒮[(overlay memo ∘ transplant accept memo) <$> ($ᵗ Answers)] =
    𝒮[overlay memo <$> ($ᵗ Answers)] := by
  have uniform:=evalSPMF_map_bijective_uniform_cross Answers (transplantEquiv accept memo) (transplantEquiv accept memo).bijective
  have mapped:=congrArg (fun d:SPMF Answers=>overlay memo <$> d) uniform
  simpa only [←evalSPMF_map,Functor.map_map,transplantEquiv,Equiv.coe_fn_mk,Function.comp_def] using mapped

noncomputable def conflict (memo:Memo) (a:Answers):Prop := exposed accept memo (overlay memo a)

/-- On the bad branch use the unmodified offline tape. This keeps every actual opening
    below a member of the independent tape's signing history, including bad runs. -/
noncomputable def blindRow (memo:Memo) (a:Answers):Answers := by
  classical
  exact if conflict accept memo a then a else overlay memo (transplant accept memo a)

theorem blindRow_covered (memo:Memo) (a:Answers) (k:Counter) (win:first accept (blindRow accept memo a)=some k) :
    ∃ j, first accept a=some j ∧ blindRow accept memo a k=a j := by
  classical
  by_cases bad:conflict accept memo a
  · exact ⟨k,by simpa [blindRow,bad] using win,by simp [blindRow,bad]⟩
  · rw [blindRow,if_neg bad] at win ⊢
    have kfirst:first accept (overlay memo a)=some k:=(first_same accept (overlay_accept accept memo (transplant_accept accept memo a))).symm.trans win
    have unseen:memo k=none:=by
      cases e:memo k with
      | none=>rfl
      | some v=>exact (bad ⟨k,kfirst,by rw [e];rfl⟩).elim
    have kyes:=first_good accept kfirst
    simp only [overlay,unseen,Option.getD_none] at kyes
    obtain ⟨j,jfirst⟩:=first_exists accept kyes
    exact ⟨j,jfirst,by simp [overlay,unseen,transplant,kfirst,jfirst]⟩

theorem overlay_overlay (memo:Memo) (a:Answers) : overlay memo (overlay memo a)=overlay memo a := by
  funext c
  unfold overlay
  cases memo c <;> rfl

/-- The row that the signer installs is predicted exactly when the offline row is. -/
theorem conflict_blindRow (memo:Memo) (a:Answers) : conflict accept memo (blindRow accept memo a) ↔ conflict accept memo a := by
  classical
  by_cases bad:conflict accept memo a
  · simp [blindRow,bad]
  · have eq:blindRow accept memo a=overlay memo (transplant accept memo a):=by simp [blindRow,bad]
    have same:first accept (overlay memo (transplant accept memo a))=first accept (overlay memo a):=
      first_same accept (overlay_accept accept memo (transplant_accept accept memo a))
    rw [eq]
    unfold conflict exposed
    rw [overlay_overlay,same]

/-- Off the bad event the installed row keeps every memoised answer. -/
theorem blindRow_keeps (memo:Memo) (a:Answers) (safe:¬conflict accept memo a) (c:Counter) (v:Answer)
    (seen:memo c=some v) : blindRow accept memo a c=v := by
  classical
  simp [blindRow,safe,overlay,seen]

end ShrincsGolfCandidate.F139_2846.Selective
