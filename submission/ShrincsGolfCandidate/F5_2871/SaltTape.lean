import ShrincsGolfCandidate.F5_2871.Spec
import ShrincsGolfCandidate.F5_2871.SaltCharge

set_option Elab.async false

section

/-!
# F5_2871 selective-salt tape (`2^25` folded-salt walk)

First-accept swap on an `H_MSG` row, cached fibre coupling, and transplant keeping a fresh row
uniform while honouring a memo.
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

abbrev Answer:=BitVec 256
abbrev Counter:=Fin (2^25)
abbrev Answers:=Counter→Answer
abbrev Good:={a:Answer // hmsgAccept a=true}

noncomputable def first (base:Answers) : Option Counter :=
  (findCtrAux (fun c=>hmsgAccept (base (Fin.ofNat _ c))) (2^25) 0).map (Fin.ofNat _)

theorem first_good {base:Answers} {k:Counter} (hit:first base=some k) : hmsgAccept (base k)=true := by
  unfold first at hit
  cases h:findCtrAux (fun c=>hmsgAccept (base (Fin.ofNat _ c))) (2^25) 0 with
  | none=>rw [h] at hit; contradiction
  | some c=>
    simp only [h,Option.map_some,Option.some.injEq] at hit
    rw [←hit];exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {a b:Answers} (bits:∀ c:Counter,hmsgAccept (a c)=hmsgAccept (b c)) : first a=first b := by
  unfold first
  congr 2
  funext c;exact bits _

noncomputable def swapRow (base:Answers) (g:Good) : Answers×Good :=
  match h:first base with
  | none=>(base,g)
  | some k=>(Function.update base k g.val,⟨base k,first_good h⟩)

theorem swap_none {base:Answers} (g:Good) (h:first base=none) : swapRow base g=(base,g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x;rw [h] at x;cases x

theorem swap_some {base:Answers} (g:Good) {k:Counter} (h:first base=some k) :
    swapRow base g=(Function.update base k g.val,⟨base k,first_good h⟩) := by
  unfold swapRow
  split
  · rename_i x;rw [h] at x;cases x
  · rename_i c x;have eq:=Option.some.inj (x.symm.trans h);subst c;rfl

theorem swapRow_accept (base:Answers) (g:Good) (c:Counter) :
    hmsgAccept ((swapRow base g).1 c)=hmsgAccept (base c) := by
  classical
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    rw [swap_some g h]
    change hmsgAccept (Function.update base k g.val c)=_
    by_cases e:c=k
    · subst c;rw [Function.update_self,g.property,first_good h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (base:Answers) (g:Good) : first (swapRow base g).1=first base :=
  first_same (swapRow_accept base g)

theorem swapRow_involutive : Function.Involutive (fun v:Answers×Good=>swapRow v.1 v.2) := by
  classical
  rintro ⟨base,g⟩
  change swapRow (swapRow base g).1 (swapRow base g).2=(base,g)
  cases h:first base with
  | none=>rw [swap_none g h];exact swap_none _ h
  | some k=>
    have eq:=swapRow_first base g
    rw [swap_some g h,h] at eq
    rw [swap_some g h,swap_some _ eq]
    apply Prod.ext
    · funext c
      by_cases e:c=k
      · subst c;exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext;exact Function.update_self _ _ _

noncomputable def rowEquiv : Answers×Good ≃ Answers×Good where
  toFun v:=swapRow v.1 v.2
  invFun v:=swapRow v.1 v.2
  left_inv:=swapRow_involutive
  right_inv:=swapRow_involutive

/-- The entire product-uniform law is preserved, even when several counters pass. -/
theorem swapRow_count (event:Answers×Good→Prop) :
    Nat.card {v:Answers×Good // event (swapRow v.1 v.2)} = Nat.card {v:Answers×Good // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv rowEquiv (fun _=>Iff.rfl))

theorem unchanged_unless_winner (base:Answers) (g:Good) (c:Counter) (miss:first base≠some c) :
    (swapRow base g).1 c=base c := by
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    have neq:c≠k:=by rintro rfl;exact miss h
    rw [swap_some g h];exact Function.update_of_ne neq _ _

theorem cached_negative_unchanged (base:Answers) (g:Good) (c:Counter) (reject:hmsgAccept (base c)=false) :
    (swapRow base g).1 c=base c :=
  unchanged_unless_winner base g c (fun h=>Bool.noConfusion (reject.symm.trans (first_good h)))

theorem winner_is_tape (base:Answers) (g:Good) (k:Counter) (win:first base=some k) :
    (swapRow base g).1 k=g.val := by rw [swap_some g win];exact Function.update_self _ _ _

/-- A cache fibre on a single finite H_MSG row. Missing entries are truly unconstrained. -/
abbrev Consistent (cache:Counter→Option Answer) := {t:Answers // ∀ k a, cache k=some a → t k=a}

noncomputable def exposed (cache:Counter→Option Answer) (base:Answers) : Prop :=
  ∃ k,first base=some k ∧ (cache k).isSome=true

private theorem swap_respects {cache:Counter→Option Answer} (base:Consistent cache) (g:Good)
    (fresh:¬exposed cache base.val) : ∀ k a,cache k=some a → (swapRow base.val g).1 k=a := by
  intro k a seen
  have miss:first base.val≠some k:=fun firstK=>fresh ⟨k,firstK,by rw [seen];rfl⟩
  exact (unchanged_unless_winner _ _ _ miss).trans (base.property k a seen)

/-- On an already opened winner the coupling is the identity. On every other fibre
    it exchanges exactly the first accepting answer and the independent good answer. -/
noncomputable def swapCache {cache:Counter→Option Answer} (v:Consistent cache × Good) : Consistent cache × Good := by
  classical
  exact if h:exposed cache v.1.val then v else
    (⟨(swapRow v.1.val v.2).1,swap_respects v.1 v.2 h⟩,(swapRow v.1.val v.2).2)

theorem swapCache_involutive (cache:Counter→Option Answer) : Function.Involutive (swapCache (cache:=cache)) := by
  classical
  rintro ⟨r,g⟩
  by_cases e:exposed cache r.val
  · simp [swapCache,e]
  · let z:=swapRow r.val g
    have same:first z.1=first r.val:=swapRow_first _ _
    have hidden:¬exposed cache z.1:=by unfold exposed;rw [same];exact e
    have twice:swapRow z.1 z.2=(r.val,g):=swapRow_involutive (r.val,g)
    have into : swapCache (r,g)=(⟨z.1,swap_respects r g e⟩,z.2):=dif_neg e
    rw [into]
    change (if _h:exposed cache z.1 then _ else _)=(r,g)
    rw [dif_neg hidden]
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst twice
    · change (swapRow z.1 z.2).2=g
      exact congrArg (fun a:Answers×Good=>a.2) twice

noncomputable def cacheEquiv (cache:Counter→Option Answer) : Consistent cache × Good ≃ Consistent cache × Good :=
  ⟨swapCache,swapCache,swapCache_involutive cache,swapCache_involutive cache⟩

/-- Equality of the probability of every event on a fixed finite memo, without an independence
    assumption about that memo. This form works for tables with no successful counter. -/
theorem conditional_count (cache:Counter→Option Answer) (E:Consistent cache×Good→Prop) :
    Nat.card {x:Consistent cache×Good // E (swapCache x)}=Nat.card {x:Consistent cache×Good // E x} :=
  Nat.card_congr (Equiv.subtypeEquiv (cacheEquiv cache) (fun _=>Iff.rfl))

theorem revealed_winner (cache:Counter→Option Answer) (v:Consistent cache×Good) (k:Counter)
    (firstK:first v.1.val=some k) (hidden:cache k=none) :
    (swapCache v).1.val k=v.2.val := by
  classical
  have off:¬exposed cache v.1.val:=by
    rintro ⟨c,fc,old⟩
    have eq:=Option.some.inj (fc.symm.trans firstK)
    subst c;rw [hidden] at old;cases old
  unfold swapCache
  rw [dif_neg off]
  exact winner_is_tape _ _ k firstK

/-- Every conflicting memo entry necessarily contains an accepting raw answer. -/
theorem bad_requires_prior_accept {cache:Counter→Option Answer} {r:Consistent cache} (bad:exposed cache r.val) :
    ∃ c a,cache c=some a ∧ hmsgAccept a=true := by
  obtain ⟨c,fc,seen⟩:=bad
  cases he:cache c with
  | none=>rw [he] at seen;cases seen
  | some a=>exact ⟨c,a,he,(congrArg hmsgAccept (r.property _ _ he)).symm.trans (first_good fc)⟩

abbrev Memo:=Counter→Option Answer
def overlay (memo:Memo) (a:Answers) : Answers := fun c=>(memo c).getD (a c)

private theorem first_exists {a:Answers} {k:Counter} (yes:hmsgAccept (a k)=true) : ∃ j,first a=some j := by
  unfold first
  cases h:findCtrAux (fun c=>hmsgAccept (a (Fin.ofNat _ c))) (2^25) 0 with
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

theorem overlay_overlay (memo:Memo) (a:Answers) : overlay memo (overlay memo a)=overlay memo a := by
  funext c
  unfold overlay
  cases memo c <;> rfl

/-- The row that the signer installs is predicted exactly when the offline row is. -/
theorem conflict_blindRow (memo:Memo) (a:Answers) : conflict memo (blindRow memo a) ↔ conflict memo a := by
  classical
  by_cases bad:conflict memo a
  · simp [blindRow,bad]
  · have eq:blindRow memo a=overlay memo (transplant memo a):=by simp [blindRow,bad]
    have same:first (overlay memo (transplant memo a))=first (overlay memo a):=
      first_same (overlay_accept memo (transplant_accept memo a))
    rw [eq]
    unfold conflict exposed
    rw [overlay_overlay,same]

/-- Off the bad event the installed row keeps every memoised answer. -/
theorem blindRow_keeps (memo:Memo) (a:Answers) (safe:¬conflict memo a) (c:Counter) (v:Answer)
    (seen:memo c=some v) : blindRow memo a c=v := by
  classical
  simp [blindRow,safe,overlay,seen]

end ShrincsGolfCandidate.F5_2871.Selective
end

section

/-!
# Folded salt: the scan bound

The signer's digest search for a message walks the cells `0, 1, 2, …` of one row. A fresh row is
*predicted* (`conflict`) when its first accepting cell, read through the memo of earlier raw
queries, is a memoised cell. For a fixed memo this file bounds the probability of that event over
a fresh uniform row by a quantity that is linear in the memo:

    Pr[conflict memo] ≤ ∑ c, rejectRate ^ c * cellWeight (memo c),

where an unmemoised cell weighs nothing, a memoised cell weighs `gateRate`, and a memoised
accepting cell weighs `gateRate + 1`.

Proof: let `n₀` be the first memoised accepting cell. A predicted row rejects at every unmemoised
cell before `n₀`; these cells are independent, so the probability is `rejectRate ^ u` with `u` the
number of unmemoised cells before `n₀`. Walking the prefix cell by cell, an unmemoised cell
multiplies by `rejectRate` and a memoised cell is paid `rejectRate ^ c * gateRate`
(`rejectRate + gateRate = 1`).
-/

namespace ShrincsGolfCandidate.F5_2871.Selective
open ShrincsGolf Requests BgsCode Spec OracleComp OracleSpec OracleComp.EvalDist
open SaltCharge (gateRate)
open scoped ENNReal
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option backward.isDefEq.respectTransparency false

/-! ### Independent cells, for arbitrary finite index and answer types -/

section Generic
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [SampleableType (ι → β)]

/-- `R^n T^r / T^(n+r) = (R/T)^n`. -/
theorem count_ratio (R T n r : Nat) (hT : T ≠ 0) :
    ((R ^ n * T ^ r : Nat) : ℝ≥0∞) / ((T ^ (n + r) : Nat) : ℝ≥0∞) =
      ((R : ℝ≥0∞) / (T : ℝ≥0∞)) ^ n := by
  have h0 : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hT
  have ht : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
  rw [pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    ENNReal.mul_div_mul_right _ _ (pow_ne_zero r h0) (ENNReal.pow_ne_top ht)]
  simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- The cells of a uniform row are independent: a fixed set of cells is rejected with the product
probability. -/
theorem all_false (acc : β → Bool) (U : Finset ι) (R T : Nat)
    (rejecting : Fintype.card {x : β // acc x = false} = R) (total : Fintype.card β = T)
    (inhabited : T ≠ 0) :
    Pr[fun a : ι → β => ∀ c ∈ U, acc (a c) = false | ($ᵗ (ι → β))] =
      ((R : ℝ≥0∞) / (T : ℝ≥0∞)) ^ U.card := by
  classical
  let P : ι → β → Prop := fun c x => c ∈ U → acc x = false
  let e : {a : ι → β // ∀ c ∈ U, acc (a c) = false} ≃ ((c : ι) → {x : β // P c x}) :=
    { toFun := fun a c => ⟨a.val c, fun hc => a.property c hc⟩
      invFun := fun g => ⟨fun c => (g c).val, fun c hc => (g c).property hc⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard (c : ι) : Fintype.card {x : β // P c x} =
      if c ∈ U then Fintype.card {x : β // acc x = false} else Fintype.card β := by
    by_cases h : c ∈ U
    · rw [if_pos h]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => ⟨fun hp => hp h, fun hr _ => hr⟩))
    · rw [if_neg h]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x hc => absurd hc h))
  have same : (Finset.univ.filter (fun c : ι => c ∈ U)) = U := by
    ext c
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩
  have parts : U.card + (Finset.univ.filter (fun c : ι => ¬ c ∈ U)).card = Fintype.card ι := by
    have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun c => c ∈ U)
    rw [Finset.card_univ, same] at split
    exact split
  have count : Fintype.card {a : ι → β // ∀ c ∈ U, acc (a c) = false} =
      Fintype.card {x : β // acc x = false} ^ U.card *
        Fintype.card β ^ (Finset.univ.filter (fun c : ι => ¬ c ∈ U)).card := by
    rw [Fintype.card_congr e, Fintype.card_pi, Finset.prod_congr rfl (fun c _ => hcard c),
      Finset.prod_ite, Finset.prod_const, Finset.prod_const, same]
  rw [probEvent_uniformSample, ← Fintype.card_subtype, count, Fintype.card_fun, ← parts, rejecting, total]
  exact count_ratio _ _ _ _ inhabited

omit [Fintype ι] [DecidableEq ι] [SampleableType (ι → β)] in
/-- Accepted and rejected answers partition the answer type. -/
theorem card_split (acc : β → Bool) :
    Fintype.card {x : β // acc x = false} + Fintype.card {x : β // acc x = true} = Fintype.card β := by
  classical
  have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β)) (fun x => acc x = true)
  have same : (Finset.univ.filter (fun x : β => ¬ acc x = true)) =
      Finset.univ.filter (fun x : β => acc x = false) :=
    Finset.filter_congr (fun x _ => by simp)
  rw [same, Finset.card_univ] at split
  rw [Fintype.card_subtype, Fintype.card_subtype, add_comm]
  exact split

end Generic

/-! ### Rates -/

/-- Number of rejecting digests. -/
def REJECT : Nat := 2 ^ 256 - HMSG_ACCEPT_COUNT

theorem card_answer : Fintype.card (BitVec 256) = 2 ^ 256 := by simp



theorem card_accept : Fintype.card {x : BitVec 256 // hmsgAccept x = true} = HMSG_ACCEPT_COUNT :=
  (Fintype.card_subtype _).trans card_hmsgAccept

theorem card_reject : Fintype.card {x : BitVec 256 // hmsgAccept x = false} = REJECT := by
  have key : ∀ a b t g : Nat, a + b = t → b = g → t = 2 ^ 256 → a = 2 ^ 256 - g := by
    intro a b t g h1 h2 h3
    omega
  exact key _ _ _ _ (card_split (β := BitVec 256) hmsgAccept) card_accept card_answer

theorem reject_add : REJECT + HMSG_ACCEPT_COUNT = 2 ^ 256 := by
  have key : ∀ a b t g r : Nat, a + b = t → b = g → t = 2 ^ 256 → a = r → r + g = 2 ^ 256 := by
    intro a b t g r h1 h2 h3 h4
    omega
  exact key _ _ _ _ _ (card_split (β := BitVec 256) hmsgAccept) card_accept card_answer card_reject

/-- Probability that a uniform digest is rejected. -/
noncomputable def rejectRate : ℝ≥0∞ := (REJECT : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞)

theorem gateRate_eq : gateRate = (HMSG_ACCEPT_COUNT : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  unfold gateRate
  norm_num

theorem rate_add : rejectRate + gateRate = 1 := by
  rw [gateRate_eq, rejectRate, ← ENNReal.add_div, ← Nat.cast_add, reject_add]
  exact ENNReal.div_self (by norm_num) (by simp)

theorem rejectRate_le_one : rejectRate ≤ 1 := by
  rw [← rate_add]
  exact le_self_add

/-- A fixed set of cells of a fresh row is rejected with probability `rejectRate ^ card`. -/
theorem all_reject (U : Finset Counter) :
    Pr[fun a : Answers => ∀ c ∈ U, hmsgAccept (a c) = false | ($ᵗ Answers)] =
      rejectRate ^ U.card :=
  all_false (ι := Counter) (β := BitVec 256) hmsgAccept U REJECT (2 ^ 256) card_reject card_answer
    (by positivity)

/-! ### Walking a prefix of the row -/

section Prefix
variable {N : Nat}

/-- The unmemoised cells among the first `n`. -/
noncomputable def unseen (memo : Fin N → Option (BitVec 256)) (n : Nat) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun c : Fin N => c.val < n ∧ memo c = none)

/-- What the memoised cells among the first `n` are charged. -/
noncomputable def seenSum (memo : Fin N → Option (BitVec 256)) (n : Nat) : ℝ≥0∞ := by
  classical
  exact ∑ c : Fin N, if c.val < n ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0

theorem mem_unseen (memo : Fin N → Option (BitVec 256)) (n : Nat) (c : Fin N) :
    c ∈ unseen memo n ↔ c.val < n ∧ memo c = none := by
  classical
  unfold unseen
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

theorem unseen_zero (memo : Fin N → Option (BitVec 256)) : (unseen memo 0).card = 0 := by
  rw [Finset.card_eq_zero]
  ext c
  rw [mem_unseen]
  constructor
  · intro h
    exact absurd h.1 (Nat.not_lt_zero _)
  · intro h
    exact absurd h (Finset.notMem_empty c)

theorem unseen_succ_none (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N)
    (free : memo ⟨n, h⟩ = none) : (unseen memo (n + 1)).card = (unseen memo n).card + 1 := by
  classical
  have fresh : (⟨n, h⟩ : Fin N) ∉ unseen memo n := by
    rw [mem_unseen]
    intro hit
    exact absurd hit.1 (Nat.lt_irrefl n)
  have eq : unseen memo (n + 1) = insert (⟨n, h⟩ : Fin N) (unseen memo n) := by
    ext c
    rw [Finset.mem_insert, mem_unseen, mem_unseen]
    constructor
    · rintro ⟨lt, none⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | eq'
      · exact Or.inr ⟨lt', none⟩
      · exact Or.inl (Fin.ext eq')
    · rintro (rfl | ⟨lt, none⟩)
      · exact ⟨Nat.lt_succ_self n, free⟩
      · exact ⟨Nat.lt_succ_of_lt lt, none⟩
  rw [eq, Finset.card_insert_of_notMem fresh]

theorem unseen_succ_some (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N)
    (used : memo ⟨n, h⟩ ≠ none) : unseen memo (n + 1) = unseen memo n := by
  ext c
  rw [mem_unseen, mem_unseen]
  constructor
  · rintro ⟨lt, none⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | eq'
    · exact ⟨lt', none⟩
    · have same : c = ⟨n, h⟩ := Fin.ext eq'
      rw [same] at none
      exact absurd none used
  · rintro ⟨lt, none⟩
    exact ⟨Nat.lt_succ_of_lt lt, none⟩

theorem seenSum_zero (memo : Fin N → Option (BitVec 256)) : seenSum memo 0 = 0 := by
  classical
  unfold seenSum
  apply Finset.sum_eq_zero
  intro c _
  rw [if_neg]
  intro h
  exact absurd h.1 (Nat.not_lt_zero _)

theorem seenSum_succ (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N) :
    seenSum memo (n + 1) = seenSum memo n +
      (if memo ⟨n, h⟩ ≠ none then rejectRate ^ n * gateRate else 0) := by
  classical
  unfold seenSum
  have point (c : Fin N) :
      (if c.val < n + 1 ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0) =
        (if c.val < n ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0) +
          (if c = ⟨n, h⟩ then (if memo c ≠ none then rejectRate ^ c.val * gateRate else 0) else 0) := by
    rcases Nat.lt_trichotomy c.val n with lt | eq | gt
    · have ne : c ≠ ⟨n, h⟩ := fun e => absurd (congrArg Fin.val e) (Nat.ne_of_lt lt)
      rw [if_neg ne, add_zero]
      by_cases used : memo c ≠ none
      · rw [if_pos ⟨Nat.lt_succ_of_lt lt, used⟩, if_pos ⟨lt, used⟩]
      · rw [if_neg (fun hh => used hh.2), if_neg (fun hh => used hh.2)]
    · have same : c = ⟨n, h⟩ := Fin.ext eq
      rw [if_pos same, if_neg (show ¬ (c.val < n ∧ memo c ≠ none) from
        fun hh => absurd hh.1 (by rw [eq]; exact Nat.lt_irrefl n)), zero_add]
      by_cases used : memo c ≠ none
      · rw [if_pos ⟨by rw [eq]; exact Nat.lt_succ_self n, used⟩, if_pos used]
      · rw [if_neg (fun hh => used hh.2), if_neg used]
    · have ne : c ≠ ⟨n, h⟩ := fun e => absurd (congrArg Fin.val e) (Nat.ne_of_gt gt)
      rw [if_neg ne, add_zero, if_neg (fun hh => absurd hh.1 (by omega)),
        if_neg (fun hh => absurd hh.1 (by omega))]
  rw [Finset.sum_congr rfl (fun c _ => point c), Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_univ _)]

/-- The probability that the unmemoised cells of a prefix all reject is covered by the untouched
prefix plus the charge of its memoised cells. -/
theorem prefix_linear (memo : Fin N → Option (BitVec 256)) :
    ∀ n, n ≤ N → rejectRate ^ (unseen memo n).card ≤ rejectRate ^ n + seenSum memo n
  | 0, _ => by
    rw [unseen_zero, pow_zero]
    exact le_self_add
  | n + 1, hn => by
    have h : n < N := hn
    have ih := prefix_linear memo n (Nat.le_of_lt h)
    by_cases free : memo ⟨n, h⟩ = none
    · rw [unseen_succ_none memo n h free, seenSum_succ memo n h, if_neg (fun used => used free),
        add_zero, pow_succ, pow_succ]
      calc rejectRate ^ (unseen memo n).card * rejectRate
          ≤ (rejectRate ^ n + seenSum memo n) * rejectRate := mul_le_mul' ih le_rfl
        _ = rejectRate ^ n * rejectRate + seenSum memo n * rejectRate := add_mul _ _ _
        _ ≤ rejectRate ^ n * rejectRate + seenSum memo n * 1 :=
            add_le_add le_rfl (mul_le_mul' le_rfl rejectRate_le_one)
        _ = rejectRate ^ n * rejectRate + seenSum memo n := by rw [mul_one]
    · rw [unseen_succ_some memo n h free, seenSum_succ memo n h, if_pos free]
      calc rejectRate ^ (unseen memo n).card ≤ rejectRate ^ n + seenSum memo n := ih
        _ = rejectRate ^ n * (rejectRate + gateRate) + seenSum memo n := by rw [rate_add, mul_one]
        _ = rejectRate ^ (n + 1) + (seenSum memo n + rejectRate ^ n * gateRate) := by
            rw [mul_add, pow_succ]
            ac_rfl

end Prefix

/-! ### The bad event of one row -/

theorem first_before {base : Answers} {k : Counter} (hit : first base = some k) (c : Counter)
    (lt : c.val < k.val) : hmsgAccept (base c) = false := by
  unfold first at hit
  cases h : findCtrAux (fun c => hmsgAccept (base (Fin.ofNat _ c))) (2 ^ 25) 0 with
  | none => rw [h] at hit; contradiction
  | some x =>
    simp only [h, Option.map_some, Option.some.injEq] at hit
    have spec := findCtrAux_spec' _ _ _ _ h
    have xlt : x < 2 ^ 25 := by simpa only [Nat.zero_add] using spec.2.2.1
    have kval : k.val = x := by
      rw [← hit]
      exact Nat.mod_eq_of_lt xlt
    have rej := spec.2.2.2 c.val (Nat.zero_le _) (by rw [← kval]; exact lt)
    have ident : Fin.ofNat (2 ^ 25) c.val = c := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt c.isLt
    rw [ident] at rej
    exact rej

/-- Charge of one memo cell: nothing if it is free, `gateRate` if it is memoised, and one more if
the memoised answer is accepting. -/
noncomputable def cellWeight : Option Answer → ℝ≥0∞
  | none => 0
  | some v => gateRate + (if hmsgAccept v = true then 1 else 0)

/-- Linear bound for the probability that a fresh row is predicted. -/
noncomputable def scan (memo : Memo) : ℝ≥0∞ :=
  ∑ c : Counter, rejectRate ^ c.val * cellWeight (memo c)

theorem conflict_bound (memo : Memo) :
    Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] ≤ scan memo := by
  classical
  by_cases anyHit : ∃ n : Nat, ∃ c : Counter, c.val = n ∧ ∃ v, memo c = some v ∧ hmsgAccept v = true
  · obtain ⟨c0, c0val, v0, memo0, acc0⟩ := Nat.find_spec anyHit
    have minimal : ∀ c : Counter, (∃ v, memo c = some v ∧ hmsgAccept v = true) →
        Nat.find anyHit ≤ c.val := fun c h => Nat.find_min' anyHit ⟨c, rfl, h⟩
    have sub : ∀ a : Answers, conflict memo a →
        ∀ c ∈ unseen memo (Nat.find anyHit), hmsgAccept (a c) = false := by
      rintro a ⟨k, firstK, seenK⟩ c hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp seenK
      have good : hmsgAccept (overlay memo a k) = true := first_good firstK
      have gv : hmsgAccept v = true := by
        have : overlay memo a k = v := by unfold overlay; rw [hv]; rfl
        rw [this] at good
        exact good
      have le := minimal k ⟨v, hv, gv⟩
      have hc' := (mem_unseen memo _ c).mp hc
      have rej := first_before firstK c (lt_of_lt_of_le hc'.1 le)
      have : overlay memo a c = a c := by unfold overlay; rw [hc'.2]; rfl
      rw [this] at rej
      exact rej
    have step1 : Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] ≤
        rejectRate ^ (unseen memo (Nat.find anyHit)).card := by
      rw [← all_reject]
      exact probEvent_mono (fun a _ h => sub a h)
    have bound : Nat.find anyHit ≤ 2 ^ 25 := by
      rw [← c0val]
      exact Nat.le_of_lt c0.isLt
    refine step1.trans ((prefix_linear memo _ bound).trans ?_)
    have head : rejectRate ^ (Nat.find anyHit) =
        ∑ c : Counter, if c = c0 then rejectRate ^ c.val else 0 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), c0val]
    unfold scan seenSum
    rw [head, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases isHead : c = c0
    · subst isHead
      rw [if_pos rfl, if_neg (fun hh => absurd hh.1 (by rw [c0val]; exact Nat.lt_irrefl _)), add_zero,
        memo0]
      change rejectRate ^ c.val ≤
        rejectRate ^ c.val * (gateRate + (if hmsgAccept v0 = true then 1 else 0))
      rw [if_pos acc0]
      calc rejectRate ^ c.val = rejectRate ^ c.val * 1 := (mul_one _).symm
        _ ≤ rejectRate ^ c.val * (gateRate + 1) := mul_le_mul' le_rfl le_add_self
    · rw [if_neg isHead, zero_add]
      by_cases used : c.val < Nat.find anyHit ∧ memo c ≠ none
      · rw [if_pos used]
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp used.2
        rw [hv]
        change rejectRate ^ c.val * gateRate ≤
          rejectRate ^ c.val * (gateRate + (if hmsgAccept v = true then 1 else 0))
        exact mul_le_mul' le_rfl le_self_add
      · rw [if_neg used]
        exact zero_le
  · have never : ∀ a : Answers, ¬ conflict memo a := by
      rintro a ⟨k, firstK, seenK⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp seenK
      have good : hmsgAccept (overlay memo a k) = true := first_good firstK
      have : overlay memo a k = v := by unfold overlay; rw [hv]; rfl
      rw [this] at good
      exact anyHit ⟨k.val, k, rfl, v, hv, good⟩
    have zero : Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro a _
      exact never a
    rw [zero]
    exact zero_le

end ShrincsGolfCandidate.F5_2871.Selective
end
