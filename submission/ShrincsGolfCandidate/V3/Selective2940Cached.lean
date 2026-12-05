import ShrincsGolfCandidate.V3.Selective2940Rows

namespace ShrincsGolfCandidate.V3.Selective2940
open ShrincsGolf Requests BgsCode
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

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

end ShrincsGolfCandidate.V3.Selective2940
#print axioms ShrincsGolfCandidate.V3.Selective2940.conditional_count
#print axioms ShrincsGolfCandidate.V3.Selective2940.bad_requires_prior_accept
