import ShrincsGolfCandidate.ShrincsSecurityTrustedFamilies
import ShrincsGolfCandidate.ShrincsSecurityExposureRelax
/-! Run the complete monitored game against a common fixed residual table,
contract actual honest phases, and dominate its cutoff by visible charges. -/
namespace ShrincsGolfCandidate.ShrincsSecurityFixedShadow
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling
open ShrincsSecurityDigestGame
open ShrincsSecurityReifiedTape (Shadow handler compile)
open ShrincsSecurityMarkedTransfer (observe setter)
open ShrincsSecurityTrustedFamilies (Only family)
open ShrincsSecurityShadowRead (read watch)
open ShrincsSecurityDisclosureReceipt (Answer source receipt)
open ShrincsSecurityExposureRelax (cheap Event)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option linter.constructorNameAsVariable false

abbrev State := Shadow × Bool
noncomputable def step (f : Answer) (q : Marked.Domain) (s : Shadow) : ProbComp (Marked.Range q × Shadow) :=
  simulateQ (ShrincsSecurityOracleExt.fixed f) ((handler q).run s)
noncomputable def monitored (f : Answer) (key : SecretKey) : QueryImpl Marked (StateT State ProbComp) := fun q st =>
  (fun x => (x.1,x.2,st.2 || setter key q)) <$> step f q st.1

theorem evaluate {α : Type} (f : Answer) (key : SecretKey) (p : Program α) (s : State) :
    simulateQ (ShrincsSecurityOracleExt.fixed f) (compile (observe key p s.2) s.1) =
      (fun x => ((x.1,x.2.2), x.2.1.flagged)) <$> (simulateQ (monitored f key) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe,compile,simulateQ_pure]
  | query_bind q k ih =>
    have he : observe key ((liftM (Marked.query q) : Program _) >>= k) s.2 =
        ((liftM (Marked.query q) : Program _) >>= fun v => observe key (k v) (s.2 || setter key q)) := rfl
    have expand {β : Type} (q' : Marked.Domain) (next : Marked.Range q' → Program β) (st : Shadow) :
        compile ((liftM (Marked.query q') : Program _) >>= next) st = ((handler q').run st >>= fun v => compile (next v.1) v.2) := by
      unfold compile; rw [simulateQ_query_bind,StateT.run_bind,map_bind]; rfl
    rw [he,expand,simulateQ_bind,simulateQ_query_bind,StateT.run_bind,map_bind]
    change (step f q s.1 >>= _) = (((fun x => (x.1,x.2,s.2 || setter key q)) <$> step f q s.1) >>= _)
    change (step f q s.1 >>= _) = (((fun x : Marked.Range q × Shadow => (x.1,x.2,s.2 || setter key q)) <$> step f q s.1) >>= fun z => (fun x => ((x.1,x.2.2),x.2.1.flagged)) <$> (simulateQ (monitored f key) (k z.1)).run z.2)
    rw [bind_map_left]; apply bind_congr; intro x; exact ih x.1 (x.2,s.2 || setter key q)

private theorem benign (key : SecretKey) (i : Input) (h : family i) : watch i=false ∧ setter key (.inl (.inr i))=false := by
  cases i with
  | inr x => cases x with
    | inl _ => exact ⟨rfl,rfl⟩
    | inr _ => cases h
  | inl q =>
    change ShrincsSecurityDomainRates.tag q=0 at h
    have no : ¬ ∃ i, ShrincsPrivateEncoding.request key i = q := by
      intro ex; obtain ⟨i,hi⟩ := ex
      have ht := ShrincsSecurityDomainRates.secret_tag key i; rw [hi,h] at ht; omega
    simp [watch,h,setter,flag,guessesKey,no]

theorem benign_step (f : Answer) (key : SecretKey) (i : Input) (st : State) (h : family i) :
    (monitored f key (.inl (.inr i))).run st = pure (f i,st) := by
  obtain ⟨unwatched,safe⟩ := benign key i h
  have read_eq : read i st.1.table = (query (spec:=SplitWorld) (.inr i) >>= fun v => pure (v,st.1.table)) := by simp [ShrincsSecurityShadowRead.read,unwatched]
  unfold monitored step; change (fun x => (x.1,x.2,st.2 || setter key (.inl (.inr i)))) <$> simulateQ _ (read i st.1.table >>= fun v => pure (v.1,{st.1 with table:=v.2})) = _
  simp only [read_eq,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,ShrincsSecurityOracleExt.fixed,pure_bind,safe,Bool.or_false,map_pure]

private theorem path_of_only {α : Type} (f : Answer) (key : SecretKey) (st : State) (p : OracleComp SplitSpec α) (h : Only family p) :
    ShrincsSecurityDisclosureReceipt.path (monitored f key) f st p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind i k ih => exact ⟨benign_step _ _ _ _ h.1,ih _ (h.2 _)⟩

def flagged (s : State) : Prop := s.2=true ∨ s.1.flagged=true

private theorem remains (f : Answer) (q : Marked.Domain) (st : Shadow) (hs : st.flagged=true) :
    ∀ x ∈ support (step f q st), x.2.flagged=true := by
  unfold step
  cases q with
  | inl w => cases w with
    | inl n =>
      change ∀ x ∈ support (simulateQ _ (query (spec:=SplitWorld) (.inl n) >>= fun v => pure (v,st))), _
      simp only [simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,mem_support_bind_iff,mem_support_pure_iff]
      rintro x ⟨v,hv,rfl⟩; exact hs
    | inr i =>
      change ∀ x ∈ support (simulateQ _ (read i st.table >>= fun v => pure (v.1,{st with table:=v.2}))), _
      simp only [simulateQ_bind,simulateQ_pure,mem_support_bind_iff,mem_support_pure_iff]; rintro x ⟨v,hv,rfl⟩; exact hs
  | inr pair =>
    obtain ⟨root,m⟩ := pair
    cases hc : st.table (.inr (.inr m)) with
    | some r =>
      simp only [handler,StateT.run,hc,simulateQ_bind,simulateQ_pure,mem_support_bind_iff,mem_support_pure_iff]; rintro x ⟨v,hv,rfl⟩; exact hs
    | none => cases ht : st.tape with
      | cons r rs => simp [handler,StateT.run,hc,ht,ShrincsSecurityReifiedTape.setRow,hs]
      | nil =>
        simp only [handler,StateT.run,hc,ht,simulateQ_bind,simulateQ_pure,mem_support_bind_iff,mem_support_pure_iff]
        rintro x ⟨v,hv,rfl⟩; simp [ShrincsSecurityReifiedTape.setRow,hs]

theorem sticky (f : Answer) (key : SecretKey) (q : Marked.Domain) (s : State) (hs : flagged s) :
    ∀ st ∈ support ((monitored f key q).run s), flagged st.2 := by
  intro st hx; change st ∈ support ((fun x => (x.1,x.2,s.2 || setter key q)) <$> step f q s.1) at hx
  rw [support_map] at hx; obtain ⟨x,he,rfl⟩ := hx
  cases hs with
  | inl h => exact Or.inl (by simp [h])
  | inr h => exact Or.inr (remains _ _ _ h x he)

def Win (r : (Option Bool × Bool) × Bool) := (r.1.1=some true ∨ r.1.2=true) ∨ r.2=true

/-- The original key/overwrite-marked exact cutoff is dominated by the
visible-cost exposure game on the same oracle, with no assumption on the table. -/
theorem exposed (f : Answer) (key : SecretKey) (s : State) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) :
    Pr[Win | simulateQ (ShrincsSecurityOracleExt.fixed f) (compile (observe key (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (game a) Q) s.2) s.1)] ≤
    Pr[Event flagged (fun x => x=true) | ShrincsSecurityMeteredExposure.exposed (monitored f key) (cheap (receipt f)) (ShrincsSecurityExposure.game a) Q s] := by
  rw [evaluate,ShrincsSecurityDisclosureReceipt.game _ f _ _ _ (fun d st => path_of_only f key st _ (ShrincsSecurityTrustedFamilies.source d))]
  simp only [probEvent_map,Function.comp_def]
  refine le_trans (le_of_eq ?_) (ShrincsSecurityExposureRelax.candidate _ flagged f _ _ _ (sticky f key) (fun x => x=true))
  apply probEvent_ext; rintro ⟨o,st⟩ _; cases o with
  | none => simp [Win,Event,flagged]
  | some x => obtain ⟨v,b⟩ := x; simp [Win,Event,flagged,or_assoc]

end ShrincsGolfCandidate.ShrincsSecurityFixedShadow
#print axioms ShrincsGolfCandidate.ShrincsSecurityFixedShadow.exposed
