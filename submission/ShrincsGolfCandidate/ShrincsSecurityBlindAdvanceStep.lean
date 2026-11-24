import ShrincsGolfCandidate.ShrincsSecurityBlindTape
import ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget
import ShrincsGolfCandidate.ShrincsSecurityDigestCharges
/-! On a first signing request, debit precisely the prior public Hmsg
coordinates for this message. Repeated signing and disclosures preserve it. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindAdvanceStep
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindExposure (State Program raw row marked handle disclose)
open ShrincsSecurityBlindTape (call)
open ShrincsSecurityBlindBilling (answer)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityExposure (Exposed)
open ShrincsSecurityDigestLedger (Ledger Covers settle)
open ShrincsSecurityDigestPrior (request priorCount prior_history)
open ShrincsSecurityDomainRates (advanceRate tag)
open ShrincsSecurityDigestCharges (ε)
open ShrincsPrivateCoupling (Cache)
open ShrincsSecurityLifetimeTape (Row draw)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

noncomputable def next (q : Exposed.Domain) (l : Ledger) := match q with | .inl w => ShrincsSecurityDigestCharges.next w l | .inr _ => l
noncomputable def paid (q : Exposed.Domain) : ENNReal := (ShrincsSecurityExposureBudget.probe q).elim 0 advanceRate
noncomputable def pending (l : Ledger) : ENNReal := (l.length : ENNReal)*ε
noncomputable def risk (q : Exposed.Domain) (l : Ledger) : ENNReal := match q with | .inl (.inr k) => (priorCount k.1 k.2 l:ENNReal)*ε | _ => 0

theorem credit (q : Exposed.Domain) (l : Ledger) : risk q l + pending (next q l) ≤ paid q + pending l := by
  cases q with
  | inr d => simp [risk,paid,ShrincsSecurityExposureBudget.probe,next]
  | inl w => cases w with
    | inr k => rcases k with ⟨root,m⟩; simp only [risk,pending,next,ShrincsSecurityDigestCharges.next,paid,ShrincsSecurityExposureBudget.probe,Option.elim_none,zero_add,←add_mul,←Nat.cast_add]; rw [Nat.add_comm,ShrincsSecurityDigestLedger.balance]
    | inl a => cases a with
      | inl _ => simp [risk,next,paid,ShrincsSecurityDigestCharges.next,ShrincsSecurityExposureBudget.probe]
      | inr i => cases i with
        | inr _ => simp [risk,next,paid,ShrincsSecurityDigestCharges.next,ShrincsSecurityExposureBudget.probe]
        | inl q => by_cases ht : tag q=3 <;> simp [risk,next,paid,pending,ShrincsSecurityDigestCharges.next,ShrincsSecurityExposureBudget.probe,ht,advanceRate,add_mul,add_comm]

theorem support_call (g hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) {z : Exposed.Range q × State} (hz : z ∈ support (call g hi key q s)) : z ∈ support ((handle hi key q).run s) := by
  change z ∈ support (simulateQ (answer g) _) at hz
  rw [←ShrincsSecurityBlindMarginal.meter_value g _ 0,support_map] at hz
  obtain ⟨x,h,rfl⟩ := hz; exact ShrincsSecurityExposureBudget.projected g _ 0 x h

private theorem cache_old (c : Cache) (i : ShrincsPrivateEncoding.Input) (v : BitVec 256) (h : c i=some v) : c.cacheQuery i v=c := by
  funext j; by_cases eq : j=i
  · subst j; rw [QueryCache.cacheQuery_self,h]
  · exact QueryCache.cacheQuery_of_ne _ _ eq

private theorem raw_shadow (hi : Half) (logged : Bool) (q : Query) (s : State) : ∀ z ∈ support (raw hi logged q s),z.2.shadow.tape=s.shadow.tape ∧ z.2.shadow.flagged=s.shadow.flagged ∧ z.2.shadow.table=(if tag q=3 then s.shadow.table.cacheQuery (.inl q) z.1 else s.shadow.table) := by
  by_cases ht : tag q=3
  · have wt : ShrincsSecurityShadowRead.watch (.inl q)=true := by simp [ShrincsSecurityShadowRead.watch,ht]
    cases hc : s.shadow.table (.inl q) with
    | some v => simp [raw,wt,hc,ht,cache_old _ _ _ hc]
    | none => simp only [raw,wt,hc,if_true,ht,mem_support_bind_iff,mem_support_pure_iff]; rintro _ ⟨z,_,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · have wt : ShrincsSecurityShadowRead.watch (.inl q)=false := by simp [ShrincsSecurityShadowRead.watch,ht]
    simp only [raw,wt,Bool.false_eq_true,if_false,ht,mem_support_bind_iff,mem_support_pure_iff]; rintro _ ⟨z,_,rfl⟩; exact ⟨rfl,rfl,rfl⟩

def Invariant (s : State) (l : Ledger) := s.shadow.tape=[] ∧ Covers s.shadow.table l
noncomputable def hit (s : State) (q : Exposed.Domain) (v : Exposed.Range q) : Bool := match q with
  | .inl (.inr pair) => ShrincsSecurityDigestCoupled.mismatch s.shadow.table (.inr pair) v
  | _ => false

attribute [local irreducible] request raw

theorem keeps (hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) (l : Ledger) (inv : Invariant s l) :
    ∀ z ∈ support ((handle hi key q).run s), Invariant z.2 (next q l) ∧ z.2.shadow.flagged=(s.shadow.flagged || hit s q z.1) := by
  obtain ⟨ht,cover⟩ := inv; intro z hz
  cases q with
  | inr d =>
    change z ∈ support (disclose d s) at hz; rw [disclose,mem_support_bind_iff] at hz; obtain ⟨x,_,h⟩ := hz; rw [mem_support_pure_iff] at h; subst z; exact ⟨⟨ht,cover⟩,(Bool.or_false _).symm⟩
  | inl w => cases w with
    | inl w => cases w with
      | inl n =>
        change z ∈ support (ShrincsSecurityBlindExposure.coin n >>= fun v => pure (v,s)) at hz; rw [mem_support_bind_iff] at hz; obtain ⟨v,_,h⟩ := hz; rw [mem_support_pure_iff] at h; subst z; exact ⟨⟨ht,cover⟩,(Bool.or_false _).symm⟩
      | inr i => cases i with
        | inr op => change z ∈ support (pure ((0 : BitVec 256),s) : Program _) at hz; rw [mem_support_pure_iff] at hz; subst z; exact ⟨⟨ht,cover⟩,(Bool.or_false _).symm⟩
        | inl q =>
          obtain ⟨t,f,c⟩ := raw_shadow hi true q _ z hz
          refine ⟨⟨t.trans ht,?_⟩,f.trans (Bool.or_false _).symm⟩
          change z.2.shadow.table=(if tag q=3 then s.shadow.table.cacheQuery (.inl q) z.1 else s.shadow.table) at c
          rw [c]; by_cases h : tag q=3
          · simpa only [next,ShrincsSecurityDigestCharges.next,ShrincsSecurityDigestLedger.record,h,if_true] using ShrincsSecurityDigestLedger.put cover (.inl q) z.1
          · simpa only [next,ShrincsSecurityDigestCharges.next,h,if_false] using cover
    | inr pair =>
      change z ∈ support (row hi pair s) at hz; rcases pair with ⟨rt,m⟩
      cases hm : s.shadow.table (.inr (.inr m)) with
      | some r =>
        simp only [row,hm,mem_support_bind_iff,mem_support_pure_iff] at hz; obtain ⟨x,hx,rfl⟩ := hz
        obtain ⟨t,f,c⟩ := raw_shadow hi false (request rt m r) s x hx
        rw [if_pos (ShrincsSecurityDomainRates.digest_tag rt m r)] at c
        refine ⟨⟨t.trans ht,?_⟩,?_⟩
        · change Covers x.2.shadow.table (settle rt m l); rw [c]
          simpa only [cache_old _ _ _ hm] using ShrincsSecurityDigestLedger.install cover rt m r x.1
        · simpa only [hit,ShrincsSecurityDigestCoupled.mismatch,hm,Option.isNone_some,Bool.false_and,Bool.or_false] using f
      | none =>
        simp only [row,hm,ht,support_map] at hz; obtain ⟨v,_,rfl⟩ := hz
        exact ⟨⟨rfl,ShrincsSecurityDigestLedger.install cover rt m v.1 v.2⟩,rfl⟩

theorem loss (g hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) (l : Ledger) (inv : Invariant s l) :
    Pr[fun z => hit s q z.1=true | call g hi key q s] ≤ risk q l := by
  cases q with
  | inr d => simp [hit,risk]
  | inl w => cases w with
    | inl w => cases w with
      | inl n => simp [hit,risk]
      | inr i => cases i <;> simp [hit,risk]
    | inr pair =>
      rcases pair with ⟨rt,m⟩; rcases inv with ⟨ht,cover⟩
      cases hm : s.shadow.table (.inr (.inr m)) with
      | some r => simp [hit,ShrincsSecurityDigestCoupled.mismatch,hm]
      | none =>
        change Pr[fun z : Row × State => hit s (.inl (.inr (rt,m))) z.1=true | simulateQ (answer g) (row hi (rt,m) s)] ≤ _
        simp only [row,hm,ht,simulateQ_map,ShrincsSecurityBlindTape.coins,probEvent_map,Function.comp_def,hit,ShrincsSecurityDigestCoupled.mismatch,Option.isNone_none,Bool.true_and]
        apply le_trans _ (prior_history rt m l)
        unfold draw; rw [probEvent_bind_eq_tsum,probEvent_eq_tsum_ite]; apply ENNReal.tsum_le_tsum; intro r
        by_cases h : request rt m r ∈ l
        · rw [if_pos h]; exact mul_le_of_le_one_right zero_le probEvent_le_one
        · have hc : s.shadow.table (.inl (request rt m r))=none := by by_contra ne; exact h (cover rt m r hm ne)
          simp [hc,h]

end ShrincsGolfCandidate.ShrincsSecurityBlindAdvanceStep
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindAdvanceStep.keeps
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindAdvanceStep.loss
