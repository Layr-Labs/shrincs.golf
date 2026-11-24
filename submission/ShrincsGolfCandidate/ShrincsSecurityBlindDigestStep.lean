import ShrincsGolfCandidate.ShrincsSecurityBlindDigestCache
import ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget

/-! The conditional probability that an exposed game step records its first covered digest. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindDigestStep
open ShrincsGolf OracleSpec OracleComp OracleComp.EvalDist
open ShrincsSecurityBlindCoverage (event)
open ShrincsSecurityBlindExposure (State Program raw row disclose handle)
open ShrincsSecurityBlindDigestCache (Valid)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindBilling (answer)
open ShrincsSecurityDigestCoverage (History covered digest_probability_le)
open ShrincsSecurityDigestUniform (parse)
open ShrincsSecurityCoverageTrace (perQuery)
open ShrincsSecurityDomainRates (tag)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecurityExposure (Exposed)
open ShrincsSecurityExposureBudget (probe)
open ShrincsSecurityBlindPayload (frame frame_sound)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

noncomputable def price (h : History) (q : Exposed.Domain) : ENNReal := (probe q).elim 0 (perQuery h)

theorem projected {α : Type} (g : Half) (p : Program α) (z : α) (hz : z∈support (simulateQ (answer g) p)) : z∈support p := by
  rw [←ShrincsSecurityBlindMarginal.meter_value g p 0,support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  exact ShrincsSecurityExposureBudget.projected g p 0 v hv

private theorem zero_event {α : Type} (g : Half) (h : History) (p : Program (α × State)) (hz : ∀ z∈support p, ¬event h z.2) : Pr[fun z => event h z.2 | simulateQ (answer g) p] = 0 := by
  rw [probEvent_eq_zero_iff]; intro z hq
  exact hz z (projected g p z hq)

private theorem unlogged (hi : Half) (q : Query) (s : State) (z) (hz : z∈support (raw hi false q s)) : z.2.freshDigests = s.freshDigests := by
  cases ho : (if watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,ho,mem_support_pure_iff] at hz; subst z; rfl
  | none => simp only [raw,ho,mem_support_bind_iff,mem_support_pure_iff] at hz; obtain ⟨⟨v,e⟩,_,rfl⟩ := hz; rfl

attribute [local irreducible] ShrincsSecurityDigestPrior.request ShrincsSecurityReifiedTape.setRow ShrincsSecurityBlindExposure.coins

private theorem row_same (hi : Half) (key : ShrincsSha2.Node × Message) (s : State) (z) (hz : z∈support (row hi key s)) : z.2.freshDigests=s.freshDigests := by
  cases hc : s.shadow.table (.inr (.inr key.2)) with
  | some r =>
    simp only [row,hc,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨v,e⟩,he,rfl⟩ := hz; exact unlogged hi _ s (v,e) he
  | none => cases ht : s.shadow.tape with
    | cons r rs => simp only [row,hc,ht,mem_support_pure_iff] at hz; subst z; rfl
    | nil => simp only [row,hc,ht,support_map] at hz; obtain ⟨_,_,rfl⟩ := hz; rfl

private theorem unframed (q : Query) (ht : tag q=3) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some vx => obtain ⟨v,xs⟩ := vx; rw [←frame_sound hf,ShrincsSecurityDomainRates.target_tag] at ht; contradiction

private theorem cons_event (h : History) (s : State) (clear : ¬event h s) (q : Query) (y : BitVec 256) :
    (∃ r d, (r,d)∈(q,y)::s.freshDigests ∧ covered h (parse d)) ↔ covered h (parse y) := by
  constructor
  · rintro ⟨r,d,hm,hd⟩; rcases List.mem_cons.mp hm with he | hm
    · have hy : d = y := congrArg Prod.snd he
      simpa only [hy] using hd
    · exact (clear ⟨r,d,hm,hd⟩).elim
  · intro hc; exact ⟨q,y,List.mem_cons_self,hc⟩

private theorem raw_rate (g hi : Half) (h : History) (q : Query) (s : State) (hv : Valid s) (clear : ¬event h s) :
    Pr[fun z => event h z.2 | simulateQ (answer g) (raw hi true q s)] ≤ perQuery h q := by
  classical
  by_cases ht : tag q=3
  · have hw : watch (.inl q)=true := by simp [watch,ht]
    cases hc : s.shadow.table (.inl q) with
    | some v =>
      simp only [raw,hw,if_true,hc,simulateQ_pure,probEvent_pure]
      rw [if_neg (show ¬event h {s with probes := q::s.probes} from clear)]; exact zero_le
    | none =>
      have empty := hv q hw hc
      simp only [raw,hw,if_true,hc,Bool.true_and,ShrincsSecurityBlindHandler.request,unframed q ht,
        ShrincsSecurityBlindHandler.residual,empty,bind_assoc,pure_bind,simulateQ_bind,simulateQ_pure,
        probEvent_bind_eq_expectedValue,probEvent_pure,perQuery,ht,if_true]
      refine le_trans ?_ (digest_probability_le h)
      rw [← expectedValue_ite_one]
      apply expectedValue_mono; intro y
      simp only [event,cons_event h s clear q y]
      exact le_rfl
  · have hw : watch (.inl q)=false := by simp [watch,ht]
    rw [zero_event g h (raw hi true q s)]; exact zero_le
    intro z hz
    simp only [raw,hw,Bool.false_eq_true,if_false,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨_,_⟩,_,rfl⟩ := hz
    exact clear

attribute [local irreducible] raw row disclose

theorem bound (g hi : Half) (key : SecretKey) (h : History) (q : Exposed.Domain) (s : State) (hv : Valid s) (clear : ¬ event h s) :
    Pr[fun z => event h z.2 | simulateQ (answer g) ((handle hi key q).run s)] ≤ price h q := by
  cases q with
  | inr d =>
    apply le_of_eq; apply zero_event; intro z hz
    change z∈support (disclose d s) at hz
    unfold disclose at hz
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz; obtain ⟨_,_,rfl⟩ := hz; exact clear
  | inl a => cases a with
    | inr k =>
      apply le_of_eq; apply zero_event; intro z hz
      change z∈support (row hi k s) at hz
      simpa only [event,row_same hi k s z hz] using clear
    | inl w => cases w with
      | inl n =>
        apply le_of_eq; apply zero_event; intro z hz
        change z∈support (ShrincsSecurityBlindExposure.coin n >>= fun y => pure (y,s)) at hz
        simp only [mem_support_bind_iff,mem_support_pure_iff] at hz; obtain ⟨_,_,rfl⟩ := hz; exact clear
      | inr i => cases i with
        | inl r => exact raw_rate g hi h r {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl r)} hv clear
        | inr _ =>
          apply le_of_eq; apply zero_event; intro z hz
          change z∈support (pure ((0 : BitVec 256),s) : Program _) at hz; rw [mem_support_pure_iff] at hz; subst z; exact clear

end ShrincsGolfCandidate.ShrincsSecurityBlindDigestStep
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindDigestStep.bound
