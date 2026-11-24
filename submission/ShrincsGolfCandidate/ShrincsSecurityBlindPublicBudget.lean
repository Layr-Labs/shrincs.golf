import ShrincsGolfCandidate.ShrincsSecurityExposureBudget
import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
/-! The actual selective-disclosure execution pays binding risk only at a public raw probe with the addressed hash tag. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure
open ShrincsSecurityBlindBilling (Bound allowance)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityExposureBudget (Trace Fees extend fee total)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000
set_option linter.constructorNameAsVariable false

private theorem map_cost {α β : Type} (f : α → β) {n : Nat} {p : Program α} (h : Bound p n) :
    Bound (p >>= fun z => pure (f z)) n := by
  rw [←map_eq_pure_bind]; exact (isQueryBound_map_iff ..).2 h

private theorem coins_cost {α : Type} (p : ProbComp α) : Bound (coins p) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [coins,simulateQ_pure]; trivial
  | query_bind n k ih =>
    simp only [coins,simulateQ_query_bind]; exact ⟨le_rfl,ih⟩

private theorem raw_cost (hi : Half) (l : Bool) (q : Query) (s : State) : Bound (raw hi l q s) (allowance q) := by
  cases ho : (if ShrincsSecurityShadowRead.watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,ho]; trivial
  | none => simp only [raw,ho]; exact map_cost _ (ShrincsSecurityBlindBilling.request_cost hi q s.engine)

attribute [local irreducible] raw ShrincsSecurityDigestPrior.request ShrincsSecurityReifiedTape.setRow coins

private theorem row_cost (hi : Half) (key : ShrincsSha2.Node × Message) (s : State) : Bound (row hi key s) 0 := by
  cases hc : s.shadow.table (.inr (.inr key.2)) with
  | some r =>
    simp only [row,hc]
    have h := raw_cost hi false (ShrincsSecurityDigestPrior.request key.1 key.2 r) s
    rw [allowance,ShrincsSecurityDomainRates.digest_tag] at h
    exact map_cost _ h
  | none => cases ht : s.shadow.tape with
    | cons v vs => simp only [row,hc,ht]; trivial
    | nil => simp only [row,hc,ht]; exact (isQueryBound_map_iff ..).2 (coins_cost _)

theorem fees (hi : Half) (key : SecretKey) : Fees (handle hi key) := by
  constructor
  intro q s
  cases q with
  | inr d => exact map_cost _ (ShrincsSecurityReadProgram.cost _ _ 0)
  | inl w =>
    cases w with
    | inr k => exact row_cost _ _ _
    | inl a =>
      cases a with
      | inl n => exact ⟨le_rfl,fun _ => trivial⟩
      | inr a =>
        cases a with
        | inl r => exact raw_cost hi true r _
        | inr _ => exact trivial

private theorem raw_trace (hi : Half) (l : Bool) (q : Query) (s : State) :
    ∀ z ∈ support (raw hi l q s), z.2.probes = if l then q::s.probes else s.probes := by
  cases ho : (if ShrincsSecurityShadowRead.watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,ho,mem_support_pure_iff,forall_eq]
  | none =>
    simp only [raw,ho]; intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨⟨v,s'⟩,_,h⟩ := hz
    rw [mem_support_pure_iff] at h; subst z; rfl

private theorem row_trace (hi : Half) (key : ShrincsSha2.Node × Message) (s : State) :
    ∀ z ∈ support (row hi key s), z.2.probes = s.probes := by
  cases hc : s.shadow.table (.inr (.inr key.2)) with
  | some r =>
    simp only [row,hc]; intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨⟨v,s'⟩,hv,h⟩ := hz
    rw [mem_support_pure_iff] at h; subst z
    exact raw_trace hi false _ s (v,s') hv
  | none => cases ht : s.shadow.tape with
    | cons v vs => simp only [row,hc,ht,mem_support_pure_iff,forall_eq]
    | nil =>
      simp only [row,hc,ht]; intro z hz
      rw [support_map] at hz
      obtain ⟨r,_,rfl⟩ := hz; rfl

theorem trace (hi : Half) (key : SecretKey) : Trace (handle hi key) State.probes := by
  constructor
  intro q s z hz
  cases q with
  | inr d =>
    change z ∈ support (disclose d s) at hz
    rw [disclose,mem_support_bind_iff] at hz
    obtain ⟨v,_,h⟩ := hz
    rw [mem_support_pure_iff] at h; subst z; rfl
  | inl w =>
    cases w with
    | inr k => exact row_trace hi k s z hz
    | inl a =>
      cases a with
      | inl n =>
        change z ∈ support (coin n >>= fun y => pure (y,s)) at hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨y,_,h⟩ := hz; rw [mem_support_pure_iff] at h; subst z; rfl
      | inr a =>
        cases a with
        | inr _ =>
          change z ∈ support (pure ((0 : BitVec 256),s) : Program _) at hz
          rw [mem_support_pure_iff] at hz; subst z; rfl
        | inl r => exact raw_trace hi true r {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl r)} z hz

theorem reserved (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (b : Nat)
    (hb : 0 < b) (t : List ShrincsSecurityLifetimeTape.Row) :
    ∀ z ∈ support (run hi key (ShrincsSecurityExposure.game a) b (initial t)), z.2.probes.length < b :=
  ShrincsSecurityExposureBudget.reserved (handle hi key) State.probes (trace hi key) a b hb (initial t) rfl

theorem counted (hi g : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (b : Nat)
    (t : List ShrincsSecurityLifetimeTape.Row) :
    ∀ z ∈ support (ShrincsSecurityBlindRates.billed g (run hi key (ShrincsSecurityExposure.game a) b (initial t))),
      z.2 ≤ total z.1.2.probes := by
  have he := ShrincsSecurityExposureBudget.charged (handle hi key) State.probes (trace hi key) (fees hi key) g
    (ShrincsQueryCutoff.cut charge (ShrincsSecurityExposure.game a) b) 0 (initial t)
  rw [ShrincsSecurityBlindBilling.counted] at he
  intro z hz
  have h := he (z.1,0+z.2) (by rw [support_map]; exact ⟨z,hz,rfl⟩)
  simpa [total,initial] using h

end ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget.counted
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget.reserved
