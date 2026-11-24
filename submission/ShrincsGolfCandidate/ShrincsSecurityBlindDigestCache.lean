import ShrincsGolfCandidate.ShrincsSecurityBlindCoverage

/-! At every watched public coordinate the shadow records all answered residual requests. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindDigestCache
open ShrincsGolf OracleSpec OracleComp
open ShrincsSecurityBlindExposure (State RawState raw row disclose handle)
open ShrincsSecurityBlindPayload (frame inspect)
open ShrincsSecurityHashSites (Site inputs)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityShadowRead (watch)
open ShrincsSecurityLifetimeTape (Row install)
open ShrincsSecurityExposure (Exposed)
open ShrincsSecurityBlindHandler (residual request)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 13000
set_option linter.constructorNameAsVariable false

def Valid (s : State) : Prop := ∀ q, watch (.inl q)=true → s.shadow.table (.inl q)=none → s.engine.cache q=none

theorem initial (t : List Row) : Valid (ShrincsSecurityBlindExposure.initial t) := fun _ _ _ => rfl

private theorem residual_else (v : Option Site) (q w : Query) (ne : w≠q) (s : RawState) (z) (hz : z∈support (residual v q s)) : z.2.cache w = s.cache w := by
  cases hc : s.cache q with
  | some y => simp [ShrincsSecurityBlindHandler.residual,hc] at hz; subst z; rfl
  | none =>
    cases v <;> simp only [ShrincsSecurityBlindHandler.residual,hc,mem_support_bind_iff,mem_support_pure_iff] at hz <;>
      obtain ⟨_,_,rfl⟩ := hz <;> exact QueryCache.cacheQuery_of_ne _ _ ne

private theorem request_else (hi : Half) (q w : Query) (ne : w≠q) (s : RawState) (z) (hz : z∈support (request hi q s)) : z.2.cache w = s.cache w := by
  cases hf : frame q with
  | none => exact residual_else none q w ne s z (by simpa only [request,hf] using hz)
  | some vx =>
    obtain ⟨v,xs⟩ := vx
    simp only [request,hf] at hz
    cases h : inspect (ShrincsSecurityBlindHandler.visible s) (inputs v) xs with
    | different => exact residual_else _ q w ne s z (by simpa only [h] using hz)
    | guess u x =>
      simp only [h,mem_support_bind_iff] at hz
      obtain ⟨_,_,hy⟩ := hz
      exact residual_else _ q w ne s z hy
    | known =>
      simp only [h,ShrincsSecurityBlindHandler.disclose,bind_assoc,pure_bind,mem_support_bind_iff,mem_support_pure_iff] at hz
      obtain ⟨_,_,rfl⟩ := hz; rfl

theorem raw_valid (hi : Half) (l : Bool) (q : Query) (s : State) (hv : Valid s) (z) (hz : z∈support (raw hi l q s)) : Valid z.2 := by
  cases hw : watch (.inl q) with
  | false =>
    simp only [raw,hw,Bool.false_eq_true,if_false,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨y,e⟩,he,rfl⟩ := hz
    intro w hww hc
    have ne : w≠q := by rintro rfl; simp [hw] at hww
    exact (request_else hi q w ne s.engine (y,e) he).trans (hv w hww hc)
  | true =>
    cases hc : s.shadow.table (.inl q) with
    | some y => simp only [raw,hw,if_true,hc,mem_support_pure_iff] at hz; subst z; exact hv
    | none =>
      simp only [raw,hw,if_true,hc,mem_support_bind_iff,mem_support_pure_iff] at hz
      obtain ⟨⟨y,e⟩,he,rfl⟩ := hz
      intro w hww hclear
      change (s.shadow.table.cacheQuery (.inl q) y) (.inl w) = none at hclear
      by_cases eq : w=q
      · subst w; simp at hclear
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simp [eq])] at hclear
        exact (request_else hi q w eq s.engine (y,e) he).trans (hv w hww hclear)

private theorem installed (s : State) (hv : Valid s) (key : ShrincsSha2.Node × Message) (v : Row) (rest : List Row) :
    Valid {s with shadow:=ShrincsSecurityReifiedTape.setRow s.shadow key v rest,signed:=(key,v)::s.signed} := by
  intro q hw hc
  change install s.shadow.table key v (.inl q) = none at hc
  by_cases he : q = ShrincsSecurityDigestPrior.request key.1 key.2 v.1
  · subst q; simp [install] at hc
  · rw [install,QueryCache.cacheQuery_of_ne _ _ (by simp [he]),QueryCache.cacheQuery_of_ne _ _ (by simp)] at hc
    exact hv q hw hc

attribute [local irreducible] raw ShrincsSecurityDigestPrior.request ShrincsSecurityReifiedTape.setRow ShrincsSecurityBlindExposure.coins

private theorem row_valid (hi : Half) (key : ShrincsSha2.Node × Message) (s : State) (hv : Valid s) (z) (hz : z∈support (row hi key s)) : Valid z.2 := by
  cases hc : s.shadow.table (.inr (.inr key.2)) with
  | some r =>
    simp only [row,hc,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨y,e⟩,he,rfl⟩ := hz
    exact raw_valid hi false _ s hv (y,e) he
  | none => cases ht : s.shadow.tape with
    | cons r rs => simp only [row,hc,ht,mem_support_pure_iff] at hz; subst z; exact installed s hv key r rs
    | nil => simp only [row,hc,ht,support_map] at hz; obtain ⟨r,_,rfl⟩ := hz; exact installed s hv key r []

private theorem read_cache {α : Type} (p : ShrincsSecurityReadProgram.LabelProgram α) (s : RawState) (z) (hz : z∈support (ShrincsSecurityReadProgram.run p s)) : z.2.cache = s.cache := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [ShrincsSecurityReadProgram.run] at hz; subst z; rfl
  | query_bind u k ih =>
    unfold ShrincsSecurityReadProgram.run at hz
    rw [run_simulateQ_query_bind] at hz
    simp only [ShrincsSecurityReadProgram.reader,StateT.run,bind_assoc,pure_bind,mem_support_bind_iff] at hz
    obtain ⟨y,_,hy⟩ := hz
    exact ih (ShrincsBytes.unpack y) (ShrincsSecurityReadProgram.put s u y) hy

theorem handle_valid (hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) (hv : Valid s) (z) (hz : z∈support ((handle hi key q).run s)) : Valid z.2 := by
  cases q with
  | inr d =>
    change z∈support (disclose d s) at hz
    simp only [disclose,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨y,e⟩,he,rfl⟩ := hz
    intro w hw hc
    change e.cache w = none
    rw [read_cache _ s.engine (y,e) he]; exact hv w hw hc
  | inl a => cases a with
    | inr k => exact row_valid hi k s hv z hz
    | inl w => cases w with
      | inl n => change z∈support (ShrincsSecurityBlindExposure.coin n >>= fun y => pure (y,s)) at hz; simp only [mem_support_bind_iff,mem_support_pure_iff] at hz; obtain ⟨_,_,rfl⟩ := hz; exact hv
      | inr i => cases i with
        | inl r => exact raw_valid hi true r {s with keyHit:=s.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl r)} hv z hz
        | inr _ => change z∈support (pure ((0 : BitVec 256),s) : ShrincsSecurityBlindExposure.Program _) at hz; rw [mem_support_pure_iff] at hz; subst z; exact hv

end ShrincsGolfCandidate.ShrincsSecurityBlindDigestCache
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindDigestCache.handle_valid
