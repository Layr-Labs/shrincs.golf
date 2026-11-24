import ShrincsGolfCandidate.ShrincsSecurityBlindHandler
/-! Track exactly the fresh residual requests in the selective-disclosure program. The local cache consumes repeated raw requests before they reach the probability monitor. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindFresh
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindRates
open ShrincsSecurityHashSites ShrincsSecurityBlindHandler ShrincsSecurityBlindPayload
open ShrincsSecurityCircuitLabels (Half)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

abbrev Cache := QueryCache HashSpec

def step {D : Type} (q : (Blind D).Domain) (k : (Blind D).Range q → Cache → Prop) (c : Cache) : Prop :=
  match q with
  | .inl (.inl (.inr r)) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
  | .inr (r,_) => c r = none ∧ ∀ y, k y (c.cacheQuery r y)
  | _ => ∀ y, k y c

def Tracks {D α : Type} (p : OracleComp (Blind D) α) (post : α → Cache → Prop) (c : Cache) : Prop :=
  OracleComp.construct post (fun q _ rest => step q rest) p c

theorem bind {D α β : Type} {p : OracleComp (Blind D) α} {k : α → OracleComp (Blind D) β}
    {post : β → Cache → Prop} {c : Cache} (h : Tracks p (fun y c' => Tracks (k y) post c') c) :
    Tracks (p >>= k) post c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => rw [pure_bind]; exact h
  | query_bind q next ih =>
    rw [bind_assoc]
    change step q (fun y c' => Tracks (next y) (fun z c'' => Tracks (k z) post c'') c') c at h
    change step q (fun y c' => Tracks (next y >>= k) post c') c
    cases q with
    | inr pair => exact ⟨h.1,fun y => ih y (h.2 y)⟩
    | inl w =>
      cases w with
      | inr a => cases a <;> exact fun y => ih y (h y)
      | inl a =>
        cases a with
        | inl n => exact fun y => ih y (h y)
        | inr raw => exact ⟨h.1,fun y => ih y (h.2 y)⟩

theorem mono {D α : Type} {p : OracleComp (Blind D) α} {c : Cache} {post post' : α → Cache → Prop}
    (h : Tracks p post c) (imp : ∀ z c', post z c' → post' z c') : Tracks p post' c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => exact imp _ _ h
  | query_bind q next ih =>
    change step q _ c at h ⊢
    cases q with
    | inr pair => exact ⟨h.1,fun y => ih y (h.2 y)⟩
    | inl w =>
      cases w with
      | inr a => cases a <;> exact fun y => ih y (h y)
      | inl a =>
        cases a with
        | inl n => exact fun y => ih y (h y)
        | inr raw => exact ⟨h.1,fun y => ih y (h.2 y)⟩

theorem reveal (u : Source) (st : State) :
    Tracks (disclose u st) (fun z c => z.2.cache = c) st.cache := fun _ => rfl

theorem residual (t : Option Site) (r : Query) (st : State) :
    Tracks (ShrincsSecurityBlindHandler.residual t r st) (fun z c => z.2.cache = c) st.cache := by
  cases h : st.cache r with
  | some y => simp only [ShrincsSecurityBlindHandler.residual,h]; rfl
  | none => cases t <;> simp only [ShrincsSecurityBlindHandler.residual,h] <;> exact ⟨h,fun y => rfl⟩

theorem request (hi : Half) (r : Query) (st : State) :
    Tracks (ShrincsSecurityBlindHandler.request hi r st) (fun z c => z.2.cache = c) st.cache := by
  cases h : frame r with
  | none => simpa only [ShrincsSecurityBlindHandler.request,h] using residual none r st
  | some pair =>
    obtain ⟨v,xs⟩ := pair
    simp only [ShrincsSecurityBlindHandler.request,h]
    cases hc : inspect (visible st) (inputs v) xs with
    | different => exact residual _ _ _
    | guess u x =>
      apply bind
      exact fun _ => residual (some v) r st
    | known =>
      apply bind
      exact mono (reveal _ _) fun ⟨y,s⟩ c hc => hc

end ShrincsGolfCandidate.ShrincsSecurityBlindFresh
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindFresh.request
