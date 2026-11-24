import ShrincsGolfCandidate.ShrincsSecurityBlindFresh
/-! Count hidden-input and fresh-output tests along one blind run. Each raw request contributes at most its own addressed binding allowance. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindBilling
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindRates ShrincsSecurityBlindHandler
open ShrincsSecurityHiddenInputs (observe)
open ShrincsSecurityHashSites ShrincsSecurityBlindPayload
open ShrincsSecurityCircuitLabels (Half)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def units {D : Type} : (Blind D).Domain → Nat
  | .inl (.inr (.inr _)) | .inr _ => 1
  | _ => 0

def answer {D : Type} (g : D → BitVec 128) : QueryImpl (Blind D) ProbComp
  | .inl (.inl w) => observe w
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => $ᵗ BitVec 256

def meter {D : Type} (g : D → BitVec 128) : QueryImpl (Blind D) (StateT Nat ProbComp) :=
  fun q n => (fun y => (y,n+units q)) <$> answer g q

theorem counted {D α : Type} (g : D → BitVec 128) (p : OracleComp (Blind D) α) (n : Nat) :
    (simulateQ (meter g) p).run n = (fun z => (z.1,n+z.2)) <$> billed g p := by
  induction p using OracleComp.inductionOn generalizing n with
  | pure a => simp [billed]
  | query_bind q k ih =>
    rw [OracleComp.run_simulateQ_query_bind]
    simp only [meter,StateT.run,bind_map_left]
    cases q with
    | inr pair =>
      change (($ᵗ BitVec 256) >>= fun y => (simulateQ (meter g) (k y)).run (n+1)) = _
      simp only [billed,construct_query_bind,map_bind,Functor.map_map,ih]
      apply bind_congr; intro y
      apply congrArg (fun f => f <$> billed g (k y))
      funext z; simp [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | inl w =>
      cases w with
      | inl q =>
        change (observe q >>= fun y => (simulateQ (meter g) (k y)).run (n+0)) = _
        simp only [Nat.add_zero,billed,construct_query_bind,map_bind,ih]
      | inr a =>
        cases a with
        | inl d =>
          change ((pure (g d) : ProbComp _) >>= fun y => (simulateQ (meter g) (k y)).run (n+0)) =
            (fun z => (z.1,n+z.2)) <$> billed g (k (g d))
          rw [pure_bind,Nat.add_zero]; exact ih (g d) n
        | inr pair =>
          change (pure () >>= fun y => (simulateQ (meter g) (k y)).run (n+1)) = _
          simp only [pure_bind,billed,construct_query_bind,Functor.map_map,ih]
          apply congrArg (fun f => f <$> billed g (k ()))
          funext z; simp [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def Bound {D α : Type} (p : OracleComp (Blind D) α) (n : Nat) : Prop :=
  IsQueryBound p n (fun q b => units q ≤ b) (fun q b => b-units q)

def allowance (q : Query) : Nat := if ShrincsSecurityDomainRates.tag q = 0 then 2 else 0

theorem allowance_rate (q : Query) : (allowance q : ENNReal) * risk = ShrincsSecurityDomainRates.bindingRate q := by
  unfold allowance ShrincsSecurityDomainRates.bindingRate
  split <;> simp [risk]

theorem disclose_cost (u : Source) (st : State) (n : Nat) : Bound (disclose u st) n := ⟨Nat.zero_le _,fun _ => trivial⟩

private theorem residual_cost (q : Query) (st : State) (v : Option Site) (n : Nat)
    (h : v.isSome.toNat ≤ n) : Bound (ShrincsSecurityBlindHandler.residual v q st) n := by
  cases hc : st.cache q with
  | some y => simp only [ShrincsSecurityBlindHandler.residual,hc]; exact trivial
  | none =>
    cases v with
    | none => simp only [ShrincsSecurityBlindHandler.residual,hc]; exact ⟨Nat.zero_le _,fun _ => trivial⟩
    | some v => simp only [ShrincsSecurityBlindHandler.residual,hc]; exact ⟨h,fun _ => trivial⟩

theorem request_cost (hi : Half) (q : Query) (st : State) : Bound (request hi q st) (allowance q) := by
  cases hf : frame q with
  | none => simpa only [request,hf] using residual_cost q st none (allowance q) (Nat.zero_le _)
  | some pair =>
    obtain ⟨v,xs⟩ := pair
    have hn : allowance q = 2 := by rw [allowance,←frame_sound hf,ShrincsSecurityDomainRates.target_tag]; rfl
    simp only [request,hf,hn]
    cases he : inspect (visible st) (inputs v) xs with
    | different => exact residual_cost q st (some v) 2 (by decide : 1 ≤ 2)
    | guess u x => exact ⟨(by decide : 1 ≤ 2),fun _ => residual_cost q st (some v) 1 le_rfl⟩
    | known =>
      simp only [disclose,bind_assoc,pure_bind]; exact ⟨Nat.zero_le _,fun _ => trivial⟩

theorem spent {D α : Type} (g : D → BitVec 128) (p : OracleComp (Blind D) α) (b n : Nat) (h : Bound p b) :
    ∀ z ∈ support ((simulateQ (meter g) p).run n), z.2 ≤ n+b := by
  induction p using OracleComp.inductionOn generalizing b n with
  | pure a => simp
  | query_bind q k ih =>
    change units q ≤ b ∧ ∀ y, Bound (k y) (b-units q) at h
    rw [OracleComp.run_simulateQ_query_bind]
    simp only [meter,StateT.run,bind_map_left]
    intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨y,_,ht⟩ := hz
    have he := ih y (b-units q) (n+units q) (h.2 y) z ht
    omega

end ShrincsGolfCandidate.ShrincsSecurityBlindBilling
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindBilling.request_cost
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindBilling.counted
