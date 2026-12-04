import ShrincsGolfCandidate.V3.Compact2941.Projection
namespace ShrincsGolfCandidate.V3.Compact2941.Table
open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal
open private gameHandlers from ShrincsGolfCandidate.V3.Compact2941.Table
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Only the final verifier may spend the reserve. Adaptive signing keeps its ordinary query order. -/
def Once {α : Type} (h : Hash) (reserve : Nat) (machine ideal : OracleComp World α) : Prop :=
  ∀ (u v : Nat), v ≤ u → ∀ (km ki : α × Nat → ProbComp Bool),
    (∀ x i j, j ≤ i+reserve → Pr[= true | km (x,i)] ≤ Pr[= true | ki (x,j)]) →
    Pr[= true | runFixed h machine u >>= km] ≤ Pr[= true | runFixed h ideal v >>= ki]

theorem once_of_dom {α} {h : Hash} {p q : OracleComp World α} (e : Dominates h p q) (K : Nat) :
    Once h K p q := by
  intro u v vu km ki back
  exact e u v vu km ki (fun x i j ji => back x i j (by omega))

theorem once_bind_last {α β} {h : Hash} {K : Nat} {p q : OracleComp World α}
    {f g : α → OracleComp World β} (pre : Dominates h p q) (post : ∀ a, Once h K (f a) (g a)) :
    Once h K (p >>= f) (q >>= g) := by
  intro u v vu km ki back
  simp only [runFixed_bind,bind_assoc]
  apply pre u v vu
  intro a i j ji
  exact post a i j ji km ki back

theorem once_then_pure {α β} {h : Hash} {K : Nat} {p q : OracleComp World α}
    (e : Once h K p q) (f : α → β) :
    Once h K (p >>= fun x => pure (f x)) (q >>= fun x => pure (f x)) := by
  intro u v vu km ki back
  simp only [runFixed_bind,bind_assoc]
  apply e u v vu
  intro x i j ji
  simpa only [runFixed_pure,pure_bind] using back (f x) i j ji

theorem raw_once {α} (h : Hash) (K : Nat) (p q : OracleComp HashSpec α)
    (out : evalWithAnswerFn h p = evalWithAnswerFn h q) (cost : calls h q ≤ calls h p+K) :
    Once h K (liftM p) (liftM q) := by
  intro u v vu km ki back
  simp only [runFixed_liftM,pure_bind,out]
  exact back _ _ _ (by omega)

def PrefixEntries {sz : Sizes} (h : Hash) (m g : Programs sz) : Prop :=
  ∀ p, p ≠ .verify → ∀ x : Input sz p, Dominates h (liftM (m p x)) (liftM (g p x))

theorem prefix_handler {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : PrefixEntries h machine ideal) (sk : SecretKey) (q : (World + SigningSpec sizes).Domain) :
    Dominates h ((gameHandlers machine sk q).run) ((gameHandlers ideal sk q).run) := by
  cases q with
  | inl q => exact refl_dom h _
  | inr msg =>
      change Dominates h ((signingOracle machine sk msg).run) ((signingOracle ideal sk msg).run)
      rw [signingOracle_run, signingOracle_run]
      exact bind_dom h (entry .sign (by decide) (sk, msg)) (fun _ => pure_dom h _)

theorem prefix_interaction {sizes : Sizes} {α : Type} (h : Hash) (machine ideal : Programs sizes)
    (entry : PrefixEntries h machine ideal) (sk : SecretKey)
    (a : OracleComp (World + SigningSpec sizes) α) :
    Dominates h ((simulateQ (gameHandlers machine sk) a).run)
      ((simulateQ (gameHandlers ideal sk) a).run) := by
  induction a using OracleComp.inductionOn with
  | pure x =>
      simp only [simulateQ_pure]
      exact pure_dom h _
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
      exact bind_dom h (prefix_handler h machine ideal entry sk q) (fun v => map_dom h _ (ih v.1))



theorem game_once {sz : Sizes} (h : Hash) (K : Nat) (m g : Programs sz)
    (pre : PrefixEntries h m g)
    (endGame : ∀ x : Input sz .verify, Once h K (liftM (m .verify x)) (liftM (g .verify x)))
    (adv : Adversary sz) : Once h K (game m adv) (game g adv) := by
  unfold game
  apply once_bind_last (refl_dom h _)
  intro sk
  apply once_bind_last (pre .keygen (by decide) sk)
  rintro (_ | pk)
  · exact once_of_dom (pure_dom h false) K
  · apply once_bind_last (prefix_interaction h m g pre sk (adv pk))
    rintro ⟨(_ | forgery), log⟩
    · exact once_of_dom (pure_dom h false) K
    · apply once_then_pure
      simp only [checkForgery,liftM_bind,liftM_pure]
      exact once_then_pure (endGame (forgery.message,pk,forgery.signature)) _

theorem once_budget {α} (h : Hash) (K : Nat) (p q : OracleComp World α)
    (hle : Once h K p q) (win : α → Prop) (Q : Nat) :
    Pr[fun r => win r.1 ∧ r.2 ≤ Q | runFixed h p 0] ≤
      Pr[fun r => win r.1 ∧ r.2 ≤ Q+K | runFixed h q 0] := by
  classical
  let done (T : Nat) : α × Nat → ProbComp Bool := fun r => pure (decide (win r.1 ∧ r.2 ≤ T))
  have cont (x : α) (i j : Nat) (ji : j ≤ i+K) :
      Pr[= true | done Q (x,i)] ≤ Pr[= true | done (Q+K) (x,j)] := by
    by_cases winx : win x ∧ i ≤ Q
    · have winy : win x ∧ j ≤ Q+K := ⟨winx.1,by omega⟩
      simp [done,winx,winy]
    · simp [done,winx]
  have z := hle 0 0 le_rfl (done Q) (done (Q+K)) cont
  have proj (T : Nat) (r : ProbComp (α × Nat)) :
      Pr[= true | r >>= done T] = Pr[fun z => win z.1 ∧ z.2 ≤ T | r] := by
    rw [probOutput_bind_eq_tsum,probEvent_eq_tsum_ite]
    apply tsum_congr;intro x
    by_cases hx : win x.1 ∧ x.2≤T <;> simp [done,hx]
  simpa only [proj] using z

theorem compare_once {sz} (K : Nat) (m g : Programs sz)
    (pre : ∀ h, PrefixEntries h m g)
    (post : ∀ h (x : Input sz .verify), Once h K (liftM (m .verify x)) (liftM (g .verify x)))
    (adv : Adversary sz) (Q : Nat) :
    Pr[fun z => z.1=true ∧ z.2≤Q | experiment m adv] ≤
    Pr[fun z => z.1=true ∧ z.2≤Q+K | experiment g adv] := by
  apply counted_event_le
  intro h
  exact once_budget h K _ _ (game_once h K m g (pre h) (post h) adv) (fun x => x=true) Q

end ShrincsGolfCandidate.V3.Compact2941.Table
