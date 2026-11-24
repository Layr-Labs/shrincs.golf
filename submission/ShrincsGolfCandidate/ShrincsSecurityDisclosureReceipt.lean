import ShrincsGolfCandidate.ShrincsSecurityMeteredExposure

/-! Trusted-disclosure receipts follow from exact hits on their canonical
input paths. Works for an arbitrary proof state and every budget. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityExposure
open ShrincsSecurityMeteredExposure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

abbrev Answer := QueryImpl SplitSpec Id

def fixed {α : Type} (f : Answer) (p : OracleComp SplitSpec α) : α × Nat :=
  OracleComp.construct (fun x => (x,0)) (fun q _ k => let (x,n) := k (f q); (x,n+1)) p

/-- Only the deterministic path for the chosen labels must be canonical.
No restrictions are placed on alternate responses or adversarial probes. -/
def path {σ α : Type} (impl : QueryImpl Marked (StateT σ ProbComp)) (f : Answer) (s : σ)
    (p : OracleComp SplitSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ k => (impl (.inl (.inr q))).run s = pure (f q,s) ∧ k (f q)) p

theorem value {α : Type} (f : Answer) (p : OracleComp SplitSpec α) : (fixed f p).1 = evalWithAnswerFn f p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih => exact ih (f q)

private theorem raw_query {α : Type} (q : SplitSpec.Domain) (k : SplitSpec.Range q → OracleComp SplitSpec α) :
    raw ((liftM (SplitSpec.query q) : OracleComp SplitSpec _) >>= k) =
      ((liftM (Marked.query (.inl (.inr q))) : Program _) >>= fun v => raw (k v)) := by
  simp only [raw,world,liftM_bind,simulateQ_bind]
  rfl

theorem contracted {σ α : Type} (impl : QueryImpl Marked (StateT σ ProbComp)) (f : Answer)
    (p : OracleComp SplitSpec α) (s : σ) (b : Nat) (hits : path impl f s p) :
    meter impl (raw p) b s = pure (if (fixed f p).2 ≤ b then some ((fixed f p).1,b-(fixed f p).2) else none,s) := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a => simp [raw,world,fixed,meter]
  | query_bind q k ih =>
    change (impl (.inl (.inr q))).run s = pure (f q,s) ∧ path impl f s (k (f q)) at hits
    rw [raw_query]
    change (if 1≤b then (impl (.inl (.inr q))).run s >>= fun x => meter impl (raw (k x.1)) (b-1) x.2 else pure (none,s)) =
      pure (if (fixed f (k (f q))).2+1 ≤ b then some ((fixed f (k (f q))).1,b-((fixed f (k (f q))).2+1)) else none,s)
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_le_succ_iff,Nat.zero_le,if_true,hits.1,pure_bind,Nat.add_one_sub_one]
      rw [ih (f q) b hits.2]
      simp only [Nat.succ_sub_succ_eq_sub]

def source : (d : Disclosure) → OracleComp SplitSpec (HonestSpec.Range d)
  | .keygen => ShrincsPrivateSigning.keygen
  | .root => ShrincsPrivateSigning.root
  | .signature r d => ShrincsSecuritySignerDigest.afterDigest r d

def receipt (f : Answer) : Receipt := fun d => fixed f (source d)

theorem game {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp)) (f : Answer) (s : σ)
    (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (hits : ∀ d s, path impl f s (source d)) :
    (simulateQ impl (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (ShrincsSecurityDigestGame.game a) Q)).run s =
      (fun st => (st.1.map Prod.fst,st.2)) <$> exposed impl (receipt f) (ShrincsSecurityExposure.game a) Q s := by
  apply ShrincsSecurityMeteredExposure.game
  intro d b st
  cases d <;> exact contracted impl f _ st b (hits _ st)

end ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt
#print axioms ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt.game
