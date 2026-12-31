import ShrincsGolfCandidate.S2795.RedDetStep
import ShrincsGolfCandidate.S2795.RedDetWin
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram signsAll eval_signsAll extend tableDraw)
open scoped ENNReal
attribute [local irreducible] signIdeal keygenIdeal verifyIdeal
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes95) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes95) idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)
def within (Q : Nat) (r : Bool × Nat) : ProbComp Bool := pure (decide (r.1 = true ∧ r.2 ≤ Q))
theorem within_prob (Q : Nat) (m : ProbComp (Bool × Nat)) : Pr[= true | m >>= within Q] = Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases hx : x.1 = true ∧ x.2 ≤ Q <;> simp [within, hx]
section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes95)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)
end
theorem exists_cover {ι : Type} [Finite ι] (f : ι → Finset Query) : ∃ D, ∀ i, f i ⊆ D := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.biUnion f, fun i => Finset.subset_biUnion_of_mem f (Finset.mem_univ i)⟩
noncomputable def gameAll (adv : Adversary Sizes95) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes95) idealProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)
theorem sim_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) : simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    exact (sim_hash h q _).trans (ih (h q))
end ShrincsGolfCandidate.S2795.Red
