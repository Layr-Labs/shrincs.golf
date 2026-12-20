-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedDetStep
import ShrincsGolfCandidate.S2795.RedDetWin

/-!
# Lemma 10: from the real game to the detached game (`RedDetMain.lean`)

`game_le`: for fixed secrets and a fixed hash outside the planted places, and if the signer signs every message, the real forger wins at most as
often as the detached one. `real_le_det`: the average. Losses: the factor `BIAS`, and the chance `ε` that one random oracle leaves some message
without a signature (lemma 9, `SignerCap`).
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram signsAll eval_signsAll extend tableDraw)
open scoped ENNReal

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal

/-! ### Fixed secrets, fixed hash -/

/-- The real game after the forger. -/
def gameEnd (pk : PublicKey) (x : Option (Forgery Sizes95) × Log) : OracleComp World Bool :=
  match x.1 with
  | none => pure false
  | some f => liftM (checkForgery (sizes := Sizes95) idealProgram pk x.2 f) >>= fun b => pure (decide x.2.WithinLifetime && b)

def within (Q : Nat) (r : Bool × Nat) : ProbComp Bool := pure (decide (r.1 = true ∧ r.2 ≤ Q))

theorem within_prob (Q : Nat) (m : ProbComp (Bool × Nat)) : Pr[= true | m >>= within Q] = Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases hx : x.1 = true ∧ x.2 ≤ Q <;> simp [within, hx]

/-- What the real game does after the forger, in closed form. -/
theorem end_eq (h : Hash) (pk : PublicKey) (Q : Nat) (f : Forgery Sizes95) (log : Log) (u : Nat) :
    runFixed h (gameEnd pk (some f, log)) u >>= within Q = pure (decide ((log.length ≤ LIFETIME ∧ evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = true ∧
      ¬ log.Contains f.message f.signature) ∧ u + calls h (verifyIdeal pk f.message f.signature) ≤ Q)) := by
  have e1 : evalWithAnswerFn h (checkForgery (sizes := Sizes95) idealProgram pk log f) =
      (evalWithAnswerFn h (verifyIdeal pk f.message f.signature) && decide (¬ log.Contains f.message f.signature)) := by
    change evalWithAnswerFn h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_pure]
    cases evalWithAnswerFn h (verifyIdeal pk f.message f.signature) <;> rfl
  have e2 : calls h (checkForgery (sizes := Sizes95) idealProgram pk log f) = calls h (verifyIdeal pk f.message f.signature) := by
    change calls h (((fun ok => if ok then some () else none) <$> verifyIdeal pk f.message f.signature : OracleComp HashSpec (Option Unit)) >>=
      fun o : Option Unit => pure (o.isSome && decide (¬ log.Contains f.message f.signature))) = _
    rw [calls_bind, calls_map]; rfl
  unfold gameEnd
  dsimp only
  rw [runFixed_bind, runFixed_liftM, e1, e2]
  generalize evalWithAnswerFn h (verifyIdeal pk f.message f.signature) = b
  generalize u + calls h (verifyIdeal pk f.message f.signature) = n
  refine (congrArg (· >>= within Q) (pure_bind _ _)).trans ((pure_bind _ _).trans ?_)
  unfold within
  congr 1
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) {base : Hash}
include hpa

/-- The detached game after the forger. -/
noncomputable def detEnd (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash) (pk : PublicKey) : DetOut (Option (Forgery Sizes95)) → ProbComp DetSt
  | (none, st) => pure st
  | (some (f, rem, srem), st) => Prod.snd <$> simulateQ (fixed base) (detRun w pm raw (verifyAfter pk f) rem srem st)

omit hpa in
theorem detGame_eq (Q : Nat) (adv : Adversary Sizes95) : simulateQ (fixed base) (detGame w pm raw Q adv) =
    simulateQ (fixed base) (detRun w pm raw (adv (pkRootOf (w.av topRootSite))) Q LIFETIME ⟨[], [], []⟩) >>= detEnd w pm raw base (pkRootOf (w.av topRootSite)) := by
  unfold detGame withVerify
  rw [detRun_bind, simulateQ_map, simulateQ_bind, map_bind]
  refine bind_congr fun o => ?_
  rcases o with ⟨_ | ⟨f, rem, srem⟩, st⟩
  · change Prod.snd <$> simulateQ (fixed base) (pure _) = _
    rw [simulateQ_pure, map_pure]; rfl
  · rfl

end

/-! ### The average -/

theorem exists_cover {ι : Type} [Finite ι] (f : ι → Finset Query) : ∃ D, ∀ i, f i ⊆ D := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.biUnion f, fun i => Finset.subset_biUnion_of_mem f (Finset.mem_univ i)⟩

/-- The real game, and then: does every message get a signature? -/
noncomputable def gameAll (adv : Adversary Sizes95) (sk : SecretKey) : OracleComp World ((Bool × Nat) × Bool) :=
  count (gameSk (sizes := Sizes95) idealProgram adv sk) 0 >>= fun r => liftM (signsAll sk) >>= fun b => pure (r, b)

theorem sim_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) : simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    exact (sim_hash h q _).trans (ih (h q))

theorem sim_gameAll (h : Hash) (adv : Adversary Sizes95) (sk : SecretKey) : simulateQ (fixed h) (gameAll adv sk) =
    (fun r => (r, evalWithAnswerFn h (signsAll sk))) <$> simulateQ (fixed h) (count (gameSk (sizes := Sizes95) idealProgram adv sk) 0) := by
  unfold gameAll
  rw [simulateQ_bind, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rw [simulateQ_bind, sim_liftM, pure_bind, simulateQ_pure]; rfl

end ShrincsGolfCandidate.S2795.Red
