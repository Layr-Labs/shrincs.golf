import ShrincsGolfCandidate.Match.RedPkJReal

/-! Move the independent non-message table after the key, fibers and
coins, leaving exactly the table law used to price the digest player. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.SaltCore S2769.Red S2769.Scheme S2795.Transfer
open S2795.Security.Proj (TS)
open S2795.Budgets (extend tableDraw)
open S2795.Red.Gen (ev_swap)
open Bgs4.Ext2899.R97 (ev_const)
open scoped ENNReal

theorem finish_eq (adv : Adversary Sizes69) (Q : Nat) (w : Plant) (pm : MsgTab)
    (raw : CtrTab) (g : Hash) (fib : FibTab) (tp : S2795.Security.Proj.Tape)
    (T : DigTab) (Gd : Salt × Message → GoodDigest) :
    (env w raw fib tp).finish openAns adv Q g ⟨r0Of pm,T,Gd⟩ =
      runV w pm raw (mergeH g fib T) tp (prog adv w) 0 Q LIFETIME ⟨[],[],[]⟩ := by
  dsimp only [J7.Env.finish, env, runV, prog]
  rw [signSalt_eq]
  rfl

theorem projection_law (adv : Adversary Sizes69) (Q : Nat) (D : Finset Query)
    (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D)
    (F : Plant × CtrTab × DetSt → ℝ≥0∞) :
    expectedValue (detExp Q adv) F =
      expectedValue (penv adv) fun e => expectedValue (tableDraw D) fun t =>
        expectedValue e.tabs fun z => F (e.w,e.raw,e.finish openAns adv Q (extend D ∅ t) z) := by
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  congr 1
  funext w
  rw [ev_swap]
  congr 1
  funext raw
  have tabs : ∀ fib tp, (env w raw fib tp).tabs = SR (dK w raw) := fun _ _ => rfl
  simp only [fun pm => det_law w pm raw Q adv D (hD w pm raw), tabs, SR,
    expectedValue_bind, expectedValue_pure, finish_eq, ev_const]
  simp only [ev_swap (ST (dK w raw)) (TS _), ev_swap (tableDraw D) (SF (dK w raw)),
    ev_swap ($ᵗ MsgTab) (SF (dK w raw)), ev_swap (tableDraw D) (TS _),
    ev_swap ($ᵗ MsgTab) (TS _), ev_swap ($ᵗ MsgTab) (tableDraw D)]
  rfl

theorem projects (adv : Adversary Sizes69) (Q : Nat) : J7.Projects openAns adv Q := by
  intro D hD
  refine ⟨penv adv, failLaw_penv adv, projection_law adv Q D hD, ?_⟩
  intro e he t z hz
  simp only [penv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at he
  obtain ⟨w, -, raw, -, fib, hf, tp, -, rfl⟩ := he
  change z ∈ support (SR (dK w raw)) at hz
  simp only [SR, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨pm, -, T, hT, Gd, -, rfl⟩ := hz
  refine ⟨J w pm raw T, ?_⟩
  have h := real_link w pm raw hf (extend D ∅ t) hT Gd
  dsimp only [env]
  rw [signSalt_eq]
  exact h

end ShrincsGolfCandidate.S2769.Red.PkJ
