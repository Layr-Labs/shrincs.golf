import ShrincsGolfCandidate.S2795.RedDetCall
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram)
open scoped ENNReal
section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (base : Hash)
theorem sim_hash {β : Type} (q : Query) (k : BitVec 256 → OracleComp World β) :
    simulateQ (fixed base) ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= k) = simulateQ (fixed base) (k (base q)) := by
  rw [simulateQ_bind, simulateQ_spec_query]; exact pure_bind _ _
theorem sim_coin {β : Type} (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp World β) :
    simulateQ (fixed base) ((liftM (World.query (.inl c)) : OracleComp World _) >>= k) =
      (query (spec := unifSpec) c : ProbComp _) >>= fun x => simulateQ (fixed base) (k x) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl
noncomputable def callV (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w.vals raw st.sd (st.sw raw) q with
  | some a => (a, st)
  | none => (base q, st.record raw q (base q))
end
abbrev Log : Type := SigningLog Sizes95
noncomputable abbrev handlers (sk : SecretKey) := QueryImpl.ofLift World (WriterT Log (OracleComp World)) + signingOracle (sizes := Sizes95) idealProgram sk
noncomputable def realK (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (p : OracleComp (World + SigningSpec Sizes95) α)
    (log : Log) (u : Nat) : ProbComp Bool := runFixed h (simulateQ (handlers sk) p).run u >>= fun r => K ((r.1.1, log ++ r.1.2), r.2)
section
variable (h : Hash) (sk : SecretKey) {α : Type} (K : (α × Log) × Nat → ProbComp Bool) (log : Log) (u : Nat)
end
end ShrincsGolfCandidate.S2795.Red
