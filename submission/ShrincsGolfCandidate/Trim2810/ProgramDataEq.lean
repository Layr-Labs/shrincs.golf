import ShrincsGolf.Statements
namespace ShrincsGolfCandidate.Trim2810.ProgramDataEq
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

def withData (s : Submission) (data : Program → List Byte) : Submission :=
  {s with image := fun p => {(s.image p) with data := data p}}

theorem execute_code (a b : Image) (same : a.code = b.code) (n : Nat) (state : MachineState) :
    execute a n state = execute b n state := by
  have fetch_eq (u : MachineState) : fetch a u = fetch b u := by simp only [fetch, same]
  induction n generalizing state with
  | zero => rfl
  | succ n ih => simp only [execute, fetch_eq, ih]

theorem run_eq (s : Submission) (d : Program → List Byte)
    (base : ∀ p, dataBase ((withData s d).image p) = dataBase (s.image p))
    (mem : ∀ p, initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase (s.image p))) (d p) =
      initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase (s.image p))) (s.image p).data)
    (p : Program) (i : Input s.sizes p) : (withData s d).run p i = s.run p i := by
  have initial : initialState (withData s d) p i = initialState s p i := by
    simp only [initialState, base, show ((withData s d).image p).data = d p from rfl, mem] <;> rfl
  unfold Submission.run
  rw [initial, execute_code ((withData s d).image p) (s.image p) rfl] <;> rfl

theorem certificate (s : Submission) (d : Program → List Byte)
    (run : ∀ p (i : Input s.sizes p), (withData s d).run p i = s.run p i)
    (C : Nat) (original : Certificate s C) (admit : (withData s d).Admission) :
    Certificate (withData s d) C := by
  have same : @Submission.run (withData s d) = @Submission.run s :=
    funext fun p => funext (run p)
  have honest (sk m) : (withData s d).honest sk m = s.honest sk m := by
    unfold Submission.honest
    simp only [same]
    congr 1
    funext keyResult
    cases hk : keyResult.output with
    | none => rfl
    | some pk =>
      simp only
      congr 1
      funext signResult
      cases hs : signResult.output <;> rfl
  have every (sk) : (withData s d).everyMessageSucceeds sk = s.everyMessageSucceeds sk := by
    simp only [Submission.everyMessageSucceeds,honest]
  have signing (sk) : (withData s d).signingOracle sk = s.signingOracle sk := by
    simp only [Submission.signingOracle,same] <;> rfl
  have sec (a : Adversary s.sizes) :
      (withData s d).securityExperiment a = s.securityExperiment a := by
    have game : (withData s d).game a = s.game a := by
      unfold Submission.game
      simp only [Submission.interact, Submission.checkForgery, signing, same]
      congr 1
      funext sk
      congr 1
      funext kg
      cases hk : kg.output with
      | none => rfl
      | some pk =>
        simp only
        congr 1
        funext transcript
        rcases transcript with ⟨f, log⟩
        cases f <;> rfl
    simp only [Submission.securityExperiment,game]
  refine ⟨admit,?_,?_,?_,original.verificationCycleLimit,?_,?_,?_⟩
  · intro sk; rw [every]; exact original.completeness sk
  · intro sk p budget hb; simp only [honest]; exact original.compressionBudgets sk p budget hb
  · intro h i; rw [run]; exact original.verificationCycles h i
  · intro h i; rw [run]; exact original.verificationCompressionLimit h i
  · intro a q hq; rw [sec]; exact original.security a q hq
  · intro h p i; rw [run]; exact original.termination h p i

end ShrincsGolfCandidate.Trim2810.ProgramDataEq
