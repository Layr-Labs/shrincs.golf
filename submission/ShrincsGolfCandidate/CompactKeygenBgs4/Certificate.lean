import ShrincsGolfCandidate.CompactKeygenBgs4.Refinement

namespace ShrincsGolfCandidate.CompactKeygenBgs4.Certificate

open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open Bgs4 Bgs4.Machine.Base Bgs4.Scheme

set_option maxHeartbeats 600000

private def charge {α : Type} (p : OracleComp HashSpec α) (n : Nat) :
    OracleComp HashSpec (α × Nat) :=
  OracleComp.construct
    (fun a (acc : Nat) => (pure (a, acc) : OracleComp HashSpec (α × Nat)))
    (fun q _ next acc => HashSpec.query q >>= fun a => next a (acc + q.blocks)) p n

private theorem projectWithCost {β : Type} {exec : OracleComp HashSpec Execution}
    {ideal : OracleComp HashSpec β} {R : Execution → β → Nat → Nat → Prop}
    (hs : ExecSim R exec ideal) (f : Execution → β × Nat) (n : Nat)
    (hresult : ∀ e a b c, R e a b c → f e = (a, n + b)) :
    f <$> exec = charge ideal n := by
  induction hs generalizing n with
  | pure h =>
    rw [map_pure]
    exact congrArg pure (by simpa using hresult _ _ 0 0 h)
  | @query_bind R' q p k h ih =>
    rw [map_bind]
    change ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun a => f <$> p a) =
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun a => charge (k a) (n + q.blocks))
    congr 1
    funext a
    apply ih a
    intro e v b c hb
    simpa only [Nat.add_assoc] using hresult e v _ _ hb

private theorem project {sub : Submission} (sk : SecretKey)
    (hs : ExecSim (fun e out blocks _ => e.exit = .success ∧
        e.cycles < CYCLE_LIMIT ∧ e.compressions = blocks ∧
        out = some (readOutput sub.sizes sub.layout .keygen e.state))
      (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk)) (keygenIdeal sk)) :
    Transfer.keygenResult sub sk = charge (keygenIdeal sk) 0 := by
  unfold Transfer.keygenResult Submission.run
  rw [map_bind]
  simp only [map_pure]
  let result (e : Execution) : Option PublicKey × Nat :=
    (if e.exit = .success then some (readOutput sub.sizes sub.layout .keygen e.state) else none,
      e.compressions)
  change (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk) >>=
    pure ∘ result) = _
  rw [← map_eq_bind_pure_comp]
  apply projectWithCost hs
  rintro e out b c ⟨exit, _, hblocks, hout⟩
  simp [result, exit, hblocks, hout] <;> rfl

private theorem sameProjection (sk : SecretKey) :
    Transfer.keygenResult Compact.submission sk =
      Transfer.keygenResult Bgs4.Machine.Images.submission sk :=
  (project (sub := Compact.submission) sk (Refinement.keygen_execSim sk)).trans
    (project (sub := Bgs4.Machine.Images.submission) sk (Bgs4.Machine.BuildTree.keygen_execSim sk)).symm

set_option maxRecDepth 8000 in
theorem algorithm_bytes :
    (Compact.submission.image .keygen).byteSize +
    (Compact.submission.image .sign).byteSize +
    (Compact.submission.image .verify).byteSize = 11914 := by
  decide +kernel

theorem algorithm_bytes_lt :
    (Compact.submission.image .keygen).byteSize +
    (Compact.submission.image .sign).byteSize +
    (Compact.submission.image .verify).byteSize < 13500 := by
  rw [algorithm_bytes]
  decide

theorem certificate (parent : ShrincsGolf.Certificate Bgs4.Machine.Images.submission 576400) :
    ShrincsGolf.Certificate Compact.submission 576400 :=
  Transfer.certificate sameProjection parent Compact.admission Refinement.keygen_termination

end ShrincsGolfCandidate.CompactKeygenBgs4.Certificate
