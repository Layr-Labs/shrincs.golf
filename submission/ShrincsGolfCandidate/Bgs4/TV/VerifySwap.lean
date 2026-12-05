import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.TV.VerifyTransfer
import ShrincsGolfCandidate.Bgs4.TV.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.CompactKeygenBgs4.Certificate

/-!
# Union submission: compact keygen + `Machine` signer + `TV.Machine` verifier

Both verifier images refine the same ideal `Scheme.verifyIdeal`, so their projected behaviour
(acceptance bit, compression count) is the same oracle computation and `VerifyTransfer.certificate`
applies.
-/

namespace ShrincsGolfCandidate.Bgs4.TV.VerifySwap

open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Scheme

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def verifyImage : Image := TV.Machine.Images.verifyImage

def submission : Submission :=
  VerifyTransfer.replace CompactKeygenBgs4.Compact.submission verifyImage

private def charge (p : OracleComp HashSpec (Option Unit)) (n : Nat) :
    OracleComp HashSpec (Bool × Nat) :=
  OracleComp.construct
    (fun a (acc : Nat) => (pure (a.isSome, acc) : OracleComp HashSpec (Bool × Nat)))
    (fun q _ next acc => HashSpec.query q >>= fun a => next a (acc + q.blocks)) p n

private theorem projectWithCostA {exec : OracleComp HashSpec Execution}
    {ideal : OracleComp HashSpec (Option Unit)} {R : Execution → Option Unit → Nat → Nat → Prop}
    (hs : Bgs4.Machine.Base.ExecSim R exec ideal) (f : Execution → Bool × Nat) (n : Nat)
    (hresult : ∀ e a b c, R e a b c → f e = (a.isSome, n + b)) :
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

private theorem projectA {sub : Submission} (i : Input sub.sizes .verify)
    {ideal : OracleComp HashSpec (Option Unit)}
    (hs : Bgs4.Machine.Base.ExecSim (fun e idealOut blks _calls =>
        (if e.exit = .success then some () else none) = idealOut ∧
        e.compressions = blks ∧ e.cycles ≤ C_LIMIT)
      (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify i)) ideal) :
    VerifyTransfer.verifyResult sub i = charge ideal 0 := by
  unfold VerifyTransfer.verifyResult Submission.run
  rw [map_bind]
  simp only [map_pure]
  let result (e : Execution) : Bool × Nat :=
    ((if e.exit = .success then some (readOutput sub.sizes sub.layout .verify e.state) else none).isSome,
      e.compressions)
  change (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify i) >>=
    pure ∘ result) = _
  rw [← map_eq_bind_pure_comp]
  apply projectWithCostA hs
  rintro e out b c ⟨hout, hblocks, _⟩
  subst hout
  by_cases hx : e.exit = .success <;> simp [result, hx, hblocks]

private theorem projectWithCostT {exec : OracleComp HashSpec Execution}
    {ideal : OracleComp HashSpec (Option Unit)} {R : Execution → Option Unit → Nat → Nat → Prop}
    (hs : TV.Machine.VerBase.ExecSim R exec ideal) (f : Execution → Bool × Nat) (n : Nat)
    (hresult : ∀ e a b c, R e a b c → f e = (a.isSome, n + b)) :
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

private theorem projectT {sub : Submission} (i : Input sub.sizes .verify)
    {ideal : OracleComp HashSpec (Option Unit)}
    (hs : TV.Machine.VerBase.ExecSim (fun e idealOut blks _calls =>
        (if e.exit = .success then some () else none) = idealOut ∧
        e.compressions = blks ∧ e.cycles ≤ C_LIMIT)
      (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify i)) ideal) :
    VerifyTransfer.verifyResult sub i = charge ideal 0 := by
  unfold VerifyTransfer.verifyResult Submission.run
  rw [map_bind]
  simp only [map_pure]
  let result (e : Execution) : Bool × Nat :=
    ((if e.exit = .success then some (readOutput sub.sizes sub.layout .verify e.state) else none).isSome,
      e.compressions)
  change (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify i) >>=
    pure ∘ result) = _
  rw [← map_eq_bind_pure_comp]
  apply projectWithCostT hs
  rintro e out b c ⟨hout, hblocks, _⟩
  subst hout
  by_cases hx : e.exit = .success <;> simp [result, hx, hblocks]

private theorem same (i : Input submission.sizes .verify) :
    VerifyTransfer.verifyResult submission i =
      VerifyTransfer.verifyResult CompactKeygenBgs4.Compact.submission i :=
  (projectT (sub := submission) i (ideal := verifyIdeal i)
      (TV.Machine.VerifyProof.verify_execSim i)).trans
    (projectA (sub := CompactKeygenBgs4.Compact.submission) i (ideal := verifyIdeal i)
      (Bgs4.Machine.VerifyProof.verify_execSim i)).symm

set_option maxRecDepth 16000 in
theorem admission : submission.Admission := by decide +kernel

theorem certificate
    (parent : ShrincsGolf.Certificate CompactKeygenBgs4.Compact.submission 577600) :
    ShrincsGolf.Certificate submission 577600 :=
  VerifyTransfer.certificate same parent admission
    (fun h i => TV.Machine.VerifyProof.verify_cycles h i)
    (fun h i => TV.Machine.VerifyProof.verify_compressionLimit h i)
    (fun h i => TV.Machine.VerifyProof.verify_termination h i)

end ShrincsGolfCandidate.Bgs4.TV.VerifySwap
