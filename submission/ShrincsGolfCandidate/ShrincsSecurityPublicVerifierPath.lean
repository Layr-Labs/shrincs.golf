import ShrincsGolfCandidate.ShrincsSecurityQueryPath
import ShrincsGolfCandidate.ShrincsSecurityRecoveryTransport
import ShrincsGolfCandidate.ShrincsSecurityDigestSignature
/-! Lift a query of the public SLH-DSA verifier to the complete framed raw query path. -/
namespace ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath
open ShrincsGolf SLHDSA OracleComp OracleSpec ShrincsSecurityQueryPath ShrincsSecurityDigestSignature
open ShrincsSecurityRecoveryTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev core := ShrincsSha2.primitives.core
abbrev Public := publicHashSpec core
abbrev Program := OracleComp Public
abbrev handler (hash : Hash) : QueryImpl Public Id := fun q => ShrincsRawOracle.answers hash (.publicHash q)
abbrev prim (hash : Hash) := ShrincsForsAuthRecovery.publicPrimitives hash

theorem lifted {α : Type} (hash : Hash) (p : Program α) :
    path hash (ShrincsRawOracle.lower (ShrincsFullOracle.publicProgram core p)) = (path (handler hash) p).map (fun q => ShrincsRawOracle.request (.publicHash q)) := by
  rw [lower_path]
  induction p using OracleComp.inductionOn with
  | pure v => simp [path,ShrincsFullOracle.publicProgram,simulateQ_pure]
  | query_bind q k ih =>
    simp only [ShrincsFullOracle.publicProgram,simulateQ_bind,simulateQ_spec_query,bind_path,query_path,List.singleton_append,List.map_cons]
    exact congrArg (List.cons (ShrincsRawOracle.request (.publicHash q))) (ih (handler hash q))

theorem final_mem (hash : Hash) (sk : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) (q : Public.Domain)
    (h : q ∈ path (handler hash) (GeneralScheme.verifyInternalM ShrincsSha2.validated core (ShrincsBytes.unpack m).toList
      (ShrincsSignatureSlices.decode sig) (ShrincsCompact.publicKey ShrincsMachine.publicSeed (pk hash sk)) : Program Bool)) :
    VerifiedQuery hash m (pk hash sk) sig (ShrincsRawOracle.request (.publicHash q)) := by
  unfold VerifiedQuery ShrincsRawOracle.verify ShrincsCompactOracle.verify ShrincsFullOracle.verify
  rw [lifted]; exact List.mem_map_of_mem h

theorem eval_fors (hash : Hash) (sk : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) :
    let p := parts hash sk m sig
    evalWithAnswerFn (handler hash) (forsPkFromSigM core (ShrincsSignatureSlices.decode sig).fors p.md.toList ShrincsMachine.publicSeed p.forsAdrs : Program Node) =
    forestKey hash p (wireForest hash sig) := by
  dsimp only
  exact (simulateQ_forsPkFromSigM_withPublicHash core (handler hash) _ _ _ _).trans (forest core (ShrincsRawOracle.answers hash) _ _ _ _)

theorem include_fors (hash : Hash) (sk : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) (q : Public.Domain)
    (hq : q ∈ path (handler hash) (forsPkFromSigM core (ShrincsSignatureSlices.decode sig).fors (parts hash sk m sig).md.toList ShrincsMachine.publicSeed (parts hash sk m sig).forsAdrs : Program Node)) :
    VerifiedQuery hash m (pk hash sk) sig (ShrincsRawOracle.request (.publicHash q)) := by
  apply final_mem
  rw [GeneralScheme.verifyInternalM,bind_path]; apply List.mem_append_right
  rw [bind_path]; exact List.mem_append_left _ hq

theorem include_layers (hash : Hash) (sk : SecretKey) (m : Message) (sig : ShrincsGolf.Bytes 5776) (q : Public.Domain)
    (hq : q ∈ path (handler hash) (GeneralHypertree.pkFromSigM ShrincsSha2.validated core (forestKey hash (parts hash sk m sig) (wireForest hash sig))
      (ShrincsSignatureSlices.decode sig).hypertree ShrincsMachine.publicSeed (parts hash sk m sig) : Program Node)) :
    VerifiedQuery hash m (pk hash sk) sig (ShrincsRawOracle.request (.publicHash q)) := by
  apply final_mem
  rw [GeneralScheme.verifyInternalM,bind_path]; apply List.mem_append_right
  rw [bind_path]; apply List.mem_append_right
  rw [GeneralHypertree.verifyM,bind_path]; apply List.mem_append_left
  rw [←eval_fors hash sk m sig] at hq; exact hq
end ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath.include_layers
