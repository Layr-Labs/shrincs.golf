import ShrincsGolfCandidate.ShrincsSecurityVerifyHypertreeCosts
import ShrincsGolfCandidate.ShrincsSecurityVerifyForsCosts
import ShrincsGolfCandidate.ShrincsVerifyRefinement

namespace ShrincsGolfCandidate.ShrincsSecurityVerifyCosts
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 SLHDSA OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecuritySignReferenceLayer (core typed bound_typed)
open ShrincsSecurityVerifyHypertreeCosts (cost value Public bind_cost pure_cost vp program)
open ShrincsForsLoopSetup (loopStart digestAnswer)
open ShrincsForsRefinement (digestParts)
open ShrincsSignatureSlices (decode)
open ShrincsForsAuthStep (currentNode)
open ShrincsHypertreeLoaded (initial_signatures setup_node setup_tree setup_leaf loaded_signatures)
open GeneralHypertree (pkFromSigM verifyM)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 220000
abbrev seed := ShrincsMachine.publicSeed

abbrev htProgram (h : Hash) (msg : Message) (pk : PublicKey) (sig : LegacyGolf.Bytes 5712) :=
  let t := loopStart h msg pk sig
  pkFromSigM vp core (ShrincsBytes.unpack (currentNode (ShrincsForsExecution.result h t))) (decode sig).hypertree seed (digestParts (digestAnswer h msg pk sig)) (m := OracleComp (publicHashSpec core))

private theorem machine (h : Hash) (msg : Message) (pk : PublicKey) (sig : LegacyGolf.Bytes 5712) :
    138+cost h (htProgram h msg pk sig) ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .verify (msg,pk,sig)) := by
  let s := ShrincsLoadedInputs.loaded msg pk sig
  let t := loopStart h msg pk sig
  let f := ShrincsForsLoopExecution.run h 10 0 t
  let u := ShrincsForsExecution.result h t
  let v := ShrincsHypertreeEntry.setup.res.toState u
  let parts := digestParts (digestAnswer h msg pk sig)
  let pos := LayerPosition.initial vp parts
  let fuel := CYCLE_LIMIT-2356300
  have hmax : 2356300≤CYCLE_LIMIT := by decide
  have hb : f.steps ≤ 142144 := (ShrincsForsLoopExecution.ten_bounds h t).1
  have hf := ShrincsSecurityVerifyForsCosts.loaded h msg pk sig (fuel+2211260)
  change calls h (execute ShrincsMachine.verifyImage (fuel+2211260+145040) s) = 138+calls h (execute ShrincsMachine.verifyImage (fuel+2211260+142144-f.steps) u) at hf
  rw [show fuel+2211260+145040=CYCLE_LIMIT by dsimp [fuel]; omega] at hf
  have he := (ShrincsHypertreeEntry.initialize_steps u).execute (fuel+142144-f.steps+2211250)
  rw [ShrincsHypertreeEntry.entry_eq u (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _)] at he
  rw [show fuel+2211260+142144-f.steps=(fuel+142144-f.steps+2211250)+10 by omega,he,calls_map] at hf
  have hp := ShrincsForsLoaded.result_position h msg pk sig
  have hin (a : Word) (ha : a.toNat<6000) : v.getMem a=s.getMem a :=
    (ShrincsHypertreeInputMemory.setup_input u a ha).trans (ShrincsForsInputMemory.result_loaded_input h msg pk sig a ha)
  have hl := ShrincsSecurityVerifyHypertreeCosts.loop h s 5 v pos rfl (ShrincsHypertreeEntry.initialized u) rfl ((setup_tree u).trans hp.1) ((setup_leaf u).trans hp.2) hin (fuel+142144-f.steps+2211250) (by omega)
  unfold program at hl
  rw [show currentNode v=currentNode u from setup_node u, initial_signatures s parts,loaded_signatures] at hl
  rw [ShrincsSecurityKeygenCosts.machine_calls]
  change 138+cost h (htProgram h msg pk sig) ≤ calls h (execute ShrincsMachine.verifyImage CYCLE_LIMIT s)
  rw [hf]
  exact Nat.add_le_add_left hl 138

private theorem reference (h : Hash) (msg : Message) (pk : PublicKey) (sig : LegacyGolf.Bytes 5712) :
    calls h (ShrincsSecurityGame.candidate .verify (msg,pk,sig)) ≤ 138+cost h (htProgram h msg pk sig) := by
  let d := PublicHash.hmsg core (decode sig).randomness seed (ShrincsBytes.unpack pk) (ShrincsBytes.unpack msg).toList (m := OracleComp (publicHashSpec core))
  let t := loopStart h msg pk sig
  let u := ShrincsForsExecution.result h t
  let a := digestAnswer h msg pk sig
  let parts := digestParts a
  let f := forsPkFromSigM core (decode sig).fors parts.md.toList seed parts.forsAdrs (m := OracleComp (publicHashSpec core))
  have dv : value h d=ShrincsBytes.unpack (a.extractLsb' 0 184) := rfl
  have hv := ShrincsForsLoaded.loaded_root h msg pk sig
  rw [ShrincsVerifyReferenceFormula.address_eq] at hv
  have fv : value h f=ShrincsBytes.unpack (currentNode u) := by
    unfold value f; rw [ShrincsFullOracle.FixedAnswer.public_interpret,simulateQ_forsPkFromSigM_withPublicHash,PublicHash.impl_withPublicHash]; exact hv.symm
  have hd : cost h d≤1 := bound_typed h _ 1 (ShrincsFullOracle.publicProgram_calls core d (by simp [d,PublicHash.hmsg,IsTotalQueryBound]))
  have hc : cost h f≤137 := bound_typed h _ 137 (ShrincsFullOracle.publicProgram_calls core f (forsPkFromSigM_isTotalQueryBound core _ _ _ _))
  change calls h (ShrincsRawOracle.verify seed msg pk sig >>= fun b => pure (if b then some () else none)) ≤ _
  rw [calls_bind]
  change cost h (GeneralScheme.verifyInternalM vp core (ShrincsBytes.unpack msg).toList (decode sig) (ShrincsCompact.publicKey seed pk))+0 ≤ _
  rw [Nat.add_zero,GeneralScheme.verifyInternalM,bind_cost]
  change cost h d+cost h _ ≤ _
  change cost h d + cost h (f >>= fun r => verifyM vp core r (decode sig).hypertree seed parts (ShrincsBytes.unpack pk)) ≤ _
  rw [bind_cost]
  change cost h d+(cost h f+cost h (verifyM vp core (value h f) (decode sig).hypertree seed parts (ShrincsBytes.unpack pk))) ≤ _
  rw [fv,verifyM,bind_cost,pure_cost,Nat.add_zero,←Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add hd hc) _

theorem domination (h : Hash) (msg : Message) (pk : PublicKey) (sig : LegacyGolf.Bytes 5712) :
    calls h (ShrincsSecurityGame.candidate .verify (msg,pk,sig)) ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .verify (msg,pk,sig)) :=
  (reference h msg pk sig).trans (machine h msg pk sig)
end ShrincsGolfCandidate.ShrincsSecurityVerifyCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyCosts.domination
