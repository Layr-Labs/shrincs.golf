import ShrincsGolfCandidate.ShrincsWotsSecurity
import ShrincsGolfCandidate.ShrincsTranscriptReplay

/-! Query membership for the actual lowered WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsChainTranscript

open ShrincsGolf SLHDSA OracleComp OracleSpec
open ShrincsTranscriptReplay

set_option backward.isDefEq.respectTransparency false

abbrev core := ShrincsSha2.primitives.core

def rawChain (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node)
    (start steps : Nat) : OracleComp HashSpec ShrincsSha2.Node :=
  ShrincsRawOracle.lower (ShrincsFullOracle.publicProgram core
    (chainM core pk adrs x start steps))

def stepRequest (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node) : Query :=
  ShrincsRawOracle.request (.publicHash (.thash pk (core.adrsToKey adrs) [x]))

theorem rawChain_succ (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node)
    (start steps : Nat) :
    rawChain pk adrs x start (steps + 1) = (do
      let value ← rawChain pk adrs x start steps
      ShrincsRawOracle.handler (.publicHash
        (.thash pk (core.adrsToKey (adrs.setHashAddress (start + steps))) [value]))) := by
  simp only [rawChain, ShrincsRawOracle.lower, ShrincsFullOracle.publicProgram,
    chainM, chainWith, simulateQ_bind, PublicHash.f, simulateQ_HasQuery_query]
  rfl

theorem value (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (x : ShrincsSha2.Node) (start steps : Nat) :
    simulateQ hash (rawChain pk adrs x start steps) =
      chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start steps := by
  rw [rawChain, ShrincsRawOracle.interpret_lower,
    ShrincsFullOracle.FixedAnswer.public_interpret, simulateQ_chainM_withPublicHash]
  exact ShrincsFullOracle.FixedAnswer.chain_public_eq core (ShrincsRawOracle.answers hash) _ _ _ _ _

def logged (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (x : ShrincsSha2.Node) (start steps : Nat) : ShrincsSha2.Node × RawLog :=
  (simulateQ hash.withLogging (rawChain pk adrs x start steps)).run

theorem logged_value (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (x : ShrincsSha2.Node) (start steps : Nat) :
    (logged hash pk adrs x start steps).1 =
      chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start steps := by
  have h := QueryImpl.fst_map_run_withLogging hash (rawChain pk adrs x start steps)
  exact h.trans (value hash pk adrs x start steps)

theorem logged_succ (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (x : ShrincsSha2.Node) (start steps : Nat) :
    (logged hash pk adrs x start (steps + 1)).2 =
    (logged hash pk adrs x start steps).2 ++
      [⟨stepRequest pk (adrs.setHashAddress (start + steps))
          (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start steps),
        hash (stepRequest pk (adrs.setHashAddress (start + steps))
          (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start steps))⟩] := by
  unfold logged
  rw [rawChain_succ]
  simp only [simulateQ_bind, WriterT.run_bind, ShrincsRawOracle.handler,
    simulateQ_map, simulateQ_HasQuery_query]
  change (logged hash pk adrs x start steps).2 ++
    [⟨stepRequest pk (adrs.setHashAddress (start + steps))
        (logged hash pk adrs x start steps).1,
      hash (stepRequest pk (adrs.setHashAddress (start + steps))
        (logged hash pk adrs x start steps).1)⟩] = _
  rw [logged_value]
  rfl

/-- Every chain step is recorded, including cache hits and the complete
256-bit answer before truncation to a node. -/
theorem step_mem (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (x : ShrincsSha2.Node) (start steps j : Nat) (hj : j < steps) :
    let q := stepRequest pk (adrs.setHashAddress (start + j))
      (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start j)
    (⟨q, hash q⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈
      (logged hash pk adrs x start steps).2 := by
  induction steps with
  | zero => omega
  | succ steps ih =>
    rw [logged_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with earlier | rfl
    · exact List.mem_append_left _ (ih earlier)
    · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Transfer step membership to a supported lazy-oracle run, using the
final cache completion supplied by transcript replay. -/
theorem step_mem_run (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node)
    (start steps j : Nat) (hj : j < steps) (cache : QueryCache HashSpec)
    (result : (ShrincsSha2.Node × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging
      (rawChain pk adrs x start steps)).run.run cache)) :
    let hash := complete result.2
    let q := stepRequest pk (adrs.setHashAddress (start + j))
      (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs x start j)
    (⟨q, hash q⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈ result.1.2 := by
  have h := congrArg Prod.snd (replay_final_log (rawChain pk adrs x start steps) cache result supported)
  rw [← h]
  exact step_mem (complete result.2) pk adrs x start steps j hj

/-- The preimage alternative in `earlier_chain_witness` is an actual
recorded query of the forgery's recovery chain. Its low 128 output bits
are the fixed disclosed target. -/
theorem preimage_recorded (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (forged disclosed : ShrincsSha2.Node) (first signed last : Nat)
    (earlier : first < signed) (fits : signed ≤ last)
    (preimage : (ShrincsWotsSecurity.rawPrimitives hash).F pk
      (adrs.setHashAddress (signed - 1))
      (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs forged first (signed - first - 1)) = disclosed) :
    ∃ q : Query, (⟨q, hash q⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈
      (logged hash pk adrs forged first (last - first)).2 ∧
      (hash q).extractLsb' 0 128 = ShrincsBytes.pack disclosed := by
  let q := stepRequest pk (adrs.setHashAddress (signed - 1))
    (chain (ShrincsWotsSecurity.rawPrimitives hash) pk adrs forged first (signed - first - 1))
  refine ⟨q, ?_, ?_⟩
  · have h := step_mem hash pk adrs forged first (last - first) (signed - first - 1) (by omega)
    have ha : first + (signed - first - 1) = signed - 1 := by omega
    dsimp only at h
    rw [ha] at h
    exact h
  · have he : ShrincsBytes.unpack ((hash q).extractLsb' 0 128) = disclosed := preimage
    simpa only [ShrincsBytes.pack_unpack] using congrArg ShrincsBytes.pack he

/-- The preimage witness is present in the supported lazy-oracle transcript,
with its actual full answer, rather than merely in a hypothetical hash table. -/
theorem preimage_recorded_run (pk : ShrincsSha2.Node) (adrs : Adrs)
    (forged disclosed : ShrincsSha2.Node) (first signed last : Nat)
    (earlier : first < signed) (fits : signed ≤ last) (cache : QueryCache HashSpec)
    (result : (ShrincsSha2.Node × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging
      (rawChain pk adrs forged first (last - first))).run.run cache))
    (preimage : (ShrincsWotsSecurity.rawPrimitives (complete result.2)).F pk
      (adrs.setHashAddress (signed - 1))
      (chain (ShrincsWotsSecurity.rawPrimitives (complete result.2)) pk adrs forged first
        (signed - first - 1)) = disclosed) :
    ∃ q : Query, ∃ answer : BitVec 256,
      (⟨q, answer⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈ result.1.2 ∧
      answer.extractLsb' 0 128 = ShrincsBytes.pack disclosed := by
  obtain ⟨q, member, target⟩ := preimage_recorded (complete result.2) pk adrs
    forged disclosed first signed last earlier fits preimage
  refine ⟨q, complete result.2 q, ?_, target⟩
  have h := congrArg Prod.snd (replay_final_log
    (rawChain pk adrs forged first (last - first)) cache result supported)
  rw [← h]
  exact member

end ShrincsGolfCandidate.ShrincsChainTranscript

#print axioms ShrincsGolfCandidate.ShrincsChainTranscript.step_mem
#print axioms ShrincsGolfCandidate.ShrincsChainTranscript.step_mem_run
#print axioms ShrincsGolfCandidate.ShrincsChainTranscript.preimage_recorded

#print axioms ShrincsGolfCandidate.ShrincsChainTranscript.preimage_recorded_run
