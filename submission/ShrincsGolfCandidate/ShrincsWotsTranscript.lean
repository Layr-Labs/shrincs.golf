import ShrincsGolfCandidate.ShrincsChainTranscript

/-! Preserve chain-query membership through the actual WOTS recovery loop. -/
namespace ShrincsGolfCandidate.ShrincsWotsTranscript

open ShrincsGolf SLHDSA OracleComp OracleSpec
open ShrincsTranscriptReplay ShrincsChainTranscript

set_option backward.isDefEq.respectTransparency false

def trace {α : Type} (hash : Hash) (program : OracleComp HashSpec α) : RawLog :=
  (simulateQ hash.withLogging program).run.2

theorem trace_bind {α β : Type} (hash : Hash) (program : OracleComp HashSpec α)
    (next : α → OracleComp HashSpec β) :
    trace hash (program >>= next) = trace hash program ++ trace hash (next (simulateQ hash program)) := by
  have h := QueryImpl.fst_map_run_withLogging hash program
  change (simulateQ hash.withLogging program).run.1 = simulateQ hash program at h
  simp only [trace, simulateQ_bind, WriterT.run_bind]
  change _ ++ (simulateQ hash.withLogging (next (simulateQ hash.withLogging program).run.1)).run.2 = _
  rw [h]

theorem mem_bind_left {α β : Type} (hash : Hash) (program : OracleComp HashSpec α)
    (next : α → OracleComp HashSpec β) (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : entry ∈ trace hash program) : entry ∈ trace hash (program >>= next) := by
  rw [trace_bind]
  exact List.mem_append_left _ member

theorem mem_bind_right {α β : Type} (hash : Hash) (program : OracleComp HashSpec α)
    (next : α → OracleComp HashSpec β) (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : entry ∈ trace hash (next (simulateQ hash program))) :
    entry ∈ trace hash (program >>= next) := by
  rw [trace_bind]
  exact List.mem_append_right _ member

theorem mem_ofFnM {α : Type} {n : Nat} (hash : Hash)
    (programs : Fin n → OracleComp HashSpec α) (i : Fin n)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : entry ∈ trace hash (programs i)) :
    entry ∈ trace hash (Vector.ofFnM programs) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i member
    · intro hm
      apply mem_bind_right
      apply mem_bind_left
      exact hm
    · intro hm
      apply mem_bind_left
      exact ih (fun j => programs j.castSucc) j hm

private theorem simulate_ofFnM {ι α : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m)
    {n : Nat} (programs : Fin n → OracleComp spec α) :
    simulateQ impl (Vector.ofFnM programs) = Vector.ofFnM (fun i => simulateQ impl (programs i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ, simulateQ_bind, ih]
    apply bind_congr
    intro values
    simp only [simulateQ_bind, simulateQ_pure]

def rawPublic {α : Type} (program : OracleComp (publicHashSpec core) α) :=
  ShrincsRawOracle.lower (ShrincsFullOracle.publicProgram core program)

def rawTops (pk : ShrincsSha2.Node) (adrs : Adrs) (message : ShrincsSha2.Node)
    (sig : WotsSig ShrincsSha2.params core) :=
  rawPublic (wotsPkFromSigTopsM core sig message pk adrs)

def rawRecovery (pk : ShrincsSha2.Node) (adrs : Adrs) (message : ShrincsSha2.Node)
    (sig : WotsSig ShrincsSha2.params core) :=
  rawPublic (wotsPkFromSigM core sig message pk adrs)

theorem rawTops_eq (pk : ShrincsSha2.Node) (adrs : Adrs) (message : ShrincsSha2.Node)
    (sig : WotsSig ShrincsSha2.params core) :
    rawTops pk adrs message sig = Vector.ofFnM (fun i : Fin ShrincsSha2.params.len =>
      rawChain pk (wotsChainAdrs adrs i.val) sig[i.val] (chainStepsCore core message i.val)
        (ShrincsSha2.params.w - 1 - chainStepsCore core message i.val)) := by
  simp only [rawTops, rawPublic, ShrincsRawOracle.lower, ShrincsFullOracle.publicProgram,
    wotsPkFromSigTopsM, wotsPkFromSigTopsWith, simulate_ofFnM, rawChain, chainM]

theorem rawRecovery_eq (pk : ShrincsSha2.Node) (adrs : Adrs) (message : ShrincsSha2.Node)
    (sig : WotsSig ShrincsSha2.params core) :
    rawRecovery pk adrs message sig = (do
      let tops ← rawTops pk adrs message sig
      ShrincsRawOracle.handler (.publicHash (.thash pk (core.adrsToKey (wotsPkAdrs adrs)) tops.toList))) := by
  simp only [rawRecovery, rawTops, rawPublic, ShrincsRawOracle.lower,
    ShrincsFullOracle.publicProgram, wotsPkFromSigM, wotsPkFromSigWith,
    wotsPkFromSigTopsM, simulateQ_bind, PublicHash.tl, simulateQ_HasQuery_query]

/-- Every recovery-chain query occurs in the complete WOTS recovery trace. -/
theorem chain_mem_recovery (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (message : ShrincsSha2.Node) (sig : WotsSig ShrincsSha2.params core)
    (i : Fin ShrincsSha2.params.len) (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : entry ∈ trace hash (rawChain pk (wotsChainAdrs adrs i.val) sig[i.val]
      (chainStepsCore core message i.val) (ShrincsSha2.params.w - 1 - chainStepsCore core message i.val))) :
    entry ∈ trace hash (rawRecovery pk adrs message sig) := by
  rw [rawRecovery_eq]
  apply mem_bind_left
  rw [rawTops_eq]
  exact mem_ofFnM hash _ i entry member

/-- The extracted WOTS preimage is recorded by the complete recovery
program, and targets the corresponding value of the disclosed signature. -/
theorem disclosed_preimage_mem (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs)
    (forged signed : ShrincsSha2.Node) (forgery signature : WotsSig ShrincsSha2.params core)
    (preimage : ShrincsWotsSecurity.DisclosedPreimage
      (ShrincsWotsSecurity.rawPrimitives hash) pk adrs forged signed forgery signature) :
    ∃ i : Fin ShrincsSha2.params.len, ∃ q : Query,
      chainStepsCore core forged i.val < chainStepsCore core signed i.val ∧
      (⟨q, hash q⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈
        trace hash (rawRecovery pk adrs forged forgery) ∧
      (hash q).extractLsb' 0 128 = ShrincsBytes.pack signature[i.val] := by
  obtain ⟨i, earlier, he⟩ := preimage
  obtain ⟨q, hm, target⟩ := preimage_recorded hash pk (wotsChainAdrs adrs i.val)
    forgery[i.val] signature[i.val] (chainStepsCore core forged i.val)
    (chainStepsCore core signed i.val) (ShrincsSha2.params.w - 1) earlier
    (chainStepsCore_le core signed i.val) he
  exact ⟨i, q, earlier, chain_mem_recovery hash pk adrs forged forgery i _ hm, target⟩

/-- Specialize the complete-recovery membership result to an actual
supported lazy-oracle execution and its final cache completion. -/
theorem disclosed_preimage_mem_run (pk : ShrincsSha2.Node) (adrs : Adrs)
    (forged signed : ShrincsSha2.Node) (forgery signature : WotsSig ShrincsSha2.params core)
    (cache : QueryCache HashSpec) (result : (ShrincsSha2.Node × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging
      (rawRecovery pk adrs forged forgery)).run.run cache))
    (preimage : ShrincsWotsSecurity.DisclosedPreimage
      (ShrincsWotsSecurity.rawPrimitives (complete result.2)) pk adrs forged signed forgery signature) :
    ∃ i : Fin ShrincsSha2.params.len, ∃ q : Query, ∃ answer : BitVec 256,
      chainStepsCore core forged i.val < chainStepsCore core signed i.val ∧
      (⟨q, answer⟩ : (q : HashSpec.Domain) × HashSpec.Range q) ∈ result.1.2 ∧
      answer.extractLsb' 0 128 = ShrincsBytes.pack signature[i.val] := by
  obtain ⟨i, q, earlier, hm, ht⟩ := disclosed_preimage_mem (complete result.2) pk adrs
    forged signed forgery signature preimage
  refine ⟨i, q, complete result.2 q, earlier, ?_, ht⟩
  have h := congrArg Prod.snd (replay_final_log (rawRecovery pk adrs forged forgery) cache result supported)
  rw [← h]
  exact hm

end ShrincsGolfCandidate.ShrincsWotsTranscript

#print axioms ShrincsGolfCandidate.ShrincsWotsTranscript.chain_mem_recovery

#print axioms ShrincsGolfCandidate.ShrincsWotsTranscript.disclosed_preimage_mem_run
