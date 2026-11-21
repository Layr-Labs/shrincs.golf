import ShrincsGolfCandidate.ShrincsSignRootRefinement
/-! The signer's initial randomizer and message digest use the reference primitive inputs. -/
namespace ShrincsGolfCandidate.ShrincsSignPrefixRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignLoadedInputs (loaded)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem raw_randomizer (hash : Hash) (sk : SecretKey) (msg : Message) :
    (ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (ShrincsCompact.randomizerSeed sk)
      ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request
        (.prfmsg (ShrincsCompact.randomizerSeed sk) ShrincsCompact.zeroRandomizer
          (ShrincsBytes.unpack msg).toList))).extractLsb' 0 128) := by
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

theorem randomizer_value (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsBytes.unpack (ShrincsSignDigestQuery.randomizer
      (ShrincsSignMessageHashExecution.randomizer hash (loaded sk msg))) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (ShrincsCompact.randomizerSeed sk)
        ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList := by
  have h := ShrincsSignPrefixValues.after_randomizer
    (ShrincsSignRootExecution.result hash (loaded sk msg))
    (ShrincsSignRandomizerFrame.answer hash (ShrincsSignRootExecution.result hash (loaded sk msg)))
  have hout := congrArg (fun a : BitVec 256 => ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128))
    (ShrincsSignLoadedInputs.randomizer_answer hash sk msg)
  exact (congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) h).trans
    (hout.trans (raw_randomizer hash sk msg).symm)

theorem raw_digest (hash : Hash) (r root : ShrincsSha2.Node) (msg : Message) :
    (ShrincsWotsSecurity.rawPrimitives hash).Hmsg r ShrincsMachine.publicSeed root
      (ShrincsBytes.unpack msg).toList =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.hmsg r ShrincsMachine.publicSeed root (ShrincsBytes.unpack msg).toList)))).extractLsb' 0 192) := by
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

theorem digest_value (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsBytes.unpack ((ShrincsSignDigestFrame.answer hash
      (ShrincsSignMessageHashExecution.randomizer hash (loaded sk msg))).extractLsb' 0 192) =
      (ShrincsWotsSecurity.rawPrimitives hash).Hmsg
        ((ShrincsWotsSecurity.rawPrimitives hash).PRFmsg (ShrincsCompact.randomizerSeed sk)
          ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList)
        ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (evalWithAnswerFn hash (ShrincsRawOracle.keygen ShrincsMachine.publicSeed sk)))
        (ShrincsBytes.unpack msg).toList := by
  have h := congrArg (fun q : Query => ShrincsBytes.unpack (n := 24) ((hash q).extractLsb' 0 192))
    (ShrincsSignRootRefinement.digest_query hash sk msg)
  rw [← raw_randomizer hash sk msg, ← raw_digest] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignPrefixRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignPrefixRefinement.randomizer_value
#print axioms ShrincsGolfCandidate.ShrincsSignPrefixRefinement.digest_value
