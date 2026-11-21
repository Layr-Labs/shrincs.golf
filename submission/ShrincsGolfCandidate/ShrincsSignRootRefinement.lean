import ShrincsGolfCandidate.ShrincsSignTreeRefinement
import ShrincsGolfCandidate.ShrincsSignPrefixValues
import ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
/-! The signing root and message-hash prefix agree with the reference key and message. -/
namespace ShrincsGolfCandidate.ShrincsSignRootRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainResult (seed)
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignTreeIndices (baseAddress)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem loaded_seed (sk : SecretKey) (msg : Message) :
    seed (loaded sk msg) = ShrincsCompact.secretSeed sk := by
  have h0 : (loaded sk msg).getMem 128#64 = sk.extractLsb' 0 64 :=
    ShrincsSignLoadedInputs.secret_word sk msg ⟨0,by decide⟩
  have h1 : (loaded sk msg).getMem 136#64 = sk.extractLsb' 64 64 :=
    ShrincsSignLoadedInputs.secret_word sk msg ⟨1,by decide⟩
  have hbits : (loaded sk msg).getMem 136#64 ++ (loaded sk msg).getMem 128#64 =
      sk.extractLsb' 0 128 := by
    rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) hbits

theorem entry_seed (sk : SecretKey) (msg : Message) :
    seed (ShrincsSignEntry.setup.res.toState (loaded sk msg)) = ShrincsCompact.secretSeed sk := by
  have hs : seed (ShrincsSignEntry.setup.res.toState (loaded sk msg)) = seed (loaded sk msg) := by
    unfold seed
    rw [ShrincsSignInputTree.setup _ 136#64 (by decide), ShrincsSignInputTree.setup _ 128#64 (by decide)]
  exact hs.trans (loaded_seed sk msg)

theorem root_node (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsBytes.unpack (ShrincsForsAuthStep.currentNode (ShrincsSignRootExecution.result hash (loaded sk msg))) =
      SLHDSA.xmssRoot (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsCompact.secretSeed sk)
        ShrincsMachine.publicSeed (baseAddress 4 0) := by
  have h := ShrincsSignTreeRefinement.tree_node hash 9 0 (by decide)
    (ShrincsSignEntry.setup.res.toState (loaded sk msg)) 4 0 rfl rfl 0 (by decide) rfl
  rw [entry_seed, ShrincsSignTreeRefinement.reference_node] at h
  rw [SLHDSA.xmssRoot_eq_node]
  exact h

theorem root_keygen (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsForsAuthStep.currentNode (ShrincsSignRootExecution.result hash (loaded sk msg)) =
      evalWithAnswerFn hash (ShrincsRawOracle.keygen ShrincsMachine.publicSeed sk) := by
  have h := congrArg ShrincsBytes.pack (root_node hash sk msg)
  rw [ShrincsBytes.pack_unpack] at h
  exact h.trans (ShrincsKeygenReferenceRoot.keygen_root hash ShrincsMachine.publicSeed sk).symm

theorem digest_query (hash : Hash) (sk : SecretKey) (msg : Message) :
    hashInput (ShrincsSignDigestFrame.prepare.res.toState
      (ShrincsSignMessageHashExecution.randomizer hash (loaded sk msg))) =
      ShrincsRawOracle.request (.publicHash (.hmsg
        (ShrincsBytes.unpack ((hash (ShrincsRawOracle.request
          (.prfmsg (ShrincsCompact.randomizerSeed sk) ShrincsCompact.zeroRandomizer
            (ShrincsBytes.unpack msg).toList))).extractLsb' 0 128))
        ShrincsMachine.publicSeed
        (ShrincsBytes.unpack (evalWithAnswerFn hash (ShrincsRawOracle.keygen ShrincsMachine.publicSeed sk)))
        (ShrincsBytes.unpack msg).toList)) := by
  rw [ShrincsSignPrefixValues.digest_query, root_keygen]

end ShrincsGolfCandidate.ShrincsSignRootRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignRootRefinement.root_node
#print axioms ShrincsGolfCandidate.ShrincsSignRootRefinement.digest_query
