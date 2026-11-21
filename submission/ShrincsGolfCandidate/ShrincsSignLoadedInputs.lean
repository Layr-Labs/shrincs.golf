import ShrincsGolfCandidate.ShrincsSignInputTree
import ShrincsGolfCandidate.ShrincsSignRandomizerQuery
import ShrincsGolfCandidate.ShrincsLoading

/-! The signer's private randomizer uses the contract's exact secret and message. -/
namespace ShrincsGolfCandidate.ShrincsSignLoadedInputs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsLoading
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 100000

def loaded (sk : SecretKey) (msg : Message) : MachineState :=
  initialState ShrincsMachine.submission .sign (sk, msg)


theorem loaded_memory (sk : SecretKey) (msg : Message) (addr : Word) :
    (loaded sk msg).getMem addr =
      ((initialMachine.writeBytesAsWords 128#64 (bytes sk)).writeBytesAsWords
        192#64 (bytes msg)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords 16777216#64 []).writeBytesAsWords
    128#64 (bytes sk)).writeBytesAsWords 192#64 (bytes msg)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]


theorem secret_word (sk : SecretKey) (msg : Message) (i : Fin 4) :
    (loaded sk msg).getMem (BitVec.ofNat 64 (128+8*i.val)) = sk.extractLsb' (64*i.val) 64 := by
  rw [loaded_memory, write_outside (bytes msg) _ 192 (128+8*i.val)
    (by simp [bytes]) (by omega) (Or.inl (by omega))]
  exact written_value sk i.val _ 128 (by omega) (by decide)


theorem message_word (sk : SecretKey) (msg : Message) (i : Fin 4) :
    (loaded sk msg).getMem (BitVec.ofNat 64 (192+8*i.val)) = msg.extractLsb' (64*i.val) 64 := by
  rw [loaded_memory]
  exact written_value msg i.val _ 192 (by omega) (by decide)


theorem loaded_key (sk : SecretKey) (msg : Message) :
    ShrincsSignRandomizerQuery.key (loaded sk msg) = sk.extractLsb' 128 128 := by
  have h0 : (loaded sk msg).getMem 144#64 = sk.extractLsb' 128 64 := secret_word sk msg ⟨2, by decide⟩
  have h1 : (loaded sk msg).getMem 152#64 = sk.extractLsb' 192 64 := secret_word sk msg ⟨3, by decide⟩
  change (loaded sk msg).getMem 152#64 ++ (loaded sk msg).getMem 144#64 =
    sk.extractLsb' 128 128
  rw [h0, h1,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]


theorem loaded_message (sk : SecretKey) (msg : Message) :
    ShrincsSignRandomizerQuery.message (loaded sk msg) = msg := by
  have h0 : (loaded sk msg).getMem 192#64 = msg.extractLsb' 0 64 := message_word sk msg ⟨0, by decide⟩
  have h1 : (loaded sk msg).getMem 200#64 = msg.extractLsb' 64 64 := message_word sk msg ⟨1, by decide⟩
  have h2 : (loaded sk msg).getMem 208#64 = msg.extractLsb' 128 64 := message_word sk msg ⟨2, by decide⟩
  have h3 : (loaded sk msg).getMem 216#64 = msg.extractLsb' 192 64 := message_word sk msg ⟨3, by decide⟩
  change (loaded sk msg).getMem 216#64 ++ (loaded sk msg).getMem 208#64 ++
    (loaded sk msg).getMem 200#64 ++ (loaded sk msg).getMem 192#64 = msg
  rw [h0, h1, h2, h3]
  simp (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self]


theorem root_key (hash : Hash) (s : MachineState) :
    ShrincsSignRandomizerQuery.key (ShrincsSignRootExecution.result hash s) =
      ShrincsSignRandomizerQuery.key s := by
  have h := congrArg₂ (fun hi lo : Word => hi ++ lo)
    (ShrincsSignInputTree.root hash s 152 (by decide))
    (ShrincsSignInputTree.root hash s 144 (by decide))
  exact h


theorem root_message (hash : Hash) (s : MachineState) :
    ShrincsSignRandomizerQuery.message (ShrincsSignRootExecution.result hash s) =
      ShrincsSignRandomizerQuery.message s := by
  have h32 := congrArg₂ (fun hi lo : Word => hi ++ lo)
    (ShrincsSignInputTree.root hash s 216 (by decide))
    (ShrincsSignInputTree.root hash s 208 (by decide))
  have h321 := congrArg₂ BitVec.append h32 (ShrincsSignInputTree.root hash s 200 (by decide))
  have h := congrArg₂ BitVec.append h321 (ShrincsSignInputTree.root hash s 192 (by decide))
  exact h


theorem randomizer_query (hash : Hash) (sk : SecretKey) (msg : Message) :
    hashInput (ShrincsSignRandomizerFrame.prepare.res.toState
      (ShrincsSignRootExecution.result hash (loaded sk msg))) =
      ShrincsRawOracle.request (.prfmsg (ShrincsCompact.randomizerSeed sk)
        ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList) := by
  have hk := (root_key hash (loaded sk msg)).trans (loaded_key sk msg)
  have hm := (root_message hash (loaded sk msg)).trans (loaded_message sk msg)
  have h := congrArg₂ (fun (key : Bytes 16) (message : Message) =>
    ShrincsRawOracle.request (.prfmsg (ShrincsBytes.unpack key) ShrincsCompact.zeroRandomizer
      (ShrincsBytes.unpack message).toList)) hk hm
  exact (ShrincsSignRandomizerQuery.query (ShrincsSignRootExecution.result hash (loaded sk msg))).trans h

theorem answer_eq (hash : Hash) (s : MachineState) :
    ShrincsSignRandomizerFrame.answer hash s =
      hash (hashInput (ShrincsSignRandomizerFrame.prepare.res.toState s)) := rfl


theorem randomizer_answer (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsSignRandomizerFrame.answer hash (ShrincsSignRootExecution.result hash (loaded sk msg)) =
      hash (ShrincsRawOracle.request (.prfmsg (ShrincsCompact.randomizerSeed sk)
        ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack msg).toList)) :=
  (answer_eq hash (ShrincsSignRootExecution.result hash (loaded sk msg))).trans
    (congrArg (fun q : Query => hash q) (randomizer_query hash sk msg))

end ShrincsGolfCandidate.ShrincsSignLoadedInputs
#print axioms ShrincsGolfCandidate.ShrincsSignLoadedInputs.randomizer_answer
