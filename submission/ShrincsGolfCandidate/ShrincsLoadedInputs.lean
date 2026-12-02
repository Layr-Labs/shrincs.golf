import ShrincsGolfCandidate.ShrincsLoading
import ShrincsGolfCandidate.ShrincsVerifyEntry

/-!
# Verifier input memory

The three loaded buffers preserve one another. The digest prefix therefore
reads the exact message, public root, and first 16 signature bytes supplied to
the contract, independently of every other input bit.
-/

namespace ShrincsGolfCandidate.ShrincsLoadedInputs
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsLoading

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def loaded (message : Message) (pk : PublicKey) (signature : Bytes 5776) : MachineState :=
  initialState ShrincsMachine.submission .verify (message, pk, signature)

theorem loaded_memory (message : Message) (pk : PublicKey) (signature : Bytes 5776) (addr : Word) :
    (loaded message pk signature).getMem addr =
      (((initialMachine.writeBytesAsWords 192#64 (bytes message)).writeBytesAsWords
        160#64 (bytes pk)).writeBytesAsWords 224#64 (bytes signature)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords _ []).writeBytesAsWords
    192#64 (bytes message)).writeBytesAsWords 160#64 (bytes pk)
    |>.writeBytesAsWords 224#64 (bytes signature)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]

theorem root_word (message : Message) (pk : PublicKey) (signature : Bytes 5776) (i : Fin 2) :
    (loaded message pk signature).getMem (BitVec.ofNat 64 (160 + 8 * i.val)) =
      pk.extractLsb' (64 * i.val) 64 := by
  rw [loaded_memory]
  rw [write_outside (bytes signature) _ 224 (160 + 8 * i.val)
    (by simp [bytes]) (by omega) (Or.inl (by omega))]
  exact written_value pk i.val _ 160 (by omega) (by decide)

theorem message_word (message : Message) (pk : PublicKey) (signature : Bytes 5776) (i : Fin 4) :
    (loaded message pk signature).getMem (BitVec.ofNat 64 (192 + 8 * i.val)) =
      message.extractLsb' (64 * i.val) 64 := by
  rw [loaded_memory]
  rw [write_outside (bytes signature) _ 224 (192 + 8 * i.val)
    (by simp [bytes]) (by omega) (Or.inl (by omega))]
  rw [write_outside (bytes pk) _ 160 (192 + 8 * i.val)
    (by simp [bytes]) (by omega) (Or.inr (by simp [bytes]; omega))]
  exact written_value message i.val _ 192 (by omega) (by decide)

theorem randomizer_word (message : Message) (pk : PublicKey) (signature : Bytes 5776) (i : Fin 2) :
    (loaded message pk signature).getMem (BitVec.ofNat 64 (224 + 8 * i.val)) =
      signature.extractLsb' (64 * i.val) 64 := by
  rw [loaded_memory]
  exact written_value signature i.val _ 224 (by omega) (by decide)

/-- The symbolic frame payload is exactly the supplied inputs in wire order. -/
theorem payload_loaded (message : Message) (pk : PublicKey) (signature : Bytes 5776) :
    ShrincsVerifyEntry.payload (loaded message pk signature) =
      message ++ pk ++ 0x2f2e2d2c2b2a29282726252423222120#128 ++
        signature.extractLsb' 0 128 := by
  unfold ShrincsVerifyEntry.payload
  change
    ((loaded message pk signature).getMem 216#64 ++
      (loaded message pk signature).getMem 208#64 ++
      (loaded message pk signature).getMem 200#64 ++
      (loaded message pk signature).getMem 192#64) ++
    ((loaded message pk signature).getMem 168#64 ++
      (loaded message pk signature).getMem 160#64) ++
    0x2f2e2d2c2b2a29282726252423222120#128 ++ ((loaded message pk signature).getMem 232#64 ++
      (loaded message pk signature).getMem 224#64) = _
  have hm0 : (loaded message pk signature).getMem 192#64 =
      message.extractLsb' 0 64 := message_word message pk signature ⟨0, by decide⟩
  have hm1 : (loaded message pk signature).getMem 200#64 =
      message.extractLsb' 64 64 := message_word message pk signature ⟨1, by decide⟩
  have hm2 : (loaded message pk signature).getMem 208#64 =
      message.extractLsb' 128 64 := message_word message pk signature ⟨2, by decide⟩
  have hm3 : (loaded message pk signature).getMem 216#64 =
      message.extractLsb' 192 64 := message_word message pk signature ⟨3, by decide⟩
  have hp0 : (loaded message pk signature).getMem 160#64 =
      pk.extractLsb' 0 64 := root_word message pk signature ⟨0, by decide⟩
  have hp1 : (loaded message pk signature).getMem 168#64 =
      pk.extractLsb' 64 64 := root_word message pk signature ⟨1, by decide⟩
  have hr0 : (loaded message pk signature).getMem 224#64 =
      signature.extractLsb' 0 64 := randomizer_word message pk signature ⟨0, by decide⟩
  have hr1 : (loaded message pk signature).getMem 232#64 =
      signature.extractLsb' 64 64 := randomizer_word message pk signature ⟨1, by decide⟩
  rw [hm0, hm1, hm2, hm3, hp0, hp1, hr0, hr1]
  simp (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self]

/-- The fresh stack above the loaded inputs is still zero. -/
theorem zero_frame (message : Message) (pk : PublicKey) (signature : Bytes 5776) :
    ShrincsVerifyEntry.ZeroFrame (loaded message pk signature) := by
  intro k hk
  rw [loaded_memory]
  rw [write_outside (bytes signature) _ 224 (16776424 + 8 * k)
    (by simp [bytes]) (by omega) (Or.inr (by simp [bytes]; omega))]
  rw [write_outside (bytes pk) _ 160 (16776424 + 8 * k)
    (by simp [bytes]) (by omega) (Or.inr (by simp [bytes]; omega))]
  rw [write_outside (bytes message) _ 192 (16776424 + 8 * k)
    (by simp [bytes]) (by omega) (Or.inr (by simp [bytes]; omega))]
  rfl

def inputQuery (message : Message) (pk : PublicKey) (signature : Bytes 5776) : Query :=
  ShrincsOracleWire.encode (n := 80) 3
    (message ++ pk ++ 0x2f2e2d2c2b2a29282726252423222120#128 ++ signature.extractLsb' 0 128)

theorem query_loaded (message : Message) (pk : PublicKey) (signature : Bytes 5776) :
    ShrincsVerifyEntry.digestQuery (loaded message pk signature) = inputQuery message pk signature := by
  unfold ShrincsVerifyEntry.digestQuery inputQuery
  rw [payload_loaded]

/-- First HASH request expressed directly in submission inputs, with exact
charges and an arbitrary continuation. -/
theorem execute_inputs (message : Message) (pk : PublicKey) (signature : Bytes 5776) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 596) (loaded message pk signature) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (inputQuery message pk signature)
      (fun r : Execution => r.charge 1195 2) <$>
        execute ShrincsMachine.verifyImage fuel
          (writeHash (ShrincsVerifyEntry.prepare.res.toState (loaded message pk signature)) answer)) := by
  have h := ShrincsVerifyEntry.initial_execute_digest (message, pk, signature)
    (zero_frame message pk signature) fuel
  have q := query_loaded message pk signature
  change ShrincsVerifyEntry.digestQuery
      (initialState ShrincsMachine.submission .verify (message, pk, signature)) =
    inputQuery message pk signature at q
  rw [q] at h
  exact h

end ShrincsGolfCandidate.ShrincsLoadedInputs

#print axioms ShrincsGolfCandidate.ShrincsLoadedInputs.execute_inputs
