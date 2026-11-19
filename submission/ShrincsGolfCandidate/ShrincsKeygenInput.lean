import ShrincsGolfCandidate.ShrincsKeygenOutput
import ShrincsGolfCandidate.ShrincsLoading

/-! The compiled key generator reads the contract's exact secret seed. -/
namespace ShrincsGolfCandidate.ShrincsKeygenInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def loaded (sk : SecretKey) : MachineState := initialState ShrincsMachine.submission .keygen sk

theorem loaded_memory (sk : SecretKey) (addr : Word) :
    (loaded sk).getMem addr = (initialMachine.writeBytesAsWords 128#64 (bytes sk)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 128#64 (bytes sk)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]

theorem secret_word (sk : SecretKey) (i : Fin 4) :
    (loaded sk).getMem (BitVec.ofNat 64 (128+8*i.val)) = sk.extractLsb' (64*i.val) 64 := by
  rw [loaded_memory]
  exact ShrincsLoading.written_value sk i.val initialMachine 128 (by omega) (by decide)

theorem secret_words (sk : SecretKey) :
    (loaded sk).getMem 136#64 ++ (loaded sk).getMem 128#64 = sk.extractLsb' 0 128 := by
  have h0 : (loaded sk).getMem 128#64 = sk.extractLsb' 0 64 := secret_word sk ⟨0, by decide⟩
  have h1 : (loaded sk).getMem 136#64 = sk.extractLsb' 64 64 := secret_word sk ⟨1, by decide⟩
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

theorem secret_seed (sk : SecretKey) :
    ShrincsBytes.unpack ((loaded sk).getMem 136#64 ++ (loaded sk).getMem 128#64) =
      ShrincsCompact.secretSeed sk := by
  rw [secret_words]
  rfl

end ShrincsGolfCandidate.ShrincsKeygenInput
#print axioms ShrincsGolfCandidate.ShrincsKeygenInput.secret_seed
