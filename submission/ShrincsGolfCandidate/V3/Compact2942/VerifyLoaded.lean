import ShrincsGolfCandidate.V3.Compact2942.VerifyPacket
import ShrincsGolfCandidate.V3.Compact2942.VerifyTailLoader
import ShrincsGolfCandidate.V3.Compact2942.Views
namespace ShrincsGolfCandidate.V3.Compact2942.VerifyLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
open VerifyTail

theorem msgWord (m : Message) (pk : PublicKey) (b : Wire.Short) (i : Fin 4) :
    (loaded m pk b).getMem (BitVec.ofNat 64 (0x30 + 8*i.val)) = m.extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  rw [short_eq,loader,MachineState.getMem_setReg]
  have hsig : 128+8*(bytes b).length < 2^64 := by rw [bytes_length];decide
  have hpk : 32+8*(bytes pk).length < 2^64 := by rw [bytes_length];decide
  refine (written_frame _ _ 128 (0x30+8*i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  unfold pre
  refine (written_frame _ _ 32 (0x30+8*i.val) hpk (by omega) (Or.inr (by rw [bytes_length];omega))).trans ?_
  rw [show 64*i.val=8*(8*i.val) by omega]
  exact written_value 32 m 48 (8*i.val) initialMachine (by decide) (by omega) (by omega)

theorem inputs (m : Message) (pk : PublicKey) (b : Wire.Short) :
    VerifyPacket.InputWords (loaded m pk b) m (Views.randomizer (Wire.compactView b).lowNodes) := by
  refine ⟨?_,?_,msgWord m pk b 0,msgWord m pk b 1,msgWord m pk b 2,msgWord m pk b 3⟩
  · rw [show (loaded m pk b).getMem 0x80=b.extractLsb' 0 64 from short_word m pk b 0 (by decide) (by decide)]
    change b.extractLsb' 0 64=(b.extractLsb' 0 23296).extractLsb' 0 64
    rw [extract_extract _ _ _ _ _ (by decide)]
  · rw [show (loaded m pk b).getMem 0x88=b.extractLsb' 64 64 from short_word m pk b 8 (by decide) (by decide)]
    change b.extractLsb' 64 64=(b.extractLsb' 0 23296).extractLsb' 64 64
    rw [extract_extract _ _ _ _ _ (by decide)]
end ShrincsGolfCandidate.V3.Compact2942.VerifyLoaded
