import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyGuard
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireNodes
namespace ShrincsGolfCandidate.Sparse2928.PublicPadding
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option exponentiation.threshold 30000
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

/-- The internal 2,928-byte wire in memory, at the point where the loader hands over to the
    original program: `a0` already holds the message address and the next instruction is the jump
    back to the second original instruction. `Images.submission` only supplies the layout here;
    the machine reaches this state from the transmitted signature (`loaded_public`). -/
abbrev start (m : Message) (pk : PublicKey) (w : Wire.Signature) :=
  ((initialState Images.submission .verify (m,pk,w)).setReg .x10 48).setPC 0x272c

theorem last_word (m : Message) (pk : PublicKey) (w : Wire.Signature) :
    (start m pk w).getMem 3000=w.extractLsb' 23360 64 := by
  exact written_value 2928 w 80 2920 _ (by decide) (by decide) (by decide)

theorem bad_byte (b : BitVec 8) : BitVec.ult (63#64) (b.zeroExtend 64)=true ↔ b.extractLsb' 6 2≠0 := by
  have allBytes : ∀ v : Fin 256, let x : BitVec 8 := ⟨v⟩
      BitVec.ult (63 : Word) (x.zeroExtend 64)=true ↔ x.extractLsb' 6 2≠0 := by decide +kernel
  exact allBytes b.toFin

theorem padding (m : Message) (pk : PublicKey) (w : Wire.Signature) :
    VerifyGuard.invalid (start m pk w)=true ↔ Wire.decode w=none := by
  unfold VerifyGuard.invalid VerifyGuard.finalByte
  rw [last_word]
  change BitVec.ult (63#64) ((extractByte (w.extractLsb' 23360 64) 7).zeroExtend 64)=true ↔ _
  rw [bad_byte,Wire.decode_none_iff]
  have byte_eq (x : Word) : extractByte x 7=x.extractLsb' 56 8 := rfl
  rw [byte_eq,RvCommon.extract_extract _ _ _ _ _ (by decide),RvCommon.extract_extract _ _ _ _ _ (by decide)]

theorem rejected (m : Message) (pk : PublicKey) (w : Wire.Signature) (bad : Wire.decode w=none) :
    ∃ k c t, Steps Images.verifyImage (start m pk w) k c t ∧ k≤64 ∧ c≤64 ∧
      fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 :=
  VerifyGuard.rejected _ rfl rfl rfl ((padding m pk w).mpr bad)

end ShrincsGolfCandidate.Sparse2928.PublicPadding
#print axioms ShrincsGolfCandidate.Sparse2928.PublicPadding.rejected
