import ShrincsGolfCandidate.Match.Machine.CompressionProofs
import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.S2795.Machine.Rod

/-!
This is an *image-to-encoding bridge*, not a machine-execution or cycle proof.
It identifies the 912 exact bytes that the modified verifier embeds with the
privately kernel-verified compressed encoding and checks the original decoded
tables. All code uses the exact candidate image, not the public baseline image.
-/

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine

/-- The actual staged 912-byte verify image contains exactly the
    compressed bytes whose inverse tables were proved in CompressionProofs. -/
theorem fast_image_data_exact_encoding :
    vfRawData = ClosedLoop.compactData := by
  decide +kernel

theorem fast_image_data_length : vfRawData.length = 912 := by
  rw [fast_image_data_exact_encoding]
  exact ClosedLoop.compact_length

theorem fast_image_decoded_tables_exact :
    ClosedLoop.allExpanded = r0Bytes ++ r1Bytes ++ r14Bytes ++ mtBytes ++ roBytes :=
  ClosedLoop.all_expanded_exact


/-- The changed image is based at the aligned 912-byte address, not the original base. -/
theorem fast_initial_data_base : dataBase verifyImage = 0xfffc70 :=
  dataBase_verify

/-- Exact modified machine-image dimensions. -/
theorem fast_verifier_image_size : verifyImage.byteSize = 7568 :=
  verify_byteSize

theorem fast_decoder_code_words : CODE_vf_boot.length = 206 := by
  decide +kernel

/-- Logical decoded table size differs from stored encoding size. -/
theorem fast_logical_table_size : ClosedLoop.allExpanded.length = 2448 :=
  ClosedLoop.all_expanded_length


/-- Restores the true initial machine-state identity for the compact verifier.
    The public Rod.lean proof uses the obsolete base 0xfff670 and 2448 raw bytes;
    the new verifier initializes 912 compressed bytes at 0xfffc70 instead. -/
theorem fast_initial_machine_state
    (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState vfSub .verify (msg, pk, sig) =
      ((((RodInit.dataSt 0xfffc70 vfRawData).writeBytesAsWords
        (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords
        (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
        (BitVec.ofNat 64 80) (bytes sig)).setReg
        .x2 (BitVec.ofNat 64 0xfffc70) := by
  have h : initialState vfSub .verify (msg, pk, sig) =
      ((((initialMachine.writeBytesAsWords
        (BitVec.ofNat 64 (dataBase verifyImage)) vfRawData).writeBytesAsWords
        (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords
        (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
        (BitVec.ofNat 64 80) (bytes sig)).setReg
        .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, fast_initial_data_base]

/-- Exact numeric budget remaining after a hypothetical 13665-instruction
    decoder overhead. The machine-step lemma itself remains OPEN. -/
theorem fast_numeric_budget :
    130 * 2262 + (58000 + 30000 + 42000 + 110000 + 1700 + 1500 + 13665) ≤ 551600 := by
  decide

theorem fast_numeric_slack :
    551600 - (130 * 2262 + (58000 + 30000 + 42000 + 110000 + 1700 + 1500 + 13665)) = 675 := by
  decide

end ShrincsGolfCandidate.S2769.Machine
