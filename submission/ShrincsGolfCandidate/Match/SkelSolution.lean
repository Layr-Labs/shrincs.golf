-- Modified 2026-12-16 (Yukon, link K): keygen builds Ntt.data at startup; base PiHiker PR 976 (7b5fbba9), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Count the 12,382 signer words and the final program sizes. Count a single 74,616-byte transform table in each of key generation and signing. Update the exact image byte totals.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- Padding fixes every entry point through the 942-word packer at 0xc2c0. -/
def SignerCode.bytes : Nat := 11976 + 179080 + 113432

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    ((Keygen.program Keygen.continuation).code.length = 2390 ∧
      (Keygen.program Keygen.continuation).data.length = 2416) ∧
    (src.parts.image.code.length = 12382 ∧ src.parts.image.data.length = 129552) ∧
    (Survive.verifyImage.code.length = 15850 ∧ Survive.verifyImage.data.length = 50032) := by
  have data : src.parts.image.data.length = 129552 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (([] ++ Lower.books) ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append, List.length_replicate, List.length_nil,
      Lower.books_length, Ntt.data_length, fTables_length, verifyData_length,
      show offerBytes.length = 32 from rfl]
  have size : src.parts.image.byteSize = 179080 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 12382 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 129552 =
        4 * 12382 + 129552 from size))
  exact ⟨⟨Keygen.keygen_extent.1, Keygen.keygen_extent.2.1⟩,
    ⟨code, data⟩,
    verifyCode_length, verifyData_length⟩

theorem scheduled_bytes (sub : Submission) (h : sub.image = Survive.images69) :
    (sub.image .keygen).byteSize + (sub.image .sign).byteSize +
      (sub.image .verify).byteSize = SignerCode.bytes := by
  rw [h]
  exact Survive.algorithm_bytes

set_option maxRecDepth 8000 in
theorem certificate_of_open
    (ideal_secure_j9 : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
      (sizes := Red.Sizes69) Red.idealProgram) :
    ShrincsGolf.Certificate Survive.submission69 550800 :=
  SearchP.certificateP ideal_secure_j9 Survive.admission69 Survive.programs_ok
    (verify_cycles_shared rfl) (by decide)

end ShrincsGolfCandidate.S2769.Draft
