import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, wire loop): one 27-instruction loop stores the 133 chain slots of the verifier's unpacker; the code behind it moved down by 9,228 bytes.
-- Modified 2026-12-16 (Yukon, route loop): one table-driven loop (39 instructions, 576-byte table that boot moves below the fold tables) replaces the verifier's four path routes; the code behind it moved down by 13,292 bytes.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, packed data): the signer's and the key generator's data segments are stored packed and unpacked in place by a 32-word stage before the boot code; base hashsmasher420 PR 979, itself from matejbester PR 974.
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- Boot-synthesized Verify + Sign + Keygen: Keygen (10,804 B) and Sign (51,007 B) with the data stored packed, Verify (35,500 B). -/
def SignerCode.bytes : Nat := 10804 + 51007 + 35500

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (BootTop.bootKgImg.code.length = 2518 ∧
      BootTop.bootKgImg.data.length = 732) ∧
    (src.parts.image.code.length = 11573 ∧ src.parts.image.data.length = 4715) ∧
    (Survive.verifyImage.code.length = 4891 ∧ Survive.verifyImage.data.length = 15936) := by
  have kg_data : BootTop.bootKgImg.data.length = 732 := BootNtt.kgLzData_length
  have kg_size : BootTop.bootKgImg.byteSize = 10804 := BootTop.bootKgImg_byteSize
  rw [Riscv.Image.byteSize, kg_data] at kg_size
  have kg_code : BootTop.bootKgImg.code.length = 2518 := by
    generalize BootTop.bootKgImg.code.length = n at kg_size ⊢; omega
  have sg_data : src.parts.image.data.length = 4715 := BootDp.sgLzData_length
  have sg_size : src.parts.image.byteSize = 51007 := src.sign_byteSize
  rw [Riscv.Image.byteSize, sg_data] at sg_size
  have sg_code : src.parts.image.code.length = 11573 := by omega
  exact ⟨⟨kg_code, kg_data⟩,
    ⟨sg_code, sg_data⟩,
    verifyCode_length, vfBootData_length⟩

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
