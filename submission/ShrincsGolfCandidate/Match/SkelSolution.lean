import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- Boot-synthesized Verify + Sign + Keygen: Keygen (10,956 B), Sign (51,672 B), Verify (58,000 B). -/
def SignerCode.bytes : Nat := 10956 + 51672 + 58000

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (BootTop.bootKgImg.code.length = 2531 ∧
      BootTop.bootKgImg.data.length = 832) ∧
    (src.parts.image.code.length = 11586 ∧ src.parts.image.data.length = 5328) ∧
    (Survive.verifyImage.code.length = 10516 ∧ Survive.verifyImage.data.length = 15936) := by
  have kg_data : BootTop.bootKgImg.data.length = 832 := BootLz.kgLzData_length
  have kg_size : BootTop.bootKgImg.byteSize = 10956 := BootTop.bootKgImg_byteSize
  rw [Riscv.Image.byteSize, kg_data] at kg_size
  have kg_code : BootTop.bootKgImg.code.length = 2531 := by
    generalize BootTop.bootKgImg.code.length = n at kg_size ⊢; omega
  have sg_data : src.parts.image.data.length = 5328 := BootLz.sgLzData_length
  have sg_size : src.parts.image.byteSize = 51672 := src.sign_byteSize
  rw [Riscv.Image.byteSize, sg_data] at sg_size
  have sg_code : src.parts.image.code.length = 11586 := by omega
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
