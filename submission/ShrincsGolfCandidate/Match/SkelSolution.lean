-- Modified 2026-12-16 (Yukon, link D): verify change from Sikloon-btc PR 981 (6e7b0312) stacked with Yukon links A1 and A2; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link A1): never-executed nop padding removed; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- Boot-synthesized Verify + Sign + Keygen: Keygen (10,580 B), Sign (49,516 B), Verify (57,288 B). -/
def SignerCode.bytes : Nat := 10580 + 49516 + 57288

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (BootTop.bootKgImg.code.length = 2521 ∧
      BootTop.bootKgImg.data.length = 496) ∧
    (src.parts.image.code.length = 11319 ∧ src.parts.image.data.length = 4240) ∧
    (Survive.verifyImage.code.length = 10518 ∧ Survive.verifyImage.data.length = 15216) := by
  have kg_data : BootTop.bootKgImg.data.length = 496 := BootKg.data_length
  have kg_size : BootTop.bootKgImg.byteSize = 10580 := BootTop.bootKgImg_byteSize
  rw [Riscv.Image.byteSize, kg_data] at kg_size
  have kg_code : BootTop.bootKgImg.code.length = 2521 := by
    generalize BootTop.bootKgImg.code.length = n at kg_size ⊢; omega
  have sg_data : src.parts.image.data.length = 4240 := BootLz.lzStream_length
  have sg_size : src.parts.image.byteSize = 49516 := src.sign_byteSize
  rw [Riscv.Image.byteSize, sg_data] at sg_size
  have sg_code : src.parts.image.code.length = 11319 := by omega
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
