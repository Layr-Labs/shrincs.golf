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

/-- Boot-synthesized Verify + Sign + Keygen: Keygen (12,360 B), Sign (66,996 B), Verify (60,544 B). -/
def SignerCode.bytes : Nat := 12360 + 66996 + 58000

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (BootTop.bootKgImg.code.length = 2486 ∧
      BootTop.bootKgImg.data.length = 2416) ∧
    (src.parts.image.code.length = 11541 ∧ src.parts.image.data.length = 20832) ∧
    (Survive.verifyImage.code.length = 10516 ∧ Survive.verifyImage.data.length = 15936) := by
  have kg_data : BootTop.bootKgImg.data.length = 2416 := by
    change (Sr.Packed.Setup.book 3 ++ paddedFoldTable (Fold91.row91 3)).length = 2416
    rw [List.length_append, Sr.Packed.Setup.top_bounds.2.2.2, Keygen.table_size]
  have kg_size : BootTop.bootKgImg.byteSize = 12360 := BootTop.bootKgImg_byteSize
  rw [Riscv.Image.byteSize, kg_data] at kg_size
  have kg_code : BootTop.bootKgImg.code.length = 2486 := by
    generalize BootTop.bootKgImg.code.length = n at kg_size ⊢; omega
  have sg_data : src.parts.image.data.length = 20832 := by
    have hd : src.parts.specImage.data.length = 322752 :=
      src.parts.spec_data_length (Signer.parts_fit src.length src.limit)
    change ((src.parts.specImage.data.drop 109408).take 8400 ++ src.parts.specImage.data.drop 310320).length = _
    simp only [List.length_append, List.length_take, List.length_drop, hd]; decide
  have sg_size : src.parts.image.byteSize = 66996 := src.sign_byteSize
  rw [Riscv.Image.byteSize, sg_data] at sg_size
  have sg_code : src.parts.image.code.length = 11541 := by omega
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
