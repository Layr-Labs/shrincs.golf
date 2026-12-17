-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- The 136-word generator from @prasincs PR 978 runs in both images.
-- The signer also rebuilds 34,096 bytes of reflected DP data using 118 words.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- The 942-word packer at 0x72b4 ends where the signer loader starts. -/
def SignerCode.bytes : Nat := 10628 + 37184 + 22432

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    ((Keygen.program Keygen.continuation).code.length = 2433 ∧
      (Keygen.program Keygen.continuation).data.length = 896) ∧
    (src.parts.image.code.length = 7584 ∧ src.parts.image.data.length = 6848) ∧
    (Survive.verifyImage.code.length = 4596 ∧ Survive.verifyImage.data.length = 4048) := by
  have data : src.parts.image.data.length = 6848 :=
    (src.parts.base_addrs (Signer.parts_fit src.length src.limit)).2.2
  have size : src.parts.image.byteSize = 37184 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 7584 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 6848 =
        4 * 7584 + 6848 from size))
  exact ⟨⟨Keygen.keygen_extent.1, Keygen.keygen_extent.2.1⟩,
    ⟨code, data⟩,
    verifyCode_length, verifyDisk_length⟩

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
