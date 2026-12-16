-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
-- Modified 2026-12-16 (Yukon, S2754 link 1): duplicate DP table removed; base matejbester PR 974 (92c84d21) via Yukon link 0.
-- Modified 2026-12-16 (Yukon, S2754 link 2): sign nop padding removed; base matejbester PR 974 (92c84d21) via Yukon links 0-1.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- The opening routines sit back to back after twins; the 942-word packer is at 0x10b48. -/
def SignerCode.bytes : Nat := 120840 + 361332 + 226792

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    ((Keygen.program Keygen.continuation).code.length = 2254 ∧
      (Keygen.program Keygen.continuation).data.length = 111824) ∧
    (src.parts.image.code.length = 20909 ∧ src.parts.image.data.length = 277696) ∧
    (Survive.verifyImage.code.length = 15850 ∧ Survive.verifyImage.data.length = 163392) := by
  have data : src.parts.image.data.length = 277696 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (([] ++ Lower.books) ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append, List.length_replicate, List.length_nil,
      Lower.books_length, Ntt.data_length, fTables_length, verifyData_length,
      show offerBytes.length = 32 from rfl]
  have size : src.parts.image.byteSize = 361332 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 20909 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 277696 =
        4 * 20909 + 277696 from size))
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
