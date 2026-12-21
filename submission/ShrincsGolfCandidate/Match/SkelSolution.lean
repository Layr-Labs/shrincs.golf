-- Modified 2026-12-20 (Yukon, kg3080: VM keygen re-encoded with header relayout + operand swaps, keygen 3,224 -> 3,080): keygen data 2,480 bytes, total 34,632.
-- Modified 2026-12-20: graft RKursatV 9,156 B verifier from accepted submission 979dcf0d (commit 21b6e26) onto graft-pr1048-kg.
-- Grafted PR 1048 VM keygen (bd94f7743153312816bc04e2306ae97dc3fce24d): keygen 3,224 + signer 22,396 + verifier 9,632 = 35,252 bytes.
-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): keygen and signer of PR 1043, verifier 2,224 code words + 736 data bytes (PR 1042); total 7,114 + 24,800 + 9,632 = 41,546 bytes.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll
namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine
abbrev SignerCode := Survive.Loop.Row.Final.Blocks
def SignerCode.bytes : Nat := 3080 + 22396 + 9156
open Survive Sr.UO.Retry in
theorem scheduled_extent (src : SignerCode) :
    (S54Kg.emuKeygenImage.code.length = 150 ∧
      S54Kg.emuKeygenImage.data.length = 2480) ∧
    (src.parts.image.code.length = 5131 ∧ src.parts.image.data.length = 1872) ∧
    (V21.Survive.verifyImage.code.length = 2089 ∧ V21.Survive.verifyImage.data.length = 800) := by
  have data : src.parts.image.data.length = 1872 :=
    (src.parts.base_addrs src.fits).2.2
  have size : src.parts.image.byteSize = 22396 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 5131 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 1872 =
        4 * 5131 + 1872 from size))
  exact ⟨⟨S54Kg.keygen_extent'.1, S54Kg.keygen_extent'.2.1⟩,
    ⟨code, data⟩,
    V21.Survive.verifyCode_length, V21.Survive.verifyDisk_length⟩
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
    (V21.verify_cycles_shared rfl) (by decide)
end ShrincsGolfCandidate.S2769.Draft
