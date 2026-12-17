-- Modified 2026-12-17 (Yukon, link W2b): verifier fold indices and dictionary decoded from a packed tape at start-up, after ty-perbole's PR 1006 (submission d31e404c); base Yukon link W2a on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link V2): one shared verifier path route with a three-parameter decoder (path code 204 -> 142 words; helpers, fold and boot down 0xf8), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link V1 on U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U2 = our T1): verifier row-call block as counted loops; base Yukon link U1 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): signer 6,867 code words and 3,069 data bytes (30,537 bytes); total 52,486 bytes.
-- Modified 2026-12-17 (Yukon, verifier rank tables generated at start-up): verifier 3,014 code words and 2,512 data bytes (14,568 bytes); total 52,553 bytes.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): signer 6,895 code words and 3,024 data bytes (30,604 bytes).
-- Modified 2026-12-17 (Yukon, keygen of PR 998 on the two-pass start-up): key generator 1,752 words + 373 bytes from RKursatV's PR 998; A = 55,001.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): signer 6,839 code words and 4,384 data bytes (31,740 bytes).
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier is 50 words shorter (15,880 bytes); total 58,268 bytes.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier is 164 words shorter (16,080 bytes); total 58,468 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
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

/-- The 423-word packer at 0x7174 ends where the signer loader starts. -/
def SignerCode.bytes : Nat := 7381 + 30309 + 11104

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    ((Keygen.program Keygen.continuation).code.length = 1752 ∧
      (Keygen.program Keygen.continuation).data.length = 373) ∧
    (src.parts.image.code.length = 6810 ∧ src.parts.image.data.length = 3069) ∧
    (Survive.verifyImage.code.length = 2332 ∧ Survive.verifyImage.data.length = 1776) := by
  have data : src.parts.image.data.length = 3069 :=
    (src.parts.base_addrs (Signer.parts_fit src.length src.limit)).2.2
  have size : src.parts.image.byteSize = 30309 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 6810 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 3069 =
        4 * 6810 + 3069 from size))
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
