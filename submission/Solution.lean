-- Modified 2026-12-24. Use the VM-hosted key generator (3,096 bytes; hashsmasher420 3d223292, re-encoded in yukonautominer f43c60f9 / hashsmasher420 05b0b374, wired to the 2,753 line in prasincs 1f14594c S54KgMerged) on the images of sean-regents 1cf8b23e; total 47,440 bytes.
-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- Modified 2026-12-24. Move the linear part of the signer boot stage (162 words) from the appended extension into the 173-word NOP run of Mid.Pack.core at 0x78e0; signer 31,496 bytes, instruction count unchanged; total 46,328 bytes.
-- Modified 2026-12-23. Derived from matejbester PR 1092, based on kasimir47 PR 1071.
-- Shorten the stored zero suffix of both images and prove equality of all three runs.
-- Modified 2026-12-18 by Kasimir. Count the paired 2753-byte format with 7340, 193672 and 100372 program bytes.
-- Modified 2026-12-17. Count 1743 code words and 368 data bytes for the key generator from nakpolatpublic-creator PR 1013.
-- Modified 2026-12-17. The fold from yukonautominer PR 1012 saves 70 words. The verifier now has 2256 code words and 1296 data bytes.
-- Modified 2026-12-17. Count the 2326 instruction words and 1296 data bytes of the verifier with generated fold tables.
-- Modified 2026-12-17. Place the PR 1008 fold generator in the conversion gap at 0x156c and remove 28 appended words.
-- Modified 2026-12-17. Reuse the unpacker's memory limit for the stack base in the PR 998 key generator from Sikloon-btc PR 1008.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): total 49,509 bytes.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): total 50,821 bytes.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- The images use 7340 keygen bytes, 29328 signer bytes and 10320 verifier bytes for a total of 46988.
-- Earlier image bytes: keygen 7,988, signer 32,732, verifier 16,576, total 57,296. Earlier size comments below document predecessor images.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Share keygen loops and relocate the subsequent code. Based on the observation in Sikloon-btc PR 991.
-- Modified 2026-12-16. Share the keygen setup constant and reuse zero bytes in the unpacking region.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier is 122 words shorter (17,784 bytes); total 63,225 bytes.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier is 210 words shorter (18,272 bytes); total 63,713 bytes.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier is 250 words shorter (19,112 bytes); total 64,553 bytes.
-- Modified 2026-12-16 (Yukon, group loop): the verifier is 580 words shorter (20,112 bytes); total 65,553 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Restore compressed rank tables before entering the unchanged readers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Both programs use the 136-word NTT generator by @prasincs, PR 978, commit 839555e232ea.
-- The signer computes its reflected WOTS tables before generating the transform tables.
-- Modified 2026-12-16 (Yukon, packed data): the key generator's and the signer's data segments are stored packed and unpacked in place by a 32-word stage at startup; base PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
-- Modified 2026-12-23. Compact boot-time DP/fold/rank/NTT regeneration in both signer and verifier:
-- keygen 7,340 B (1,743w + 368 B), sign 32,144 B (7,372w + 2,656 B), verify 12,200 B (2,662w + 1,552 B); total 51,684 B.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec

namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.S2769

def submission : ShrincsGolf.Submission :=
  Machine.Survive.submission69

theorem signature_bytes : submission.sizes.signature = 2753 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 46328 := by
  dsimp only [submission, Machine.Survive.submission69, Top.sub69]
  exact Machine.Survive.algorithm_bytes

theorem certificate : ShrincsGolf.Certificate submission 550600 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
