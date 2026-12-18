-- Modified 2026-12-18 (Yukon, header call stub): the header ends with a jump to 0x1ae0, where its last three words, the pack call and the success HALT (7 words, `haltStub`) sit in unused words after the packer's stages 0..3; header 69 -> 62 words; signer 6,028 -> 6,021 words, 26,832 -> 26,804 bytes; total 44,617 bytes.
-- Modified 2026-12-18 (Yukon, one sort routine less): the search loops at 0x260c and 0x6818 call the sort routine at 0x3560 (the copy inside the selector block) instead of the copy at 0x19dc; the packer's stages 0..3 (65 words) are written over the freed words at 0x19dc and no longer end the image; the header calls 0x19dc; signer 6,093 -> 6,028 words, 27,092 -> 26,832 bytes; total 44,645 bytes.
-- Modified 2026-12-18 (Yukon, fold dictionary escapes from prasincs's PR 1028 (submission 1e20225f) on the PR 1025 verifier): 13 of the 19 escaped dictionary keys take a set-bit symbol, so 6 escapes remain; the payload is 232 bytes at 0xfffc60 (escapes at 0xfffcd4, nibbles at 0xfffce0) and the disk 912 bytes at 0xfffc70; the dictionary pass keeps its 4,611 steps; verifier 10,508 -> 10,476 bytes; total 44,905 bytes.
-- Modified 2026-12-18 (Yukon, slot loop in the batch block): the packer's route slot loop and the jump to stage 4 (6 words) are written over the 6 unused runtime words at 0x1d00 after `fOpen` in the batch block; packer word 64 jumps to 0x1d00; signer 6,098 -> 6,093 words, 27,112 -> 27,092 bytes; total 44,937 bytes.
-- Modified 2026-12-18 (Yukon, stage 4 head in unused signer words): the packer's zero loop and digit pointer with a jump (9 words) are written over unused runtime words at 0x15dc after the fold table generator, and path quad 0 with a jump (4 words) over unused words at 0x1ec0; packer word 69 jumps to 0x15dc; signer 6,109 -> 6,098 words, 27,156 -> 27,112 bytes; total 44,957 bytes.
-- Modified 2026-12-18 (Yukon, verifier and keygen cuts on the packer-tail signer): the signer above with bruce-104's verifier from PR 1025 (17d518c3; 10,508 bytes) and YBHM056's keygen decoder from PR 1024 (4c9c375c) in the fall-through stage (7,337 bytes); total 7,337 + 27,156 + 10,508 = 45,001 bytes.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline start-up and dictionary base fold on PR 1022): keygen 7,365 + sign 27,756 + verify 10,520 = 45,641 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): total 45,665 bytes (the signer start-up code moves into dead runtime words).
-- Modified 2026-12-18 (Yukon, R1: packer route table): total 46021 bytes.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): total 46,401 bytes; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): total 46,513 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): total 46,713 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): total 46,897 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): total 46,937 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): total 47,001 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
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
-- Current image bytes: keygen 7988, signer 31024, verifier 12416, total 51428.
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
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Both programs use the 136-word NTT generator by @prasincs, PR 978, commit 839555e232ea.
-- The signer computes its reflected WOTS tables before generating the transform tables.
-- Modified 2026-12-16 (Yukon, packed data): the key generator's and the signer's data segments are stored packed and unpacked in place by a 32-word stage at startup; base PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769

def submission : ShrincsGolf.Submission := Machine.Survive.submission69

theorem signature_bytes : submission.sizes.signature = 2754 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 44617 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
