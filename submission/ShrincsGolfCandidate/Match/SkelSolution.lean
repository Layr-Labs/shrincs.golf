-- Modified 2026-12-19 (Yukon, signer 2B): the signer image is 23,452 bytes (5,439 code words).
-- Modified 2026-12-19 (Yukon, keygen+signer K1L): keygen 6,980 -> 6,656 bytes (1,606 code words + 232 data bytes); total 40,240 -> 39,916.
-- Modified 2026-12-19 (Yukon, signer M1): signer 24,104 bytes.
-- Modified 2026-12-19 (Yukon, verify VS): the verifier is 2,089 code words + 800 data bytes (9,156 bytes): digit scripts as an op table and interpreter.
-- Modified 2026-12-19 (Yukon, verify VT): the verifier is 2,167 code words + 736 data bytes (9,404 bytes): the tail fields run through the field loop.
-- Modified 2026-12-19 (Yukon, keygen KD): keygen 7,145 -> 6,980 bytes (1,687 code words + 232 data bytes); total 42,009 -> 41,844.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, signer D): signer image 5884 words (Guard hash calls share the owner's copies).
-- Modified 2026-12-19 (Yukon, verify T2): the verifier is 2,224 code words + 736 data bytes (9,632 bytes): fold tables generated at start-up, tape and decoders gone.
-- Modified 2026-12-19 (Yukon, verify L): verifier 2,251 words, 9,964 bytes (352 fewer).
-- Modified 2026-12-19 (Yukon, signer G): signer image 5912 words (generators in dead holes).
-- Modified 2026-12-19 (Yukon, verify V2): verifier 2,339 words, 10,316 bytes (68 fewer).
-- Modified 2026-12-19 (Yukon, verify V1): verifier 2,356 words, 10,384 bytes (60 fewer).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-19 (Yukon, signer K): signer image 5965 words + 1696 data bytes (books generated at start-up).
-- Modified 2026-12-18 (Yukon, signer S): signer image 5900 words + 2432 data bytes.
-- Modified 2026-12-18 (Yukon, signer C): signer image 5992 words + 2432 data bytes (F tables generated at start-up).
-- Modified 2026-12-18 (Yukon, signer B): signer 5,959 code words + 2,720 data bytes = 26,556 bytes.
-- Modified 2026-12-18 (Yukon, signer A): signer 6,028 code words + 2,720 data bytes = 26,832 bytes.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): keygen 1,733 code words + 373 data bytes (M7's keygen with RKursatV's five keygen cuts; his header lines of them follow), signer 6,103 code words + 2,720 data bytes (M7), verifier 2,371 code words + 960 data bytes (RKursatV's PR 1029, merge M8 line below); total 7,305 + 27,132 + 10,444 = 44,881 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): keygen 1,741 code words + 373 data bytes and signer 6,103 code words + 2,720 data bytes (M7), verifier 2,371 code words + 960 data bytes (RKursatV's PR 1029; its three header lines follow); total 7,337 + 27,132 + 10,444 = 44,913 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): verifier 2,371 words, 10,444 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify tramp): verifier 2,377 words, 10,468 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify foldhole): verifier 2,383 words, 10,492 bytes (36 fewer).
-- Modified 2026-12-18 (Yukon, merge M5: stage 4's limb zeroing moved into the dead NOP pad at 0x15dc, on iwantaname21's PR 1027 (733dc9e1), with hashsmasher420's gen-in-holes machinery from PR 1017 (dff842df)): signer image 6,103 code words + 2,720 data bytes = 27,132 bytes; total 44,977 bytes.
-- Modified 2026-12-18 (Yukon, verifier and keygen cuts on the packer-tail signer): the signer above with bruce-104's verifier from PR 1025 (17d518c3; 10,508 bytes) and YBHM056's keygen decoder from PR 1024 (4c9c375c) in the fall-through stage (7,337 bytes); total 7,337 + 27,156 + 10,508 = 45,001 bytes.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline start-up and dictionary base fold on PR 1022): keygen 7,365 + sign 27,756 + verify 10,520 = 45,641 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): signer image 6259 words + 2720 data bytes = 27756 bytes (start-up code in dead runtime words); total 45,665 bytes.
-- Modified 2026-12-18 (Yukon, R1: packer route table): signer image 6348 words + 2720 data bytes = 28112 bytes.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): signer 6,523 code words and 2,400 data bytes (28,492 bytes); total 46,401 bytes; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier 2,392 code words and 960 data bytes (10,528 bytes); total 46,513 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): verifier 2,390 code words and 1,168 data bytes (10,728 bytes); total 46,713 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier 2,368 code words and 1,440 data bytes (10,912 bytes); total 46,897 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier 2,358 code words and 1,520 data bytes (10,952 bytes); total 46,937 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier 2,342 code words and 1,648 data bytes (11,016 bytes); total 47,001 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): signer 6,760 code words and 2,400 data bytes (29,440 bytes); total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): signer 6,732 code words and 3,024 data bytes (29,952 bytes); total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): verifier 2,332 code words and 1,776 data bytes (11,104 bytes); total 49,509 bytes.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generator 1,752 words + 373 bytes (PR 998); total 50,821 bytes.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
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
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- The 136-word generator from @prasincs PR 978 runs in both images.
-- The signer also rebuilds 34,096 bytes of reflected DP data using 118 words.
-- Modified 2026-12-16 (Yukon, packed data): sizes for the packed key-generator and signer data segments.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- The packer (Yukon, signer A: 75 words at 0x4274, after the signer's schedule) no longer ends the signer image; its 65 helper words (with 16 packer words after them), 16 more packer words and its 56-word tail sit in dead runtime words at 0x1afc, 0x20b0 and 0x252c. -/
-- Merge M5: the packer is 75 words; stage 4's limb zeroing also sits in dead runtime words (0x15dc).
-- Merge M8: the verifier is RKursatV's (PR 1029, b9562a43): 2,371 code words + 960 data bytes.
-- Merge M8: with RKursatV's keygen fs, u18, sch, ord and dfr cuts (PR 1029) the keygen is 1,733 code words.
def SignerCode.bytes : Nat := 6656 + 23452 + 9156

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    ((Keygen.program Keygen.continuation).code.length = 1606 ∧
      (Keygen.program Keygen.continuation).data.length = 232) ∧
    (src.parts.image.code.length = 5439 ∧ src.parts.image.data.length = 1696) ∧
    (Survive.verifyImage.code.length = 2089 ∧ Survive.verifyImage.data.length = 800) := by
  have data : src.parts.image.data.length = 1696 :=
    (src.parts.base_addrs (Signer.parts_fit src.length src.limit)).2.2
  have size : src.parts.image.byteSize = 23452 := src.sign_byteSize
  rw [Riscv.Image.byteSize, data] at size
  have code : src.parts.image.code.length = 5439 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_right_cancel (show 4 * src.parts.image.code.length + 1696 =
        4 * 5439 + 1696 from size))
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
