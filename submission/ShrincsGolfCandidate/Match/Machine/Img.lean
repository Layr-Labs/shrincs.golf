-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold 188 words, boot at 0x2fcc, verifier 2226 words
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): fold words 71..171: the merged loop (75) and 26 nops
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): `bootHex` loses 18 words; verifier 2252 words
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): fold words 0..4 and 200..213 hold the unpacker's last blocks; `bootHex` loses 17 words; verifier 2270 words
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2f8c; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): fold words 0..40: 13 free words, then the one mask loop; the HT path jumps to 0x2d10.
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21f0 behind `j 0x21f0`; idea: RKursatV, submission 0ba8e4cd): routine words 1086..1093, 1022, 1025; `bootHex` loses 7 more words
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fd4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): entry word 45, routine words 224, 1022, 1025 and the free words at 0x1fd4; `bootHex` loses 12 words
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fd4 and 0x21f0; idea: RKursatV, submission 0ba8e4cd): the verifier's routine words at 0x1f04..0x2000 and 0x20c4..0x220c
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): `VTape.tabWords` (the generator, at 0x3408) replaces the tape index pass and the dictionary decoder (`codeAt_tab`); the disk starts with `VTape.descDisk` instead of the 216-byte tape payload (736 bytes at 0xfffd20); the glue sits in the words of the old tape set-up (0x1960) and fold stream (0x20e4); verifier 2,334 code words, 10,072 bytes.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): boot words at 0x3034..0x3098 (the 25-word quad loop) and 0x30ac (setRow's end) changed.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the entry jump at 0x109c skips the six register moves, whose words now hold the tail unpacker's head; the start-up code behind the unpacker's head moves down 4 words; verifier 2,359 code words, 10,348 bytes.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the tail unpacker's patch block and first decoder argument sit in never-executed routine words (0x13f8, 0x1474); the start-up code behind them moves down 6 words; verifier 2,363 code words, 10,364 bytes.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the first six prepare words sit in ht_verify's dead words at 0x1c80/0x1d14 (chained by jumps); the start-up code from 0x30f0 on moves down 6 words (bulk copy 0x33f0, index pass 0x3430, decoder 0x346c); verifier 2,369 code words, 10,388 bytes.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the boot handoff and the first three tape set-up words (with a jump back) sit in bgs_verify's dead words at 0x18d0 and 0x1960; 0x3404 keeps `j 0x18d0`; bulk copy 0x3408, index pass 0x3448 (15 words), decoder 0x3484; verifier 2,375 code words, 10,412 bytes.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the fold-stream body and its exit sit in the packed-key routine's dead words 8..16 (0x20e4); the start-up words behind their old place move down 9 words (bulk copy 0x3414, index pass 0x3454, decoder 0x349c); verifier 2,381 code words, 10,436 bytes.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): the tape payload is 216 bytes (no leading pad, 102 nibble bytes); verifier data 912 bytes at 0xfffc70, 10,472 bytes; the index pass reads from x2 and subtracts 1,600, the decoder's end pointer is x10 + 816.
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): the tape payload is 232 bytes (6 escapes instead of 19); verifier data 928 bytes at 0xfffc60, 10,488 bytes; the index pass subtracts 1,584 from x2, the decoder's nibble pointer is x28 + 12.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): the C1 decoder is 38 words (base setup dropped, folded math); verifier 2,390 code words, 10,520 bytes; the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the disk stores the info rows as a 240-byte stream (`diskRest` 328 bytes; 960 bytes at 0xfffc40); boot words with the 69-word tail unpacker (273 boot words); entry, index and dictionary words follow (2,392 words, 10,528 bytes); the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): the fold payload is 264 bytes (index, 19 escapes, 103 nibble bytes, 7 zero bytes); the disk is 1,168 bytes at 0xfffb70; the dictionary pass is the 40-word nibble decoder; the index pass subtracts 1,344 (2,390 words, 10,728 bytes); the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the disk stores round rows 0, 1, 2 and 14 (`diskRest` 536 bytes) and eight zero bytes after the fold payload (1,440 bytes at 0xfffa60); boot words with the 67-word tail unpacker (271 boot words); entry, index and dictionary words follow (2,368 words, 10,912 bytes); the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the disk stores info rows 0..31 and 48..71 (`diskRest` 624 bytes; 1,520 bytes at 0xfffa10); boot words with the 57-word tail unpacker (261 boot words); entry, index and dictionary words follow (2,358 words, 10,952 bytes); the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the disk stores twelve divisor cells (`diskRest` 752 bytes; 1,648 bytes at 0xfff990); the boot words carry the verifier's own rank install (`RankBoot.vsgCode`, 245 boot words), the entry jump and the index pass follow, the dictionary pass has an end pointer (2,342 words, 11,016 bytes); the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, Q1: bruce-104's fold set aside): this file is PR 1016's text again; bruce-104's dictionary base fold (PR 1014, submission ee0d7198) is set aside because the Yukon C1 link (Q5) replaces that dictionary pass; Q7 re-applies the fold to C1's decoder.
-- Modified 2026-12-18 (Yukon, merge M: bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): this file is the PR 1014 version, unchanged.
-- Modified 2026-12-17 by bruce-104. Fold the verifier dictionary base into an eight-byte unit offset.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk stores the 352-byte packet of PR 996's rank generator in place of the 1,888-byte pair dictionary, as in our level m (1,776 bytes at 0xfff910); the boot region holds the generator install (236 words for 180) and the decoder moved to 0x33e4; verifier 2,332 words + 1,776 bytes = 11,104 bytes.
-- Modified 2026-12-16 by ty-perbole. Share one verifier route across four path classifications.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-17 by ty-perbole adapting Sikloon-btc PR 994 (9a7f6b94) to our compact fold, boot and VTape decoder.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, pad chain): the sixteen four-word path pads become a chain of sixteen additions that falls into the core, which splits modulus and trim and computes the radix residue; the dispatcher branches on its two classification bits; the code behind moves down by 50 words.
-- Modified 2026-12-17 (Yukon, path links on PR 993): each path slot is one link, the core keeps the bit offset and the digit pointer, and the routes share their tails; the code behind them moves down by 164 words.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 (Yukon, digit calls): the eleven unrolled suffix groups load their divisor through a base register and call one digit routine; the code behind them moves down by 122 words.
-- Modified 2026-12-16 (Yukon, scan loop): the shared long-division scan is a loop over limb pairs; the code behind it moves down by 210 words.
-- Modified 2026-12-16 (Yukon, limb loop): one nineteen-pass loop copies the suffix limbs; the code behind it moves down by 250 words.
-- Modified 2026-12-16 (Yukon, group loop): one loop serves the 32 suffix groups that divide by 135^4; the code behind it moves down by 580 words.
-- PiHiker + Sikloon-btc. Short fold from private 721 on the suffix loops from shrincs.golf PR 991, which is based on PiHiker PR 984.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. The verifier retains the 53 instructions through the unrank return.
-- Modified 2026-12-16 by PiHiker. Place the shared scan after the unpack return to remove one jump, as in PR 981.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Restore compressed rank tables before entering the unchanged readers.
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker. Replace the unrolled path blocks with two-word calls and a shared reader.
-- Modified 2026-12-16 by PiHiker. Share one descending limb scan across all 43 groups.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Store the width-54 prefix once and relocate the preceding sections and both fold instructions. Share ten width-43 rows and decode the two suffixes in place. Store the first half of each symmetric predecessor row and both full split rows. Replace the unused end of the old table builder by a 42-word decoder. Keep the original unrank entry.
import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.Match.Machine.MulAddCode
import ShrincsGolfCandidate.Match.Machine.RankDigits
import ShrincsGolfCandidate.Match.Machine.RankCwDigits
import ShrincsGolfCandidate.Match.Machine.FoldBook
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-! Generated by genl.py from the verifier image; do not edit. Names live in `S2769.Machine`, so that they win over the 2,790 ones. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

def CODE_vf_start : List (BitVec 32) := [
  0x1cd000ef#32, 0x18050063#32, 0x00001537#32, 0x00300293#32, 0x00553023#32, 0x00001337#32, 0x06030313#32, 0x00033383#32, 0x00833e03#32, 0x00753423#32,
  0x01c53823#32, 0x03003383#32, 0x00753c23#32, 0x03803383#32, 0x02753023#32, 0x04003383#32, 0x02753423#32, 0x04803383#32, 0x02753823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x3dc000ef#32, 0x10050e63#32, 0x00058413#32, 0x49c000ef#32, 0x000012b7#32,
  0x09028293#32, 0x0002b303#32, 0x0082b383#32, 0x01000e37#32, 0xc70e0e13#32, 0x030e3e03#32, 0x03c30eb3#32, 0x03c33f33#32, 0x03c38fb3#32, 0x01ff0f33#32,
  0x008e8eb3#32, 0x008ebfb3#32, 0x01ff0f33#32, 0x02dedf93#32, 0x013f1f13#32, 0x01ff6f33#32, 0x013e9e93#32, 0x038f5f93#32, 0x01b00313#32, 0x0c6ff063#32,
  0x000032b7#32, 0x52028293#32, 0x01d2b023#32, 0x01e2b423#32, 0x0002b823#32, 0x00100313#32, 0x01331313#32, 0xfff30313#32, 0x0062bc23#32, 0x328010ef#32,
  0x08050a63#32, 0x38d000ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00068a13#32, 0x00070a93#32, 0x00078b13#32, 0x00010537#32, 0x00b00593#32,
  0x02b00613#32, 0x18f00693#32, 0x5c8000ef#32, 0x00028537#32, 0x00b00593#32, 0x03600613#32, 0x1b800693#32, 0x5b4000ef#32, 0x00048513#32, 0x00090593#32,
  0x00098613#32, 0x000a0693#32, 0x000a8713#32, 0x000b0793#32, 0x6f5000ef#32, 0x02050863#32, 0x000012b7#32, 0x04028293#32, 0x0002b303#32, 0x02003383#32,
  0x00731e63#32, 0x0082b303#32, 0x02803383#32, 0x00731863#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32]
abbrev CODE_hout_node_c1 : List (BitVec 32) := S2795.Machine.Img.CODE_hout_node_c1
def CODE_hout_nodem : List (BitVec 32) := [
  0x08700393#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02737333#32, 0x00859593#32, 0x0085d593#32, 0x03831313#32,
  0x0065e5b3#32, 0x00000613#32, 0x00008067#32]
abbrev CODE_hash_merge_m : List (BitVec 32) := S2795.Machine.Img.CODE_hash_merge_m
def CODE_run_chain : List (BitVec 32) := [
  0x0a080863#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32, 0x00079663#32, 0x00088463#32, 0x08f00713#32, 0x02179313#32, 0x0066e6b3#32,
  0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32, 0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32,
  0x01063f83#32, 0x02efffb3#32, 0x08700713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32,
  0xfa081ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32]
abbrev CODE_leaf_pos : List (BitVec 32) := S2795.Machine.Img.CODE_leaf_pos
abbrev CODE_divmod_144_nhtx : List (BitVec 32) := S2795.Machine.Img.CODE_divmod_144_nhtx
abbrev CODE_divmod_128_64 : List (BitVec 32) := S2795.Machine.Img.CODE_divmod_128_64
def CODE_unrank_cw : List (BitVec 32) := [
  0x010002b7#32, 0xd3828293#32, 0x00351313#32, 0x006282b3#32, 0x0042c683#32, 0x0052c703#32, 0x0062c783#32, 0x01000837#32, 0xdb080813#32, 0x00000893#32,
  0x01128333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32, 0x01178e33#32, 0x005e1e13#32, 0x01c80e33#32, 0x00000e93#32, 0x41d70f33#32, 0x01ee0f33#32,
  0x000f4f83#32, 0x01f5e863#32, 0x41f585b3#32, 0x001e8e93#32, 0xffd3f4e3#32, 0x00389f13#32, 0x01e60f33#32, 0x01df3023#32, 0x41d70733#32, 0x00188893#32,
  0xfad8e8e3#32, 0x00008067#32]
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xc7030313#32, 0x0082b703#32, 0x00e75713#32, 0x00033383#32, 0x0a777463#32, 0x0102b783#32, 0x0027d793#32,
  0x00833383#32, 0x0877fc63#32, 0x0182b803#32, 0x00185813#32, 0x03833383#32, 0x08787463#32, 0x01033383#32, 0x02775e33#32, 0x02033383#32, 0x027e0e33#32,
  0x01833383#32, 0x02785eb3#32, 0x01de0e33#32, 0x02833383#32, 0x067e7263#32, 0x03033383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32,
  0x02700393#32, 0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32,
  0x00000613#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x13800613#32, 0x027e5e33#32, 0x01c60633#32, 0x00100513#32, 0x00008067#32, 0x00000513#32,
  0x00008067#32]
def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0a028f93#32, 0x0002b703#32, 0x0082b783#32, 0x00e7d313#32, 0x02700393#32, 0x02737e33#32, 0x007e1e13#32, 0x01275e93#32,
  0x07fefe93#32, 0x01de0e33#32, 0x00001eb7#32, 0x2c0e8e93#32, 0x00500393#32, 0x00000813#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x3c000813#32,
  0x027e5e33#32, 0x01c80833#32, 0x1ff77393#32, 0x007fb423#32, 0x010fb823#32, 0x00dfbc23#32, 0x02cfb023#32, 0x00981e13#32, 0x01c3e3b3#32, 0x01369e13#32,
  0x01c3e3b3#32, 0x01c61e13#32, 0x01c3e3b3#32, 0x007fb023#32, 0x3c083393#32, 0x13863e13#32, 0x01c383b3#32, 0x00600e13#32, 0x407e03b3#32, 0x027fbc23#32,
  0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x03cfb823#32, 0x02375313#32, 0x03279e93#32, 0x015ede93#32, 0x01d36333#32,
  0x0102be83#32, 0x003efe93#32, 0x02be9e93#32, 0x01d36333#32, 0x0182be83#32, 0x001efe93#32, 0x02de9e93#32, 0x01d36333#32, 0x3c028813#32, 0x07080893#32,
  0x01080f13#32, 0x00f37e93#32, 0x00435313#32, 0x01d83023#32, 0x09c83023#32, 0x004e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xffe860e3#32,
  0x00737e93#32, 0x00335313#32, 0x01d83023#32, 0x09c83023#32, 0x003e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xff1860e3#32, 0x00683023#32,
  0x09c83023#32, 0x00e7d313#32, 0x000013b7#32, 0x49138393#32, 0x02735333#32, 0x0ff00393#32, 0x00ffeeb7#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32,
  0x4f0e4e03#32, 0x09c83823#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32, 0x5f0e4e03#32, 0x09c83c23#32, 0x02737e33#32, 0x01de0e33#32, 0x6f0e4e03#32,
  0x11c83023#32, 0x0a080813#32, 0x0102b303#32, 0x00235313#32, 0x03080f13#32, 0x06080f93#32, 0x01000eb7#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32,
  0x970e4e03#32, 0x01c83023#32, 0x00880813#32, 0xffe864e3#32, 0x0182b303#32, 0x00135313#32, 0x030f0f13#32, 0xfdf86ce3#32, 0x00008067#32]
abbrev CODE_build_dp0_only : List (BitVec 32) := S2795.Machine.Img.CODE_build_dp0_only
abbrev CODE_unrank_wots : List (BitVec 32) := S2795.Machine.Img.CODE_unrank_wots
abbrev CODE_unrank_half : List (BitVec 32) := S2795.Machine.Img.CODE_unrank_half
abbrev CODE_load_le_bytes : List (BitVec 32) := S2795.Machine.Img.CODE_load_le_bytes
abbrev CODE_load_le_15 : List (BitVec 32) := S2795.Machine.Img.CODE_load_le_15
abbrev CODE_divmod_limbs32 : List (BitVec 32) := S2795.Machine.Img.CODE_divmod_limbs32
/-- Unpack at the existing entry and return PCs. Zero-extend the 39 limbs,
read digit 14 directly and take the salt nibble at bit 20072. At word 136,
load 15 bytes from 2509 + 13*k and shift by 4+k for each 105-bit field. -/
def CODE_unpack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00001437#32, 0xa7740413#32, 0x000024b7#32, 0x80048493#32, 0x13848913#32, 0x00040513#32, 0x00400593#32, 0xec5ff0ef#32,
  0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x00000513#32, 0x00000013#32, 0x00000013#32, 0x00a4b023#32, 0x00000413#32, 0x01100493#32,
  0x01000937#32, 0xcb090913#32, 0x000029b7#32, 0xa0098993#32, 0x00341293#32, 0x00590333#32, 0x00033503#32, 0x02800593#32, 0xf51ff0ef#32, 0x00341293#32,
  0x00598333#32, 0x00a33023#32, 0x00140413#32, 0xfc946ee3#32, 0x00000413#32, 0x03800493#32, 0x08898913#32, 0x08700a13#32, 0x00259537#32, 0xad750513#32,
  0x02800593#32, 0xf1dff0ef#32, 0x03457333#32, 0x03455533#32, 0x00693023#32, 0x03457333#32, 0x03455533#32, 0x00693423#32, 0x00a93823#32, 0x01890913#32,
  0x00140413#32, 0xfc9466e3#32, 0x000022b7#32, 0x8002b303#32, 0x1c031663#32, 0x000012b7#32, 0x07028293#32, 0x0009b303#32, 0x0062b023#32, 0x0089b303#32,
  0x0062b423#32, 0x0109b303#32, 0x0062b823#32, 0x0189b303#32, 0x0062bc23#32, 0x0709ba83#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00001437#32, 0xa5c40413#32, 0x00040513#32, 0x00800593#32, 0xdbdff0ef#32, 0x000012b7#32, 0x06028293#32, 0x00a2b023#32, 0x00840513#32,
  0x00300593#32, 0xda5ff0ef#32, 0x000012b7#32, 0xa1d2c303#32, 0x00000013#32, 0x00f37313#32, 0x01831313#32, 0x00656533#32, 0x06a2b423#32, 0x00b40513#32,
  0x00800593#32, 0xd7dff0ef#32, 0x00050b13#32, 0x01340513#32, 0x00800593#32, 0xd6dff0ef#32, 0x00050b93#32, 0x05000413#32, 0x00000493#32, 0x08500913#32,
  0x00002a37#32, 0x00040513#32, 0xd7dff0ef#32, 0x00aa3023#32, 0x00058513#32, 0x04000293#32, 0x0054f663#32, 0x009b5333#32, 0x0200006f#32, 0x08000293#32,
  0x0054f863#32, 0xfc048393#32, 0x007bd333#32, 0x00c0006f#32, 0xf8048393#32, 0x007ad333#32, 0x00137313#32, 0x03831313#32, 0x00656533#32, 0x01048393#32,
  0x00339393#32, 0x007983b3#32, 0x0003be03#32, 0x039e1e93#32, 0x01d56533#32, 0x00aa3423#32, 0x007e5e93#32, 0x01da3823#32, 0x00f40413#32, 0x020a0a13#32,
  0x00148493#32, 0xf924e4e3#32, 0x20340413#32, 0x00400493#32, 0x00800913#32, 0x68240a13#32, 0xfff40513#32, 0xcf1ff0ef#32, 0x00955533#32, 0x40900333#32,
  0x00659333#32, 0x00656533#32, 0x00aa3023#32, 0x0095d5b3#32, 0x01759593#32, 0x0175d593#32, 0x00349393#32, 0x007983b3#32, 0x0303be03#32, 0x029e1e13#32,
  0x01c5e5b3#32, 0x00ba3423#32, 0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfb24eae3#32, 0x00040513#32, 0x00800593#32, 0xc71ff0ef#32, 0xfaaa3823#32,
  0x00840513#32, 0x00200593#32, 0xc61ff0ef#32, 0x0489be03#32, 0x010e1e13#32, 0x01c56533#32, 0xfaaa3c23#32, 0x00100513#32, 0x0080006f#32, 0x00000513#32,
  0x00013083#32, 0x05010113#32, 0x00008067#32]
def CODE_bgs_verify : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x000012b7#32, 0x0e028293#32, 0x0002b403#32, 0x00e00493#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00048513#32,
  0x010002b7#32, 0xd3828293#32, 0x00349313#32, 0x006282b3#32, 0x06513423#32, 0x0042ca83#32, 0x000012b7#32, 0x40028293#32, 0x006282b3#32, 0x0002bb83#32,
  0x0802bb03#32, 0x1002b583#32, 0x00001637#32, 0x24060613#32, 0xee0ff0ef#32, 0x030b1393#32, 0x00746c33#32, 0x00e00293#32, 0x04549c63#32, 0x00200a93#32,
  0x000022b7#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x2000e6b7#32, 0x30068693#32, 0x010b9293#32, 0x0056e6b3#32, 0x000c0713#32, 0x000012b7#32,
  0x24028293#32, 0x0102b803#32, 0x01300313#32, 0x410307b3#32, 0x00100893#32, 0xd10ff0ef#32, 0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x04c0006f#32,
  0x40000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x000c0593#32, 0x00090613#32, 0x00098693#32, 0x000a0713#32, 0x000c8793#32,
  0x000d0813#32, 0x000d8893#32, 0x4350006f#32, 0x08700693#32, 0xc10ff0ef#32, 0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x00000c93#32, 0x419a8d33#32,
  0xfffd0d13#32, 0x06813283#32, 0x01a282b3#32, 0x0002cd83#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x30000693#32, 0x00c49293#32, 0x0056e6b3#32,
  0x010b9293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32, 0x00000793#32, 0x000d8813#32, 0x00000893#32, 0xc64ff0ef#32, 0x06a13823#32,
  0x06b13c23#32, 0x08c13023#32, 0x06813283#32, 0x0072c283#32, 0x01a282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x0002b503#32, 0x0082b583#32,
  0x0102b603#32, 0x001bc393#32, 0x30000693#32, 0x00c49293#32, 0x0056e6b3#32, 0x01039293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32,
  0x000012b7#32, 0x24028293#32, 0x003d1313#32, 0x006282b3#32, 0x0002b803#32, 0x410d87b3#32, 0x00000893#32, 0xbf0ff0ef#32, 0x001bf293#32, 0x02029063#32,
  0x00050793#32, 0x00058813#32, 0x00060893#32, 0x07013603#32, 0x07813683#32, 0x08013703#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32,
  0x07013783#32, 0x07813803#32, 0x08013883#32, 0x001bdb93#32, 0x020d1263#32, 0x02048063#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078c93#32,
  0x00080d13#32, 0x00088d93#32, 0x06c0006f#32, 0x00c49513#32, 0x50050513#32, 0x010b9293#32, 0x00556533#32, 0x01cd1293#32, 0x00556533#32, 0x000c0593#32,
  0x002d4293#32, 0x0054e2b3#32, 0x00029a63#32, 0x000022b7#32, 0xa402b283#32, 0x02129293#32, 0x00556533#32, 0xb00ff0ef#32, 0x01a4e2b3#32, 0x00029663#32,
  0xac0ff0ef#32, 0x00c0006f#32, 0x08700693#32, 0xa84ff0ef#32, 0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xe75ceae3#32, 0xfff48493#32,
  0xd604dee3#32, 0x000012b7#32, 0x11028293#32, 0x0002bb83#32, 0x00000c93#32, 0x0082ba83#32, 0xfffa8a93#32, 0x00003b37#32, 0x0a0b0b13#32, 0x005c9293#32,
  0x005b02b3#32, 0x0002b303#32, 0x0182b383#32, 0x0123f3b3#32, 0x00736333#32, 0x0082b383#32, 0x001bfe13#32, 0x020e1063#32, 0x00090613#32, 0x00098693#32,
  0x000a0713#32, 0x00030793#32, 0x00038813#32, 0x00000893#32, 0x01c0006f#32, 0x00030613#32, 0x00038693#32, 0x00000713#32, 0x00090793#32, 0x00098813#32,
  0x000a0893#32, 0x001bdb93#32, 0x60000513#32, 0x010b9293#32, 0x00556533#32, 0x01cc9293#32, 0x00556533#32, 0x00040593#32, 0xa34ff0ef#32, 0x9fcff0ef#32,
  0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xf75ceae3#32, 0x005a9393#32, 0x007b03b3#32, 0x0003b283#32, 0x0183b303#32, 0x01237333#32,
  0x0062e2b3#32, 0x0083b303#32, 0x00000393#32, 0x001bfe13#32, 0x020e1063#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x00028693#32, 0x00030713#32,
  0x00038793#32, 0x01c0006f#32, 0x00028513#32, 0x00030593#32, 0x00038613#32, 0x00090693#32, 0x00098713#32, 0x000a0793#32, 0x00013083#32, 0x09010113#32,
  0x00008067#32]
def CODE_ht_verify : List (BitVec 32) := [
  0xf6010113#32, 0x00113023#32, 0x06a13423#32, 0x06b13823#32, 0x06c13c23#32, 0x08d13023#32, 0x08e13423#32, 0x08f13823#32, 0x000012b7#32, 0x1182b283#32,
  0x00529293#32, 0x00003337#32, 0x0a030313#32, 0x006282b3#32, 0x08513c23#32, 0x00000413#32, 0x010002b7#32, 0xa7028293#32, 0x00741313#32, 0x006284b3#32,
  0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x0004b383#32, 0x0104be03#32, 0x01c383b3#32, 0x00735933#32, 0x00341393#32, 0x007282b3#32, 0x0082b983#32,
  0x000012b7#32, 0x07028293#32, 0x007282b3#32, 0x0002b303#32, 0x07813383#32, 0x09013e03#32, 0x00400e93#32, 0x00841f13#32, 0x01eeeeb3#32, 0x00c99f13#32,
  0x01eeeeb3#32, 0x01831f13#32, 0x01eeeeb3#32, 0x03039f13#32, 0x01eeeeb3#32, 0x031e1f13#32, 0x01eeeeb3#32, 0x00001537#32, 0x01d53023#32, 0x01253423#32,
  0x06813303#32, 0x07013383#32, 0x08013e03#32, 0x08813e83#32, 0x00653823#32, 0x00753c23#32, 0x03c53023#32, 0x03d53423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063503#32, 0x00863583#32, 0x01063603#32, 0x0484b683#32, 0x0504b703#32,
  0x0584b783#32, 0x9b4ff0ef#32, 0x0404b283#32, 0x28557e63#32, 0x0304b303#32, 0x026573b3#32, 0x000012b7#32, 0x00441e13#32, 0x01c28e33#32, 0x0a8e3e83#32,
  0x0a0e3e03#32, 0x026e0f33#32, 0x026e3fb3#32, 0x026e8e33#32, 0x01cf8fb3#32, 0x007f0f33#32, 0x007f3e33#32, 0x01cf8fb3#32, 0x038fde13#32, 0x08700e93#32,
  0x25de7c63#32, 0x37e2b023#32, 0x37f2b423#32, 0x3602bc23#32, 0x00048513#32, 0xde4ff0ef#32, 0x0184b503#32, 0x4c8000ef#32, 0x22050c63#32, 0x000012b7#32,
  0x7402b023#32, 0x7402b423#32, 0x00000013#32, 0x0184ba03#32, 0x0204ba83#32, 0xfffa8a93#32, 0x0704bb83#32, 0x00000c13#32, 0x00000c93#32, 0x000bb503#32,
  0x008bb583#32, 0x010bb603#32, 0x020b8b93#32, 0x00c41693#32, 0x01099293#32, 0x0056e6b3#32, 0x01cc9293#32, 0x0056e6b3#32, 0x00090713#32, 0x000012b7#32,
  0x26028293#32, 0x003c9313#32, 0x006282b3#32, 0x0002b803#32, 0x410a87b3#32, 0x00000893#32, 0x2dc000ef#32, 0x004c9293#32, 0x00001337#32, 0x61030313#32,
  0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x019612b3#32, 0x005c6c33#32, 0x001c8c93#32, 0xf94ceae3#32, 0x000a0513#32, 0x290000ef#32, 0x10000313#32,
  0x00c41393#32, 0x00736333#32, 0x01099393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x4700006f#32, 0x01253423#32, 0x00000293#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0xf19fe0ef#32, 0x00050a13#32, 0x00058a93#32, 0x00000b13#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x0004bb83#32, 0x00300293#32, 0x00540463#32, 0xfffb8b93#32, 0x00098513#32, 0x0684b583#32, 0x818ff0ef#32, 0x00050c93#32, 0x00058d13#32,
  0x09813c03#32, 0x000012b7#32, 0x36028293#32, 0x00c0006f#32, 0x000c0293#32, 0x020c0c13#32, 0x0b50006f#32, 0x0182b383#32, 0x0143f3b3#32, 0x00736333#32,
  0x0082b383#32, 0x00000713#32, 0x00000893#32, 0x001cfe13#32, 0x000e1c63#32, 0x000a0613#32, 0x000a8693#32, 0x00030793#32, 0x00038813#32, 0x0140006f#32,
  0x00030613#32, 0x00038693#32, 0x000a0793#32, 0x000a8813#32, 0x001cdc93#32, 0x20000513#32, 0x00c41293#32, 0x00556533#32, 0x010c9293#32, 0x00556533#32,
  0x01cd1293#32, 0x00556533#32, 0x01656533#32, 0x00000b13#32, 0x00090593#32, 0xe7dfe0ef#32, 0xe45fe0ef#32, 0x00050a13#32, 0x00058a93#32, 0x001d0d13#32,
  0xf77d68e3#32, 0x6d00006f#32, 0x06540463#32, 0x000c3303#32, 0x018c3383#32, 0x0143f3b3#32, 0x00736333#32, 0x008c3383#32, 0x00000e13#32, 0x020c0c13#32,
  0x09813c23#32, 0x001cfe93#32, 0x020e9063#32, 0x07413423#32, 0x07513823#32, 0x07613c23#32, 0x08613023#32, 0x08713423#32, 0x09c13823#32, 0x01c0006f#32,
  0x06613423#32, 0x06713823#32, 0x07c13c23#32, 0x09413023#32, 0x09513423#32, 0x09613823#32, 0x00140413#32, 0xc8dff06f#32, 0x00100513#32, 0x0080006f#32,
  0x00000513#32, 0x00013083#32, 0x0a010113#32, 0x00008067#32]
def CODE_path_slots : List (BitVec 32) := [
  0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x01000e37#32, 0xf70e0e13#32, 0x3c033313#32, 0x1383b393#32, 0x00031463#32, 0x024e0e13#32, 0x00039463#32,
  0x048e0e13#32, 0x00003537#32, 0x0a050513#32, 0x48050593#32, 0x00002637#32, 0xea860613#32, 0x19800693#32, 0x000e4e83#32, 0x0066d293#32, 0x00329293#32,
  0x7e82b303#32, 0x7f02b383#32, 0x7f82bf03#32, 0xfff6cf93#32, 0x00d35333#32, 0x00139293#32, 0x01f292b3#32, 0x00536333#32, 0x00d3d3b3#32, 0x001f1f13#32,
  0x01ff1f33#32, 0x01e3e3b3#32, 0xfffecf93#32, 0x00135293#32, 0x01f2d2b3#32, 0x01d31333#32, 0x01d393b3#32, 0x0053e3b3#32, 0x00839393#32, 0x0083d393#32,
  0x00063283#32, 0x03829293#32, 0x0053e3b3#32, 0x00653023#32, 0x00753423#32, 0x00053823#32, 0x00100293#32, 0x01d292b3#32, 0xfff28293#32, 0x00553c23#32,
  0x07868693#32, 0x41d686b3#32, 0x001e0e13#32, 0x00860613#32, 0x02050513#32, 0xf6b564e3#32, 0x00100513#32, 0x1800006f#32]
def CODE_fold_buf : List (BitVec 32) := [
  0x00451293#32, 0x00001337#32, 0x006282b3#32, 0xffd50313#32, 0x006c5c33#32, 0x5d028513#32, 0x00008067#32]
def CODE_run_fold : List (BitVec 32) := [
  0x01c6d293#32, 0x00c6d313#32, 0x00137313#32, 0x01230393#32, 0x1272e663#32, 0x04729e63#32, 0x00001e37#32, 0x000033b7#32, 0x60038393#32, 0x000c0f13#32,
  0x00930e93#32, 0x003f7f93#32, 0x029f9f93#32, 0x01f3b023#32, 0x00e3b823#32, 0x610e3f83#32, 0x03f3b423#32, 0x618e3f83#32, 0x03f3b823#32, 0x620e3f83#32,
  0x03f3bc23#32, 0x628e3f83#32, 0x05f3b023#32, 0x002f5f13#32, 0x020e0e13#32, 0x04838393#32, 0xfffe8e93#32, 0xfc0e90e3#32, 0x0c080463#32, 0x00050e13#32,
  0x00058e93#32, 0x00060f13#32, 0x02179393#32, 0x0076e6b3#32, 0x00129f93#32, 0x005f8fb3#32, 0x022f8f93#32, 0x40ff8fb3#32, 0x00930893#32, 0x031fffb3#32,
  0x04800393#32, 0x027f8533#32, 0x027887b3#32, 0x000038b7#32, 0x60888893#32, 0x01150533#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32,
  0x08700713#32, 0x01b59393#32, 0xff853303#32, 0x028f1f93#32, 0x01f36333#32, 0x00d36333#32, 0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32,
  0x00063e03#32, 0x00863e83#32, 0x01063f03#32, 0x02ef7f33#32, 0x007e9e93#32, 0x007ede93#32, 0x039f1313#32, 0x006eeeb3#32, 0x007f5f13#32, 0x007686b3#32,
  0xfff80813#32, 0x01151463#32, 0x00f50533#32, 0xfb850513#32, 0xfa0814e3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32]
def CODE_fold_go : List (BitVec 32) := [
  0xbf1fe06f#32]
def CODE_fold_ok : List (BitVec 32) := [
  0x00351293#32, 0x00001337#32, 0x006282b3#32, 0xffe50313#32, 0x00135313#32, 0x2482b383#32, 0x2502be03#32, 0x2582b503#32, 0x00300293#32, 0x0053f863#32,
  0xffd30293#32, 0x00557463#32, 0x026e6663#32, 0x00300293#32, 0x005e7863#32, 0x00600293#32, 0x0053f463#32, 0x00656c63#32, 0xffa30293#32, 0x00557c63#32,
  0xffd30293#32, 0x005e7863#32, 0x0063f663#32, 0x00000513#32, 0x00008067#32, 0x00300513#32, 0x00008067#32]
/-- All paths now use exactly 4,114 bits. -/
def CODE_spare_bit : List (BitVec 32) := [
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00100513#32, 0x00008067#32]
def CODE_fold_ok_pad : List (BitVec 32) := [
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32]

/-- HT leaf header at 26fc, then merge dispatch at 271c. For rounds 0, 1, 14 the low bit of r−2 selects round 1. Preserve owner bit 8 and replace bits 5–7. Padding keeps the shared merge code at 2798. -/
def CODE_nonce_merge : List (BitVec 32) := [
  0x000022b7#32, 0x00341393#32, 0x007282b3#32, 0xa202b383#32, 0x02139393#32, 0x00736333#32, 0x00653023#32, 0xb79ff06f#32, 0x00137293#32, 0x0c028663#32,
  0x005b5c93#32, 0x007cfc93#32, 0x003cb293#32, 0x2a028063#32, 0x11fb7293#32, 0x00200313#32, 0x006c8c63#32, 0x06028393#32, 0x005c9313#32, 0x08028d13#32,
  0x006d0d33#32, 0x2c00006f#32, 0x0c028393#32, 0x0e028d13#32, 0x2b40006f#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32]

def CODE_sm : List (BitVec 32) := [
  0xffe30313#32, 0x00c33393#32, 0x04038463#32, 0x00337313#32, 0x00233393#32, 0x02038a63#32, 0x0062d393#32, 0x0033b393#32, 0x0032de13#32, 0x007e7e13#32,
  0x003e3e13#32, 0x01c383b3#32, 0x00031863#32, 0x0072fe13#32, 0x003e3e13#32, 0x01c383b3#32, 0x0023b293#32, 0x00008067#32, 0x00100293#32, 0x00008067#32,
  0xf35ff06f#32, 0x00008067#32, 0x01853283#32, 0x01053303#32, 0x00853583#32, 0x00053503#32, 0x08700393#32, 0x0192d613#32, 0x02765733#32, 0x02767633#32,
  0x03061613#32, 0x02729293#32, 0x0102d293#32, 0x00566633#32, 0x02935293#32, 0x00566633#32, 0x027656b3#32, 0x02767633#32, 0x02071713#32, 0x0106d293#32,
  0x00576733#32, 0x03069693#32, 0x03061613#32, 0x01731313#32, 0x01035313#32, 0x00666633#32, 0x0395d293#32, 0x00566633#32, 0x027652b3#32, 0x0056e6b3#32,
  0x00000793#32, 0x02767633#32, 0x00759593#32, 0x0075d593#32, 0x03961293#32, 0x0055e5b3#32, 0x00765613#32, 0x00008067#32, 0x00113423#32, 0x00b13823#32,
  0x00c13c23#32, 0xf65ff0ef#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0x02d13c23#32, 0x04e13023#32, 0x01013503#32, 0xf49ff0ef#32, 0x00d50533#32,
  0x00d532b3#32, 0x00e585b3#32, 0x00e5b333#32, 0x00660633#32, 0x005585b3#32, 0x0055b333#32, 0x00660633#32, 0x02013683#32, 0x02813703#32, 0x03013783#32,
  0x00f60633#32, 0x00d50533#32, 0x00d532b3#32, 0x00e585b3#32, 0x00e5b333#32, 0x00660633#32, 0x005585b3#32, 0x0055b333#32, 0x00660633#32, 0x01813283#32,
  0xfff28293#32, 0x02028663#32, 0x03813303#32, 0x08700393#32, 0x027302b3#32, 0x02733333#32, 0x03929693#32, 0x0072d713#32, 0x03931393#32, 0x00776733#32,
  0x00735793#32, 0x02c0006f#32, 0x04013303#32, 0x000043b7#32, 0x73138393#32, 0x027302b3#32, 0x02733333#32, 0x03229693#32, 0x00e2d713#32, 0x03231393#32,
  0x00776733#32, 0x00e35793#32, 0x00f60633#32, 0x00d50533#32, 0x00d532b3#32, 0x00e585b3#32, 0x00e5b333#32, 0x00660633#32, 0x005585b3#32, 0x0055b333#32,
  0x00660633#32, 0x0395d293#32, 0x00761613#32, 0x00566633#32, 0x08700393#32, 0x02767633#32, 0x00759593#32, 0x0075d593#32, 0x03961293#32, 0x0055e5b3#32,
  0x00765613#32, 0x00813083#32, 0x00008067#32, 0x003b1293#32, 0x0172e2b3#32, 0x1ff2f293#32, 0x00048313#32, 0xdddff0ef#32, 0x02028063#32, 0x006b5c93#32,
  0x003cb293#32, 0x00029e63#32, 0x825fe0ef#32, 0x00060513#32, 0xe19ff0ef#32, 0xba8ff06f#32, 0x815fe0ef#32, 0xb98ff06f#32, 0x03fb7293#32, 0x00200313#32,
  0x006c8c63#32, 0x0c028393#32, 0x006c9313#32, 0x10028d13#32, 0x006d0d33#32, 0x00c0006f#32, 0x18028393#32, 0x1c028d13#32, 0x03039393#32, 0x007465b3#32,
  0xfdcfe0ef#32, 0x00063303#32, 0x00863383#32, 0x04613423#32, 0x04713823#32, 0x01063303#32, 0x01863383#32, 0x04613c23#32, 0x06713023#32, 0x030d1d13#32,
  0x01a46d33#32, 0x01a53423#32, 0x00000073#32, 0x04810513#32, 0x00060593#32, 0x000c8613#32, 0xe29ff0ef#32, 0xb28ff06f#32]

/-- Reads the two HN payloads at 0x1010 and the answer at 0x1040. Saves the pair
residue in x20. Hashes two repeat frames (step 0 and 1), then folds and packs
the answer as in `rootPack_words`, leaving the key at 0x1040. -/
def CODE_pk_chain : List (BitVec 32) := [
  0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000293#32, 0x00500a93#32, 0x01053683#32, 0x01853703#32, 0x02053783#32,
  0x02853803#32, 0x0136d693#32, 0x0137d793#32, 0x03577733#32, 0x03587833#32, 0x00f686b3#32, 0x01070733#32, 0x00171713#32,
  0x00e686b3#32, 0x0356fa33#32, 0x40002337#32, 0xd0030313#32, 0x00131313#32, 0x00053423#32, 0x02053823#32, 0x02053c23#32,
  0x00653023#32, 0x00063383#32, 0x00753823#32, 0x00863383#32, 0x00753c23#32, 0x01063383#32, 0x02753023#32, 0x01863383#32,
  0x02753423#32, 0x00000073#32, 0x00100393#32, 0x02139393#32, 0x00730333#32, 0x00653023#32, 0x00063383#32, 0x00753823#32,
  0x00863383#32, 0x00753c23#32, 0x01063383#32, 0x02753023#32, 0x01863383#32, 0x02753423#32, 0x00000073#32, 0x00063683#32,
  0x00863703#32, 0x01063803#32, 0x01863883#32, 0x010686b3#32, 0x0106b333#32, 0x01170733#32, 0x011737b3#32, 0x00670733#32,
  0x00673333#32, 0x006787b3#32, 0x035787b3#32, 0x0356b333#32, 0x035686b3#32, 0x035733b3#32, 0x03570733#32, 0x007787b3#32,
  0x00670733#32, 0x00673333#32, 0x006787b3#32, 0x00f686b3#32, 0x00f6b333#32, 0x00670733#32, 0x00673333#32, 0x006686b3#32,
  0x00e6f333#32, 0x00130313#32, 0x00031663#32, 0x00000693#32, 0x00000713#32, 0x014686b3#32, 0x0146b333#32, 0x00670733#32,
  0x00d63023#32, 0x00e63423#32]
/-- The non-top branch resumes at ht_verify[213]. -/
def CODE_vf_root : List (BitVec 32) := [
  0x00300293#32, 0x00540463#32, 0x931ff06f#32]
def CODE_vf_packed : List (BitVec 32) := CODE_pk_chain ++ [0x849ff06f#32]
/-- At the final sibling slot add the recovered residue and the matched low bits.
All other slots resume the original path at ht_verify[177]. -/
def CODE_vf_join : List (BitVec 32) := [
  0x00003337#32, 0x52030313#32, 0x00530663#32, 0x0002b303#32, 0xf40ff06f#32, 0x00500893#32, 0x02003503#32, 0x02803583#32,
  0x03157533#32, 0x0315f5b3#32, 0x00b50533#32, 0x013a5593#32, 0x031af633#32, 0x00161613#32, 0x00c585b3#32, 0x0315f5b3#32,
  0x00550513#32, 0x40b50533#32, 0x03157533#32, 0x01351513#32, 0x0002b303#32, 0x0082b383#32, 0x031335b3#32, 0x03130333#32,
  0x031383b3#32, 0x00b383b3#32, 0x00a30333#32, 0x00a335b3#32, 0x00b383b3#32, 0x02da1593#32, 0x02d5d593#32, 0x00b36333#32,
  0xee0ff06f#32]
def verifyCode : List (BitVec 32) :=
  CODE_vf_start ++ CODE_hout_node_c1 ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_run_chain ++ CODE_leaf_pos ++ CODE_divmod_144_nhtx ++ CODE_divmod_128_64 ++ CODE_unrank_cw ++ CODE_check_hmsg ++ CODE_decode_hmsg_fields ++ CODE_build_dp0_only ++ CODE_unrank_wots ++ CODE_unrank_half ++ CODE_load_le_bytes ++ CODE_load_le_15 ++ CODE_divmod_limbs32 ++ CODE_unpack_sig ++ CODE_bgs_verify ++ CODE_ht_verify ++ CODE_path_slots ++ CODE_fold_buf ++ CODE_run_fold ++ CODE_fold_go ++ (CODE_fold_ok_pad.take 8) ++ CODE_spare_bit ++ CODE_fold_ok ++ CODE_nonce_merge ++ CODE_sm ++ CODE_vf_root ++ CODE_vf_packed ++ CODE_vf_join

/-- The table of the weighted middle words (`CodeW.Dig.midTab`, 255 bytes and a zero), just below the data section. -/
def r0Bytes : List Byte := [
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 1#8, 2#8, 2#8, 2#8, 3#8, 3#8, 4#8, 4#8, 5#8, 5#8, 6#8, 6#8, 6#8, 7#8, 7#8, 7#8,
  7#8, 7#8, 8#8, 8#8, 8#8, 8#8, 8#8, 8#8, 8#8, 8#8, 9#8, 9#8, 9#8, 9#8, 9#8, 10#8, 10#8, 10#8, 11#8, 11#8, 12#8, 12#8, 13#8, 13#8, 14#8, 14#8, 15#8, 15#8, 15#8, 16#8, 16#8, 16#8,
  16#8, 17#8, 17#8, 17#8, 18#8, 18#8, 19#8, 19#8, 20#8, 21#8, 22#8, 22#8, 23#8, 23#8, 23#8, 24#8, 24#8, 25#8, 25#8, 26#8, 27#8, 28#8, 29#8, 29#8, 30#8, 30#8, 31#8, 31#8, 32#8, 33#8, 33#8, 34#8,
  34#8, 35#8, 35#8, 36#8, 36#8, 37#8, 38#8, 38#8, 38#8, 39#8, 39#8, 39#8, 40#8, 40#8, 40#8, 41#8, 41#8, 41#8, 42#8, 42#8, 42#8, 42#8, 42#8, 43#8, 43#8, 44#8, 44#8, 45#8, 46#8, 47#8, 47#8, 48#8,
  48#8, 49#8, 49#8, 49#8, 49#8, 49#8, 50#8, 50#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 56#8, 57#8, 57#8, 58#8, 59#8, 60#8, 61#8, 62#8, 63#8, 64#8, 65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8,
  72#8, 73#8, 74#8, 75#8, 75#8, 76#8, 76#8, 76#8, 77#8, 77#8, 77#8, 78#8, 79#8, 80#8, 81#8, 82#8, 82#8, 83#8, 83#8, 84#8, 84#8, 85#8, 86#8, 87#8, 88#8, 89#8, 90#8, 94#8, 95#8, 96#8, 97#8, 98#8,
  99#8, 100#8, 101#8, 102#8, 103#8, 103#8, 104#8, 104#8, 105#8, 105#8, 106#8, 107#8, 108#8, 109#8, 110#8, 110#8, 111#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8, 120#8, 121#8, 122#8, 123#8, 124#8, 125#8, 125#8,
  126#8, 126#8, 127#8, 128#8, 129#8, 130#8, 130#8, 131#8, 132#8, 133#8, 134#8, 135#8, 136#8, 137#8, 138#8, 139#8, 140#8, 140#8, 141#8, 141#8, 142#8, 143#8, 144#8, 144#8, 145#8, 146#8, 147#8, 148#8, 149#8, 150#8, 150#8, 0#8]
def r1Bytes : List Byte := [
  0#8, 1#8, 1#8, 2#8, 2#8, 2#8, 3#8, 4#8, 5#8, 5#8, 6#8, 6#8, 6#8, 7#8, 8#8, 9#8, 10#8, 10#8, 11#8, 11#8, 11#8, 12#8, 13#8, 14#8, 15#8, 16#8, 16#8, 17#8, 17#8, 18#8, 19#8, 20#8,
  20#8, 21#8, 21#8, 22#8, 22#8, 23#8, 23#8, 24#8, 25#8, 25#8, 26#8, 26#8, 27#8, 27#8, 28#8, 28#8, 29#8, 29#8, 30#8, 30#8, 31#8, 31#8, 31#8, 32#8, 32#8, 32#8, 33#8, 33#8, 33#8, 34#8, 34#8, 35#8,
  35#8, 36#8, 36#8, 37#8, 37#8, 37#8, 38#8, 38#8, 39#8, 40#8, 40#8, 41#8, 41#8, 42#8, 42#8, 42#8, 43#8, 44#8, 45#8, 46#8, 47#8, 47#8, 48#8, 48#8, 49#8, 50#8, 51#8, 52#8, 52#8, 53#8, 53#8, 54#8,
  55#8, 56#8, 57#8, 57#8, 58#8, 58#8, 59#8, 60#8, 61#8, 61#8, 62#8, 62#8, 63#8, 63#8, 64#8, 64#8, 65#8, 65#8, 66#8, 66#8, 67#8, 67#8, 68#8, 68#8, 69#8, 69#8, 70#8, 70#8, 71#8, 71#8, 71#8, 72#8,
  72#8, 73#8, 74#8, 75#8, 76#8, 76#8, 77#8, 77#8, 78#8, 79#8, 80#8, 81#8, 81#8, 82#8, 82#8, 83#8, 84#8, 85#8, 86#8, 87#8, 87#8, 88#8, 89#8, 90#8, 91#8, 91#8, 92#8, 93#8, 94#8, 94#8, 95#8, 95#8,
  96#8, 96#8, 97#8, 97#8, 98#8, 99#8, 100#8, 100#8, 101#8, 101#8, 102#8, 102#8, 103#8, 104#8, 105#8, 106#8, 106#8, 107#8, 107#8, 108#8, 109#8, 110#8, 111#8, 112#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8,
  119#8, 120#8, 121#8, 122#8, 122#8, 123#8, 124#8, 125#8, 126#8, 126#8, 127#8, 127#8, 128#8, 129#8, 130#8, 131#8, 132#8, 132#8, 133#8, 134#8, 135#8, 136#8, 137#8, 138#8, 139#8, 140#8, 141#8, 142#8, 142#8, 143#8, 143#8, 144#8,
  145#8, 146#8, 146#8, 147#8, 147#8, 148#8, 149#8, 150#8, 151#8, 151#8, 152#8, 153#8, 154#8, 155#8, 156#8, 157#8, 157#8, 158#8, 158#8, 159#8, 159#8, 160#8, 160#8, 161#8, 161#8, 162#8, 163#8, 164#8, 164#8, 165#8, 166#8, 0#8]
def r14Bytes : List Byte := [
  0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 2#8, 2#8, 2#8, 2#8, 3#8, 3#8, 3#8, 4#8, 4#8, 4#8, 5#8, 5#8, 6#8, 6#8, 7#8, 7#8, 8#8, 8#8, 9#8, 10#8, 11#8, 13#8, 13#8,
  13#8, 13#8, 14#8, 14#8, 14#8, 14#8, 15#8, 15#8, 15#8, 15#8, 16#8, 16#8, 16#8, 17#8, 17#8, 17#8, 18#8, 18#8, 18#8, 19#8, 19#8, 20#8, 20#8, 21#8, 21#8, 22#8, 22#8, 23#8, 24#8, 25#8, 26#8, 26#8,
  26#8, 26#8, 27#8, 27#8, 27#8, 28#8, 28#8, 28#8, 29#8, 29#8, 29#8, 30#8, 30#8, 30#8, 31#8, 31#8, 31#8, 32#8, 32#8, 33#8, 33#8, 34#8, 34#8, 35#8, 35#8, 36#8, 36#8, 37#8, 37#8, 38#8, 39#8, 39#8,
  39#8, 40#8, 40#8, 40#8, 41#8, 41#8, 41#8, 42#8, 42#8, 42#8, 43#8, 43#8, 43#8, 44#8, 44#8, 45#8, 45#8, 46#8, 46#8, 47#8, 47#8, 48#8, 48#8, 49#8, 49#8, 50#8, 50#8, 51#8, 51#8, 52#8, 52#8, 53#8,
  53#8, 54#8, 54#8, 55#8, 55#8, 56#8, 56#8, 57#8, 57#8, 58#8, 58#8, 59#8, 59#8, 60#8, 60#8, 61#8, 61#8, 62#8, 62#8, 63#8, 63#8, 64#8, 64#8, 65#8, 66#8, 66#8, 67#8, 67#8, 68#8, 68#8, 69#8, 69#8,
  70#8, 70#8, 71#8, 71#8, 72#8, 72#8, 73#8, 73#8, 74#8, 74#8, 75#8, 75#8, 76#8, 76#8, 77#8, 77#8, 79#8, 80#8, 81#8, 81#8, 82#8, 82#8, 83#8, 83#8, 84#8, 84#8, 85#8, 85#8, 86#8, 86#8, 87#8, 87#8,
  88#8, 88#8, 89#8, 89#8, 89#8, 90#8, 90#8, 90#8, 93#8, 94#8, 95#8, 96#8, 96#8, 97#8, 97#8, 98#8, 98#8, 99#8, 99#8, 100#8, 100#8, 100#8, 101#8, 101#8, 101#8, 102#8, 102#8, 102#8, 103#8, 103#8, 107#8, 108#8,
  109#8, 110#8, 110#8, 111#8, 111#8, 112#8, 112#8, 113#8, 113#8, 113#8, 114#8, 114#8, 114#8, 115#8, 115#8, 115#8, 120#8, 121#8, 122#8, 122#8, 123#8, 123#8, 124#8, 124#8, 124#8, 125#8, 125#8, 125#8, 126#8, 126#8, 126#8, 0#8]
def mtBytes : List Byte := [
  0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 2#8, 2#8, 2#8, 2#8, 3#8, 3#8, 3#8, 3#8, 3#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 5#8, 5#8, 5#8, 5#8, 5#8, 5#8, 5#8, 5#8, 6#8,
  6#8, 6#8, 6#8, 6#8, 6#8, 6#8, 7#8, 7#8, 7#8, 7#8, 7#8, 8#8, 8#8, 8#8, 8#8, 8#8, 9#8, 9#8, 9#8, 9#8, 9#8, 10#8, 10#8, 10#8, 10#8, 10#8, 10#8, 11#8, 11#8, 11#8, 11#8, 11#8,
  11#8, 11#8, 12#8, 12#8, 12#8, 12#8, 12#8, 12#8, 12#8, 12#8, 12#8, 13#8, 13#8, 13#8, 13#8, 13#8, 13#8, 13#8, 14#8, 14#8, 14#8, 14#8, 14#8, 14#8, 15#8, 15#8, 15#8, 15#8, 15#8, 16#8, 16#8, 16#8,
  16#8, 16#8, 17#8, 17#8, 17#8, 17#8, 17#8, 18#8, 18#8, 18#8, 18#8, 18#8, 19#8, 19#8, 19#8, 19#8, 19#8, 19#8, 19#8, 20#8, 20#8, 20#8, 20#8, 20#8, 20#8, 20#8, 21#8, 21#8, 21#8, 21#8, 21#8, 21#8,
  22#8, 22#8, 22#8, 22#8, 22#8, 23#8, 23#8, 23#8, 23#8, 24#8, 24#8, 24#8, 24#8, 25#8, 25#8, 25#8, 25#8, 25#8, 26#8, 26#8, 26#8, 26#8, 26#8, 27#8, 27#8, 27#8, 27#8, 27#8, 27#8, 28#8, 28#8, 28#8,
  28#8, 28#8, 29#8, 29#8, 29#8, 29#8, 30#8, 30#8, 30#8, 30#8, 31#8, 31#8, 31#8, 31#8, 32#8, 32#8, 32#8, 32#8, 32#8, 33#8, 33#8, 33#8, 33#8, 33#8, 34#8, 34#8, 34#8, 34#8, 34#8, 35#8, 35#8, 35#8,
  35#8, 35#8, 36#8, 36#8, 36#8, 36#8, 37#8, 37#8, 37#8, 37#8, 37#8, 38#8, 38#8, 38#8, 38#8, 38#8, 39#8, 39#8, 39#8, 39#8, 39#8, 40#8, 40#8, 40#8, 40#8, 40#8, 41#8, 41#8, 41#8, 41#8, 41#8, 42#8,
  42#8, 42#8, 42#8, 42#8, 42#8, 43#8, 43#8, 43#8, 43#8, 43#8, 43#8, 44#8, 44#8, 44#8, 44#8, 44#8, 44#8, 45#8, 45#8, 45#8, 45#8, 45#8, 45#8, 45#8, 46#8, 46#8, 46#8, 46#8, 46#8, 46#8, 46#8, 0#8]
def roBytes : List Byte := [
  9#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  21#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 54#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 184#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  238#8, 194#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 183#8, 20#8, 18#8, 0#8, 0#8, 0#8, 0#8, 0#8, 234#8, 118#8, 164#8, 113#8, 1#8, 0#8, 0#8, 0#8,
  1#8, 202#8, 234#8, 239#8, 206#8, 210#8, 195#8, 14#8, 142#8, 174#8, 250#8, 41#8, 75#8, 177#8, 0#8, 0#8, 217#8, 144#8, 181#8, 228#8, 129#8, 199#8, 210#8, 184#8,
  0#8, 128#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 224#8, 37#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 10#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 224#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  9#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 22#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 43#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  143#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 116#8, 211#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 244#8, 254#8, 17#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  28#8, 193#8, 249#8, 144#8, 1#8, 0#8, 0#8, 0#8, 36#8, 37#8, 252#8, 45#8, 192#8, 53#8, 122#8, 108#8, 155#8, 141#8, 44#8, 100#8, 112#8, 163#8, 0#8, 0#8,
  149#8, 58#8, 11#8, 47#8, 106#8, 156#8, 125#8, 200#8, 0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 192#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  128#8, 40#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 9#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 19#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 21#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  54#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 184#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 238#8, 194#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  183#8, 20#8, 18#8, 0#8, 0#8, 0#8, 0#8, 0#8, 234#8, 118#8, 164#8, 113#8, 1#8, 0#8, 0#8, 0#8, 1#8, 202#8, 234#8, 239#8, 206#8, 210#8, 195#8, 14#8,
  142#8, 174#8, 250#8, 41#8, 75#8, 177#8, 0#8, 0#8, 217#8, 144#8, 181#8, 228#8, 129#8, 199#8, 210#8, 184#8, 0#8, 128#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 43#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  9#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 156#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 28#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  22#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 43#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 143#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  116#8, 211#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 191#8, 188#8, 19#8, 0#8, 0#8, 0#8, 0#8, 0#8, 28#8, 193#8, 249#8, 144#8, 1#8, 0#8, 0#8, 0#8,
  36#8, 37#8, 252#8, 45#8, 192#8, 53#8, 122#8, 108#8, 155#8, 141#8, 44#8, 100#8, 112#8, 163#8, 0#8, 0#8, 149#8, 58#8, 11#8, 47#8, 106#8, 156#8, 125#8, 200#8,
  0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 56#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 224#8, 45#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 160#8, 23#8, 237#8, 102#8, 240#8, 255#8, 3#8, 0#8, 133#8, 35#8, 66#8, 113#8, 176#8, 179#8, 255#8, 63#8,
  111#8, 158#8, 138#8, 83#8, 20#8, 0#8, 0#8, 0#8, 1#8, 250#8, 14#8, 236#8, 14#8, 250#8, 0#8, 0#8, 10#8, 131#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  196#8, 19#8, 201#8, 25#8, 0#8, 0#8, 0#8, 0#8, 66#8, 166#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 10#8, 71#8, 132#8, 226#8, 96#8, 103#8, 255#8, 127#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 8#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  8#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  12#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 89#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 82#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  89#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 82#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 32#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 143#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 5#8, 6#8, 8#8, 8#8, 4#8, 8#8, 0#8, 1#8,
  6#8, 7#8, 7#8, 4#8, 4#8, 9#8, 4#8, 5#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 9#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 12#8,
  8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 15#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 18#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 21#8,
  8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 24#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 27#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 30#8,
  8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 33#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 36#8, 8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 39#8,
  8#8, 8#8, 6#8, 0#8, 3#8, 9#8, 8#8, 42#8, 9#8, 12#8, 19#8, 0#8, 3#8, 19#8, 11#8, 45#8, 1#8, 3#8, 6#8, 10#8, 15#8, 21#8, 28#8, 35#8,
  42#8, 47#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 8#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 3#8, 6#8, 10#8, 15#8, 20#8, 25#8, 30#8, 33#8, 34#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 5#8, 5#8, 5#8, 4#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 1#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 7#8, 7#8, 6#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 13#8, 13#8, 13#8,
  13#8, 13#8, 13#8, 13#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8,
  1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 8#8, 8#8, 9#8, 6#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 4#8, 5#8,
  5#8, 7#8, 8#8, 9#8, 6#8, 4#8, 3#8, 5#8, 6#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 8#8, 4#8, 8#8, 9#8,
  6#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 4#8, 3#8, 5#8, 6#8, 7#8, 8#8, 9#8,
  6#8, 0#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 8#8, 4#8, 8#8, 9#8, 6#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 4#8,
  5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 4#8, 3#8, 5#8, 6#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 5#8, 5#8, 7#8, 8#8, 8#8, 4#8, 4#8, 8#8,
  9#8, 6#8, 4#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 0#8, 4#8, 5#8, 5#8, 7#8, 8#8, 9#8, 6#8, 4#8, 3#8, 5#8, 6#8, 7#8, 8#8,
  9#8, 6#8, 0#8, 4#8, 5#8, 5#8, 7#8, 8#8]

/-- `roBytes` as 64-bit words. -/
def roWords : List (BitVec 64) := [
  0x9#64, 0x200#64, 0x0#64, 0x15#64, 0x36#64, 0x1b8#64, 0xc2ee#64, 0x1214b7#64,
  0x171a476ea#64, 0xec3d2ceefeaca01#64, 0xb14b29faae8e#64, 0xb8d2c781e4b590d9#64, 0x28000#64, 0x200#64, 0x25e0#64, 0x0#64,
  0xa#64, 0x3e0#64, 0x9#64, 0x16#64, 0x2b#64, 0x18f#64, 0xd374#64, 0x11fef4#64,
  0x190f9c11c#64, 0x6c7a35c02dfc2524#64, 0xa370642c8d9b#64, 0xc87d9c6a2f0b3a95#64, 0x10000#64, 0x3c0#64, 0x2880#64, 0x0#64,
  0x9#64, 0x200#64, 0x13#64, 0x15#64, 0x36#64, 0x1b8#64, 0xc2ee#64, 0x1214b7#64,
  0x171a476ea#64, 0xec3d2ceefeaca01#64, 0xb14b29faae8e#64, 0xb8d2c781e4b590d9#64, 0x28000#64, 0x200#64, 0x2b40#64, 0x0#64,
  0x9#64, 0x19c#64, 0x1c#64, 0x16#64, 0x2b#64, 0x18f#64, 0xd374#64, 0x13bcbf#64,
  0x190f9c11c#64, 0x6c7a35c02dfc2524#64, 0xa370642c8d9b#64, 0xc87d9c6a2f0b3a95#64, 0x10000#64, 0x138#64, 0x2de0#64, 0x0#64,
  0x3fff066ed17a0#64, 0x3fffb3b071422385#64, 0x14538a9e6f#64, 0xfa0eec0efa01#64, 0x830a#64, 0x19c913c4#64, 0x1a642#64, 0x7fff6760e284470a#64,
  0x1#64, 0x1#64, 0x1#64, 0x1#64, 0x8#64, 0x3#64, 0x8#64, 0x5#64,
  0x5#64, 0x20c#64, 0x59#64, 0x52#64, 0x59#64, 0x52#64, 0x20#64, 0x1#64,
  0x8f#64, 0x100080408080605#64, 0x504090404070706#64, 0x908090300060808#64, 0xc08090300060808#64, 0xf08090300060808#64, 0x1208090300060808#64, 0x1508090300060808#64,
  0x1808090300060808#64, 0x1b08090300060808#64, 0x1e08090300060808#64, 0x2108090300060808#64, 0x2408090300060808#64, 0x2708090300060808#64, 0x2a08090300060808#64, 0x2d0b130300130c09#64,
  0x231c150f0a060301#64, 0x2f2a#64, 0x0#64, 0x0#64, 0x807060504030201#64, 0x809#64, 0x0#64, 0x0#64,
  0x101010101010101#64, 0x1#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64,
  0x1e19140f0a060301#64, 0x2221#64, 0x0#64, 0x0#64, 0x505050504030201#64, 0x304#64, 0x0#64, 0x0#64,
  0x101010101#64, 0x0#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64,
  0x707060504030201#64, 0x607#64, 0x0#64, 0x0#64, 0x1010101010101#64, 0x0#64, 0x0#64, 0x0#64,
  0x1#64, 0x0#64, 0x0#64, 0x0#64, 0x807060504030201#64, 0xd0d0d0d0c0b0a09#64, 0xd0d0d0d#64, 0x0#64,
  0x101010101010101#64, 0x101010101010101#64, 0x1010101#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64,
  0x505040406090808#64, 0x504040006090807#64, 0x503040609080705#64, 0x404000609080706#64, 0x908040808070505#64, 0x908070505040406#64, 0x908070505040006#64, 0x908070605030406#64,
  0x807050504040006#64, 0x504040609080408#64, 0x404000609080705#64, 0x304060908070505#64, 0x400060908070605#64, 0x804040808070505#64, 0x807050504040609#64, 0x807050504000609#64,
  0x807060503040609#64, 0x807050504000609#64]
abbrev RO_WORDS : Nat := 178

def vfRawData : List Byte := r0Bytes ++ r1Bytes ++ r14Bytes ++ List.replicate 4480 0#8 ++ mtBytes ++ roBytes
/-- The earlier code is still referenced by the legacy fold and packed proofs. -/
def legacyVerifyImage : Image := ⟨verifyCode, vfRawData⟩
def layout69 : Layout := { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

abbrev RODATA_LO : Nat := 0xfffa70
abbrev RO_R0 : Nat := 0xffe4f0
abbrev RO_MT : Nat := 0xfff970
abbrev RO_HMSG : Nat := 0xfffc70
abbrev RO_HEAD : Nat := 0xfffcb0
abbrev RO_RND : Nat := 0xfffd38
abbrev RO_SW : Nat := 0xfffdb0
abbrev RO_SB : Nat := 0xffff70

/-! ### Labels inside routines (instruction index) -/
abbrev LB_vf_fail : Nat := 97
abbrev LB_hout_t2 : Nat := 1
abbrev LB_rc_init_w0 : Nat := 18
abbrev LB_rc_loop : Nat := 22
abbrev LB_rc_done : Nat := 44
abbrev LB_dm144_sub : Nat := 16
abbrev LB_dm144_done : Nat := 21
abbrev LB_dm128_loop : Nat := 4
abbrev LB_dm128_skip : Nat := 12
abbrev LB_ucw_i_loop : Nat := 10
abbrev LB_ucw_lim_ok : Nat := 14
abbrev LB_ucw_d_loop : Nat := 18
abbrev LB_ucw_pick : Nat := 25
abbrev LB_chm_deep : Nat := 45
abbrev LB_chm_fail : Nat := 49
abbrev LB_dhf_deep : Nat := 21
abbrev LB_dhf_lf4 : Nat := 64
abbrev LB_dhf_lf3 : Nat := 73
abbrev LB_dhf_rk : Nat := 106
abbrev LB_dp0_k_loop : Nat := 6
abbrev LB_dp0_maxs_ok : Nat := 11
abbrev LB_dp0_s_loop : Nat := 19
abbrev LB_uw_split : Nat := 18
abbrev LB_uw_sub : Nat := 25
abbrev LB_uw_found : Nat := 32
abbrev LB_uh_digit : Nat := 1
abbrev LB_uh_scan : Nat := 3
abbrev LB_uh_pick : Nat := 8
abbrev LB_llb_loop : Nat := 3
abbrev LB_dml_loop : Nat := 6
abbrev LB_us_load_limbs : Nat := 7
abbrev LB_us_head_loop : Nat := 24
abbrev LB_us_tri : Nat := 38
abbrev LB_us_r0c_loop : Nat := 101
abbrev LB_us_b120_ge64 : Nat := 109
abbrev LB_us_b120_ge128 : Nat := 114
abbrev LB_us_b120_done : Nat := 116
abbrev LB_us_r1_loop : Nat := 136
abbrev LB_us_fail : Nat := 169
abbrev LB_us_ret : Nat := 170
abbrev LB_bv_round_loop : Nat := 9
abbrev LB_bv_leaf_gl : Nat := 50
abbrev LB_bv_climb_init : Nat := 68
abbrev LB_bv_climb_loop : Nat := 69
abbrev LB_bv_idx_odd : Nat := 127
abbrev LB_bv_do_merge : Nat := 133
abbrev LB_bv_node : Nat := 143
abbrev LB_bv_no_nonce : Nat := 157
abbrev LB_bv_node_c1 : Nat := 162
abbrev LB_bv_node_done : Nat := 164
abbrev LB_bv_round_next : Nat := 169
abbrev LB_bv_mk_loop : Nat := 179
abbrev LB_bv_mk_odd : Nat := 195
abbrev LB_bv_mk_merge : Nat := 201
abbrev LB_bv_top_odd : Nat := 232
abbrev LB_bv_ret : Nat := 238
abbrev LB_hv_layer_loop : Nat := 16
abbrev LB_hv_chain_loop : Nat := 109
abbrev LB_hv_climb_n_ok : Nat := 165
abbrev LB_hv_mk_loop : Nat := 174
abbrev LB_hv_sib_ready : Nat := 176
abbrev LB_hv_mk_odd : Nat := 190
abbrev LB_hv_mk_hash : Nat := 194
abbrev LB_hv_top_odd : Nat := 230
abbrev LB_hv_next_layer : Nat := 236
abbrev LB_hv_ok : Nat := 238
abbrev LB_hv_fail : Nat := 240
abbrev LB_hv_ret : Nat := 241
abbrev LB_ps_deep1 : Nat := 9
abbrev LB_ps_deep3 : Nat := 11
abbrev LB_ps_loop : Nat := 17
abbrev LB_rf_pair : Nat := 11
abbrev LB_rf_steps : Nat := 28
abbrev LB_rf_loop : Nat := 52
abbrev LB_rf_same : Nat := 73
abbrev LB_rf_done : Nat := 78
abbrev LB_fo_loop : Nat := 7
abbrev LB_fo_ret : Nat := 12
abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
theorem codeAt_VF_vf_start : CodeAt legacyVerifyImage VF_PC_vf_start CODE_vf_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 0).take 100 = CODE_vf_start := by decide +kernel
  exact h ▸ List.take_prefix 100 (legacyVerifyImage.code.drop 0)
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1190#64
theorem codeAt_VF_hout_node_c1 : CodeAt legacyVerifyImage VF_PC_hout_node_c1 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 100).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (legacyVerifyImage.code.drop 100)
abbrev VF_PC_hout_nodem : BitVec 64 := 0x11c0#64
theorem codeAt_VF_hout_nodem : CodeAt legacyVerifyImage VF_PC_hout_nodem CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 112).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (legacyVerifyImage.code.drop 112)
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x11f4#64
theorem codeAt_VF_hash_merge_m : CodeAt legacyVerifyImage VF_PC_hash_merge_m CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 125).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (legacyVerifyImage.code.drop 125)
abbrev VF_PC_run_chain : BitVec 64 := 0x1244#64
theorem codeAt_VF_run_chain : CodeAt legacyVerifyImage VF_PC_run_chain CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 145).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (legacyVerifyImage.code.drop 145)
abbrev VF_PC_leaf_pos : BitVec 64 := 0x12f8#64
theorem codeAt_VF_leaf_pos : CodeAt legacyVerifyImage VF_PC_leaf_pos CODE_leaf_pos := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 190).take 7 = CODE_leaf_pos := by decide +kernel
  exact h ▸ List.take_prefix 7 (legacyVerifyImage.code.drop 190)
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x1314#64
theorem codeAt_VF_divmod_144_nhtx : CodeAt legacyVerifyImage VF_PC_divmod_144_nhtx CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 197).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (legacyVerifyImage.code.drop 197)
abbrev VF_PC_divmod_128_64 : BitVec 64 := 0x1378#64
theorem codeAt_VF_divmod_128_64 : CodeAt legacyVerifyImage VF_PC_divmod_128_64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 222).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (legacyVerifyImage.code.drop 222)
abbrev VF_PC_unrank_cw : BitVec 64 := 0x13c0#64
theorem codeAt_VF_unrank_cw : CodeAt legacyVerifyImage VF_PC_unrank_cw CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 240).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (legacyVerifyImage.code.drop 240)
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1440#64
theorem codeAt_VF_check_hmsg : CodeAt legacyVerifyImage VF_PC_check_hmsg CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 272).take 51 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 51 (legacyVerifyImage.code.drop 272)
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x150c#64
theorem codeAt_VF_decode_hmsg_fields : CodeAt legacyVerifyImage VF_PC_decode_hmsg_fields CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 323).take 119 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 119 (legacyVerifyImage.code.drop 323)
abbrev VF_PC_build_dp0_only : BitVec 64 := 0x16e8#64
theorem codeAt_VF_build_dp0_only : CodeAt legacyVerifyImage VF_PC_build_dp0_only CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 442).take 47 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 47 (legacyVerifyImage.code.drop 442)
abbrev VF_PC_unrank_wots : BitVec 64 := 0x17a4#64
theorem codeAt_VF_unrank_wots : CodeAt legacyVerifyImage VF_PC_unrank_wots CODE_unrank_wots := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 489).take 53 = CODE_unrank_wots := by decide +kernel
  exact h ▸ List.take_prefix 53 (legacyVerifyImage.code.drop 489)
abbrev VF_PC_unrank_half : BitVec 64 := 0x1878#64
theorem codeAt_VF_unrank_half : CodeAt legacyVerifyImage VF_PC_unrank_half CODE_unrank_half := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 542).take 15 = CODE_unrank_half := by decide +kernel
  exact h ▸ List.take_prefix 15 (legacyVerifyImage.code.drop 542)
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x18b4#64
theorem codeAt_VF_load_le_bytes : CodeAt legacyVerifyImage VF_PC_load_le_bytes CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 557).take 11 = CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 11 (legacyVerifyImage.code.drop 557)
abbrev VF_PC_load_le_15 : BitVec 64 := 0x18e0#64
theorem codeAt_VF_load_le_15 : CodeAt legacyVerifyImage VF_PC_load_le_15 CODE_load_le_15 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 568).take 43 = CODE_load_le_15 := by decide +kernel
  exact h ▸ List.take_prefix 43 (legacyVerifyImage.code.drop 568)
abbrev VF_PC_divmod_limbs32 : BitVec 64 := 0x198c#64
theorem codeAt_VF_divmod_limbs32 : CodeAt legacyVerifyImage VF_PC_divmod_limbs32 CODE_divmod_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 611).take 16 = CODE_divmod_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 16 (legacyVerifyImage.code.drop 611)
abbrev VF_PC_unpack_sig : BitVec 64 := 0x19cc#64
theorem codeAt_VF_unpack_sig : CodeAt legacyVerifyImage VF_PC_unpack_sig CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 627).take 173 = CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 173 (legacyVerifyImage.code.drop 627)
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1c80#64
theorem codeAt_VF_bgs_verify : CodeAt legacyVerifyImage VF_PC_bgs_verify CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 800).take 241 = CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 241 (legacyVerifyImage.code.drop 800)
abbrev VF_PC_ht_verify : BitVec 64 := 0x2044#64
theorem codeAt_VF_ht_verify : CodeAt legacyVerifyImage VF_PC_ht_verify CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1041).take 244 = CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 244 (legacyVerifyImage.code.drop 1041)
abbrev VF_PC_path_slots : BitVec 64 := 0x2414#64
theorem codeAt_VF_path_slots : CodeAt legacyVerifyImage VF_PC_path_slots CODE_path_slots := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1285).take 58 = CODE_path_slots := by decide +kernel
  exact h ▸ List.take_prefix 58 (legacyVerifyImage.code.drop 1285)
abbrev VF_PC_fold_buf : BitVec 64 := 0x24fc#64
theorem codeAt_VF_fold_buf : CodeAt legacyVerifyImage VF_PC_fold_buf CODE_fold_buf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1343).take 7 = CODE_fold_buf := by decide +kernel
  exact h ▸ List.take_prefix 7 (legacyVerifyImage.code.drop 1343)
abbrev VF_PC_run_fold : BitVec 64 := 0x2518#64
theorem codeAt_VF_run_fold : CodeAt legacyVerifyImage VF_PC_run_fold CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1350).take 79 = CODE_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 79 (legacyVerifyImage.code.drop 1350)
abbrev VF_PC_fold_go : BitVec 64 := 0x2654#64
theorem codeAt_VF_fold_go : CodeAt legacyVerifyImage VF_PC_fold_go CODE_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1429).take 1 = CODE_fold_go := by decide +kernel
  exact h ▸ List.take_prefix 1 (legacyVerifyImage.code.drop 1429)
abbrev VF_PC_fold_ok : BitVec 64 := 0x2690#64
theorem codeAt_VF_fold_ok : CodeAt legacyVerifyImage VF_PC_fold_ok CODE_fold_ok := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1444).take 27 = CODE_fold_ok := by decide +kernel
  exact h ▸ List.take_prefix 27 (legacyVerifyImage.code.drop 1444)
abbrev VF_PC_spare_bit : BitVec 64 := 0x2678#64
theorem codeAt_VF_spare_bit : CodeAt legacyVerifyImage VF_PC_spare_bit CODE_spare_bit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1438).take 6 = CODE_spare_bit := by decide +kernel
  exact h ▸ List.take_prefix 6 (legacyVerifyImage.code.drop 1438)
abbrev VF_PC_nonce_merge : BitVec 64 := 0x26fc#64
theorem codeAt_VF_nonce_merge : CodeAt legacyVerifyImage VF_PC_nonce_merge CODE_nonce_merge := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1471).take 39 = CODE_nonce_merge := by decide +kernel
  exact h ▸ List.take_prefix 39 (legacyVerifyImage.code.drop 1471)

abbrev VF_PC_sm : BitVec 64 := 0x2798#64
theorem codeAt_VF_sm : CodeAt legacyVerifyImage VF_PC_sm CODE_sm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (legacyVerifyImage.code.drop 1510).take 178 = CODE_sm := by decide +kernel
  exact h ▸ List.take_prefix 178 (legacyVerifyImage.code.drop 1510)

/-! ### Word decoding: three routines that call each other -/
abbrev WOTS_unrank_wots : BitVec 64 := 0x42c#64
abbrev WOTS_unrank_half : BitVec 64 := 0x500#64
structure WotsAt (image : Image) (b : BitVec 64) : Prop where
  divmod_128_64 : CodeAt image b CODE_divmod_128_64
  unrank_wots : CodeAt image (b + WOTS_unrank_wots) CODE_unrank_wots
  unrank_half : CodeAt image (b + WOTS_unrank_half) CODE_unrank_half
theorem wotsAt_VF : WotsAt legacyVerifyImage VF_PC_divmod_128_64 := ⟨codeAt_VF_divmod_128_64, codeAt_VF_unrank_wots, codeAt_VF_unrank_half⟩
/-! ### Survive image

The entry retains its return address at 0x1004. The verifier now packs
the message and WOTS code before the BGS verifier and places three
fixed helpers in the 50-word gap of the hypertree code.
The shared data addresses are absolute because the assembly loads them directly.
-/

namespace VTape
def indices : List (BitVec 32) := [0x1b810593#32, 0x000e4303#32, 0x001e4383#32, 0x002e0e13#32, 0x0053d613#32, 0x00c306b3#32, 0x01f3f393#32, 0x00a383b3#32, 0x00650023#32, 0x00150513#32, 0x00130313#32, 0x00d31463#32, 0x40c30333#32, 0xfe7516e3#32, 0xfcb516e3#32]
def dictionary : List (BitVec 32) := [0x33050693#32, 0x00ce0f13#32, 0x00457313#32, 0x00031663#32, 0x000f4783#32, 0x001f0f13#32, 0x00f7f813#32, 0x0047d793#32, 0x00a00313#32, 0x00686e63#32, 0x02680e63#32, 0x00130313#32, 0x02680463#32, 0x000e5703#32, 0x002e0e13#32, 0x02c0006f#32, 0xfc077713#32, 0x01076733#32, 0x04000393#32, 0x010393b3#32, 0x00776733#32, 0x0140006f#32, 0x00000713#32, 0x00000313#32, 0x0280006f#32, 0x00170713#32, 0x03f77393#32, 0x00339613#32, 0x00c383b3#32, 0x00675313#32, 0x00d31313#32, 0x00730333#32, 0x6c130313#32, 0x00331313#32, 0x00652023#32, 0x00450513#32, 0xf6d51ce3#32, 0xfa8fe06f#32]
/-- Yukon V-t (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a): the fold tables come from `FoldGen.tabCode`, these 28 words at 0x3408,
which replace the tape index pass and the dictionary decoder. -/
def tabWords : List (BitVec 32) := [0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32, 0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32, 0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32, 0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]
/-- Yukon V-t: the 18 descriptor halfwords (`FoldGen.descOdd`, `FoldGen.descEven`) and 4 zero bytes, at the
start of the disk. -/
def descDisk : List Byte := [0x00#8,0x00#8,0x02#8,0x00#8,0x04#8,0x00#8,0x05#8,0x00#8,0x77#8,0x0f#8,0x58#8,0x02#8,0x49#8,0xe7#8,0x59#8,0x25#8,0x49#8,0x47#8,0x00#8,0x00#8,0x02#8,0x00#8,0x03#8,0x00#8,0x05#8,0x00#8,0x66#8,0x0f#8,0x47#8,0x03#8,0x38#8,0xe6#8,0x48#8,0x14#8,0x38#8,0x26#8,0x00#8,0x00#8,0x00#8,0x00#8]
theorem descDisk_length : descDisk.length = 40 := rfl
set_option maxRecDepth 8000 in
def payload : List Byte := [0x00#8,0x84#8,0x04#8,0xf1#8,0x0b#8,0x84#8,0x08#8,0x63#8,0x04#8,0xef#8,0x0f#8,0x84#8,0x06#8,0xa5#8,0x04#8,0xec#8,0x13#8,0x84#8,0x06#8,0xa5#8,0x04#8,0xed#8,0x17#8,0xa5#8,0x1c#8,0xf0#8,0x23#8,0xa5#8,0x20#8,0x63#8,0x1c#8,0xee#8,0x28#8,0xa5#8,0x2d#8,0xf0#8,0x34#8,0xc6#8,0x2f#8,0xa5#8,0x2d#8,0xeb#8,0x28#8,0x42#8,0x3a#8,0x63#8,0x30#8,0x84#8,0x2d#8,0xec#8,0x3d#8,0x21#8,0x00#8,0x63#8,0x3e#8,0x76#8,0x3f#8,0xa7#8,0x3e#8,0x76#8,0x44#8,0xc6#8,0x47#8,0x73#8,0x48#8,0xa7#8,0x47#8,0x76#8,0x4d#8,0xe7#8,0x51#8,0x74#8,0x17#8,0x21#8,0x54#8,0xc6#8,0x57#8,0x74#8,0x5a#8,0xa5#8,0x1f#8,0x76#8,0x5a#8,0x21#8,0x5f#8,0x84#8,0x20#8,0x42#8,0x1f#8,0x74#8,0x5a#8,0x42#8,0x63#8,0x63#8,0x21#8,0x21#8,0x1f#8,0x75#8,0x66#8,0x21#8,0x00#8,0x22#8,0x06#8,0xf0#8,0xc2#8,0xff#8,0xc5#8,0x0f#8,0x06#8,0x30#8,0x07#8,0x60#8,0x04#8,0x74#8,0x0b#8,0x21#8,0x43#8,0x65#8,0xa0#8,0xaa#8,0xaa#8,0x0a#8,0xaa#8,0xaa#8,0xaa#8,0xb6#8,0x32#8,0x54#8,0x06#8,0x4b#8,0x65#8,0x10#8,0x32#8,0xb3#8,0x65#8,0x10#8,0x32#8,0x7b#8,0x18#8,0x32#8,0x54#8,0x06#8,0xaa#8,0xaa#8,0xaa#8,0xa0#8,0xaa#8,0xaa#8,0x0a#8,0xb5#8,0x78#8,0x43#8,0x65#8,0x10#8,0x9b#8,0x87#8,0x10#8,0x32#8,0x54#8,0x06#8,0xaa#8,0xaa#8,0xaa#8,0xa0#8,0xaa#8,0xaa#8,0xb3#8,0x89#8,0x37#8,0x54#8,0x06#8,0x21#8,0x0c#8,0x21#8,0x43#8,0xbc#8,0x0c#8,0xaa#8,0xaa#8,0x2b#8,0x43#8,0x05#8,0x3b#8,0x54#8,0x10#8,0xa2#8,0xaa#8,0xa0#8,0x5b#8,0x10#8,0x32#8,0x6b#8,0x17#8,0x32#8,0x54#8,0xa0#8,0xaa#8,0xaa#8,0x4c#8,0x05#8,0x21#8,0xa3#8,0x0a#8,0xaa#8,0x8b#8,0x76#8,0x10#8,0x32#8,0x54#8,0x6c#8,0x32#8,0x54#8,0x10#8,0x5c#8,0x10#8,0x32#8]
set_option maxRecDepth 8000 in
theorem payload_length : payload.length = 216 := rfl
end VTape

namespace Survive

abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
abbrev VF_PC_vf_fail : BitVec 64 := 0x10ec#64
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1b40#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x1b70#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x1140#64
abbrev VF_PC_run_chain : BitVec 64 := 0x1190#64
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x1ba4#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1260#64
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x132c#64
abbrev VF_PC_unrank_wots : BitVec 64 := 0x1524#64
abbrev VF_PC_unrank_half : BitVec 64 := 0x147c#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x15f8#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x19bc#64
abbrev VF_PC_sm : BitVec 64 := 0x1de0#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x2200#64
abbrev VF_PC_top : BitVec 64 := 0x25f4#64
abbrev VF_PC_path_slots : BitVec 64 := 0x2680#64
abbrev VF_PC_route_deep : BitVec 64 := 0x26c0#64
abbrev VF_PC_rank_lookup : BitVec 64 := 0x2a80#64
abbrev VF_PC_mask : BitVec 64 := 0x2b50#64
abbrev VF_PC_fold : BitVec 64 := 0x2bd8#64
abbrev VF_PC_fold_even : BitVec 64 := 0x2be8#64
abbrev VF_PC_fold_odd : BitVec 64 := 0x2c14#64
abbrev VF_PC_boot : BitVec 64 := 0x2e8c#64
abbrev VF_PC_routines : BitVec 64 := 0x10f8#64
abbrev VF_PC_divmod_128_64 : BitVec 64 := VF_PC_routines
abbrev VF_PC_leaf_pos : BitVec 64 := 0x1244#64
abbrev VF_PC_nonce_merge : BitVec 64 := 0x1d7c#64
abbrev PC_vf_root : BitVec 64 := 0x20a8#64
abbrev PC_vf_packed : BitVec 64 := 0x20b4#64

/-- The last 14 words overlap the next routine. -/
def CODE_nonce_merge : List (BitVec 32) := ((((((((((((((((((((Machine.CODE_nonce_merge).set 7 0xe71ff06f#32).set 9 0x08028a63#32).set 13 0x26028463#32).set 21 0x2880006f#32).set 24 0x27c0006f#32).set 25 0xffe30313#32).set 26 0x00c33393#32).set 27 0x04038463#32).set 28 0x00337313#32).set 29 0x00233393#32).set 30 0x02038a63#32).set 31 0x0062d393#32).set 32 0x0033b393#32).set 33 0x0032de13#32).set 34 0x007e7e13#32).set 35 0x003e3e13#32).set 36 0x01c383b3#32).set 37 0x00031863#32).set 38 0x0072fe13#32).set 7 0xe71ff06f#32
def CODE_vf_root : List (BitVec 32) := (Machine.CODE_vf_root).set 2 0xc51ff06f#32

abbrev RO_FOLD_ODD : Nat := 0xff3c90
abbrev RO_FOLD_EVEN : Nat := 0xff42a0
abbrev RO_DP_43 : Nat := 0xff4a40
/-- Virtual base of the cut-two view. Only rows 10 and 11 use this base. -/
abbrev RO_DP_43_CUT2 : Nat := 0xff5d50
abbrev RO_DP_43_TAIL : Nat := 0xff7b28
abbrev RO_DP_54 : Nat := 0xff8e30
abbrev RO_DP_54_CUT1 : Nat := 0xff8e30
abbrev RO_F_MASKS_WIDE : Nat := 0xffcf70
abbrev RO_F_MID : Nat := 0xffcf80
abbrev RO_F_R14 : Nat := 0xffd380
abbrev RO_F_R1_WIDE_CAP : Nat := 0xffd780
abbrev RO_F_R1_WIDE : Nat := 0xffd790
abbrev RO_F_R1_SYN_CAP : Nat := 0xffdf90
abbrev RO_F_R1_SYN : Nat := 0xffdfa0
abbrev RO_F_R1_RAW_CAP : Nat := 0xffe7a0
abbrev RO_F_R1_RAW : Nat := 0xffe7b0
abbrev RO_F_R0 : Nat := 0xffefb0
abbrev RO_TOP_LIMIT : Nat := 0xfff7b0
abbrev RO_SUFFIX_DIVS : Nat := 0xfff7c0
abbrev RODATA_LO : Nat := 0xfffa70
abbrev RO_META : Nat := RODATA_LO
abbrev RO_HMSG : Nat := RODATA_LO + 512
abbrev RO_F_ROUNDS : Nat := RODATA_LO + 712
abbrev STACK_TOP : Nat := 0xfa0000
abbrev STACK_BOTTOM : Nat := 0xf80000

/-- The hexadecimal chunks record the VCYC machine words and short tables. -/
private def hexDigit (b : UInt8) : Nat :=
  if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 87

private def hexWord (bytes : ByteArray) (digits start : Nat) : Nat :=
  (List.range digits).foldl (fun value i => 16 * value + hexDigit bytes[start+i]!) 0

private def hexChunk (bits digits : Nat) (chunk : Nat × String) : List (BitVec bits) :=
  let bytes := chunk.2.toUTF8
  (List.range chunk.1).map fun i => BitVec.ofNat bits (hexWord bytes digits (i * digits))

private theorem hexChunk_length (bits digits : Nat) (chunk : Nat × String) :
    (hexChunk bits digits chunk).length = chunk.1 := by
  simp [hexChunk]

private def hexBytes (chunks : List (Nat × String)) : List Byte := chunks.flatMap (hexChunk 8 2)

private theorem hexBytes_length (chunks : List (Nat × String)) :
    (hexBytes chunks).length = (chunks.map Prod.fst).sum := by
  simp [hexBytes, hexChunk_length]


/-- VCYC instruction indices 0 through 61. -/
private def entryHex : List (Nat × String) := [
  (12, "161000ef0e05046300001537003002930055302300001337060303130003338300833e030075342301c5382303003383"),
  (12, "00753c2303803383027530230400338302753423048033830275382302053c2300000293040005930000163704060613"),
  (12, "000000731fc000ef08050263000584132bc000ef5800106f608010ef06050863578000ef000504930005891300060993"),
  (12, "00068a1300070a9300078b1301c0006f000432830054b0230004b423010484930a0485137110006f105000ef02050863"),
  (12, "000012b7040282930002b3030200338300731e630082b303028033830073186300100293000005130000007300100293"),
  (2, "0010051300000073")]

/-- VCYC instruction indices 62 through 1155. -/
private def oldRoutinesHex : List (Nat × String) := [
  (12, "02c5d6b302c5f2b300000313040003930012929303f55e1301c2e2b3001515130013131300c2e66340c282b300136313"),
  (12, "fff38393fc039ee300030513000685930002861300008067000013370018939300e3e3b302839393007563b300733023"),
  (12, "00b3342300c3382300d33c2302f33023030334230203382302033c230000029300030513040005930000163704060613"),
  (12, "00000073000080670a08086300050e1300058e9300060f130000153700e5342302053023020534230205382302053c23"),
  (12, "0000029304000593000016370406061308700713000796630008846308f00713021793130066e6b30010089302189893"),
  (12, "028f13930076e3330065302301c5382301d53c230000007300063e0300863e8301063f8302efffb308700713007e9e93"),
  (12, "007ede93039f9393007eeeb3007fdf13011686b3fff80813fa081ce3000e0513000e8593000f06130000806700b532b3"),
  (12, "fff282930015d5930055f5b340b50533405005b300008067000012b70402829301000337c70303130082b70301a75713"),
  (12, "000333830a7774630102b7830097d793008333830877fc630182b8030008581303833383087874630103338302775e33"),
  (12, "02033383027e0e330183338302785eb301de0e3302833383067e726303033383027e75b30002bf03009f56931ff6f693"),
  (12, "0270039302775e3308700393027e7e33004e1e13019f5e9300fefe9301de0e3361800e93005003930000061301de6863"),
  (12, "41de0e330060039313800613027e5e3301c6063300100513000080670000051300008067000012b7040282930a028f93"),
  (12, "0002b7030082b78301a7d3130270039302737e33007e1e1301275e9307fefe9301de0e3300001eb72c0e8e9300500393"),
  (12, "0000081301de686341de0e33006003933c000813027e5e3301c808331ff77393007fb423010fb82300dfbc2302cfb023"),
  (12, "00981e1301c3e3b301369e1301c3e3b301c61e1301c3e3b3007fb0233c08339313863e1301c383b300600e13407e03b3"),
  (12, "027fbc2301d75e13fff00e93007e9eb3fffece9301de7e3303cfb8230237531302f79e93012ede9301d3633361c0106f"),
  (12, "0084628300c46303fe54b023fe64b82301040413240485130640006f3c0288130708089301080f1300f37e9300435313"),
  (12, "01d8302309c83023004e1e1301de6e331ffe7e1300880813ffe860e300737e930033531301d8302309c83023003e1e13"),
  (12, "01de6e331ffe7e1300880813ff1860e30068302309c830235bc0106f000407134ad0106ffff7029303f282b301e03333"),
  (12, "406282b30092d31359000393026383330012d3930013839300339393006383b340780833407585b300058e1300329293"),
  (12, "00580633010607b300b67663ff858593ff9ff06f40b782b300b2fc630002b2830255626340550533ff858593fe9ff06f"),
  (12, "0005b2830055686340550533ff858593fd5ff06f40be0333003353130066b02300868693fff7071341e585b341e80833"),
  (12, "00000f13f60710e300008067fd01011300113023008134230091382301213c23033130230605340302045f130004041b"),
  (12, "0004081301853903ff590913078534830384df93008498930288d8930004849b000432830004b78302f283b302f2be33"),
  (12, "03c6646301c614630275e0630075beb3407585b341c6063341d6063300840413ff848493fcdff06f0005851300060593"),
  (12, "00078613b4dff0ef0006099300040593000016b72606869300b00713eb9ff0ef00098513000485930009071300088813"),
  (12, "ea5ff0ef00013083008134030101348301813903020139830301011300008067f701011300113023000012b70e028293"),
  (12, "0002b40300e00493000009130000099300000a1300048513010002b7d382829300349313006282b3065134230042ca83"),
  (12, "000012b740028293006282b30002bb830802bb031002b5830000163724060613428010ef030b139300746c3300e00293"),
  (12, "04549c6300200a93000022b70002b5030082b5830102b6032000e6b730068693010b92930056e6b3000c0713000012b7"),
  (12, "240282930102b80301100313410307b300100893ae5ff0ef000509130005899300060a1304c0006f4000051300c49293"),
  (12, "00556533010b929300556533000c05930009061300098693000a0713000c8793000d0813000d88931050006f08700693"),
  (12, "448000ef000509130005899300060a1300000c93419a8d33fffd0d130681328301a282b30002cd830009051300098593"),
  (12, "000a06133000069300c492930056e6b3010b92930056e6b301cd12930056e6b3000c071300000793000d881300000893"),
  (12, "a39ff0ef06a1382306b13c2308c13023068132830072c28301a282b30052929300002337005302b30002b5030082b583"),
  (12, "0102b603001bc3933000069300c492930056e6b3010392930056e6b301cd12930056e6b3000c0713000012b724028293"),
  (12, "003d1313006282b30002b803410d87b3000008939c5ff0ef001bf2930202906300050793000588130006089307013603"),
  (12, "078136830801370301c0006f000607130005869300050613070137830781380308013883001bdb93020d126302048063"),
  (12, "000609130006899300070a1300078c9300080d1300088d9306c0006f00c4951350050513010b92930055653301cd1293"),
  (12, "00556533000c0593003d42930054e2b300029a63000022b7a402b28302129293005565338d5ff0ef01a4e2b300029663"),
  (12, "2f8000ef00c0006f087006932bc000ef000509130005899300060a13001c8c93e75ceae3fff48493d604dee3000012b7"),
  (12, "110282930002bb8300000c930082ba83fffa8a9300003b370a0b0b13005c9293005b02b37ed0006f000010b700408093"),
  (12, "00fa01371250006f001bfe13020e10630009061300098693000a071300030793000388130000089301c0006f00030613"),
  (12, "00038693000007130009079300098813000a0893001bdb9360000513010b92930055653301cc92930055653300040593"),
  (12, "809ff0ef234000ef000509130005899300060a13001c8c93f75ceae3005a9393007b03b37910006f00008f3704800f93"),
  (12, "00ff45377680006f00000393001bfe13020e10630009051300098593000a061300028693000307130003879301c0006f"),
  (12, "0002851300030593000386130009069300098713000a0793000130830901011300008067f60101130011302306a13423"),
  (12, "06b1382306c13c2308d1302308e1342308f13823000012b71182b28300529293000033370a030313006282b308513c23"),
  (12, "00000413010002b7a702829300741313006284b3000012b70e0282930002b3030004b3830104be0301c383b300735933"),
  (12, "00341393007282b30082b983000012b707028293007282b30002b3030781338309013e0300400e9300841f1301eeeeb3"),
  (12, "00c99f1301eeeeb301831f1301eeeeb303039f1301eeeeb3031e1f1301eeeeb30000153701d530230125342306813303"),
  (12, "0701338308013e0308813e830065382300753c2303c5302303d534230205382302053c23000002930400059300001637"),
  (12, "04060613000000730006350300863583010636030484b6830504b7030584b7830cc000ef0404b283285576630304b303"),
  (12, "026573b3000012b700441e1301c28e330a8e3e830a0e3e03026e0f33026e3fb3026e8e3301cf8fb3007f0f33007f3e33"),
  (12, "01cf8fb3038fde1308700e9325de746337e2b02337f2b4236690006f000485139edff0ef0b00106f000012b704028293"),
  (12, "0002b5030082b5830102b30302d37333007595930075d593039313930075e5b3007356130000806708700393000012b7"),
  (12, "040282930002b5030082b5830102b30302737333008595930085d593038313130065e5b3000006130000806703061293"),
  (12, "01f2d29302f5d3130062e2b302f2b3b302d38e3302d3beb302e38f3301ee8eb341c50f3301c53fb341d58eb341fe8eb3"),
  (12, "02eee06300ee946300df6c6300df3fb340df0f3340ee8eb341fe8eb30013839300038513000f0593000e861300008067"),
  (10, "012534230000029304000593000016370406061300000073f51ff0ef00050a1300058a9300000b13"),
  (10, "0004bb830030029300540463fffb8b93000985130684b583dfcff0ef00050c9300058d1309813c03"),
  (12, "000012b73602829300c0006f000c0293020c0c134b50006f0001041300ff54b7a40484930880006f0000071300000893"),
  (12, "001cfe13000e1c63000a0613000a869300030793000388130140006f0003061300038693000a0793000a8813001cdc93"),
  (12, "2000051300c4129300556533010c92930055653301cd1293005565330165653300000b1300090593c60ff0efe8dff0ef"),
  (12, "00050a1300058a93001d0d13f77d68e33b00006f065404634650006f00fe15b780058593001003932180106f00000e13"),
  (12, "020c0c1309813c23001cfe93020e9063074134230751382307613c23086130230871342309c1382301c0006f06613423"),
  (12, "0671382307c13c2309413023095134230961382300140413c9dff06f001005130080006f00000513000130830a010113"),
  (12, "00008067000022b700341393007282b3a202b383021393930073633300653023e71ff06f0013729308028a63005b5c93"),
  (12, "007cfc93003cb2932602846311fb729300200313006c8c6306028393005c931308028d13006d0d332880006f0c028393"),
  (12, "0e028d1327c0006fffe3031300c3339304038463003373130023339302038a630062d3930033b3930032de13007e7e13"),
  (12, "003e3e1301c383b3000318630072fe13003e3e1301c383b30023b293000080670010029300008067f6dff06f00008067"),
  (12, "01853283010533030085358300053503087003930192d613027657330276763303061613027292930102d29300566633"),
  (12, "0293529300566633027656b302767633020717130106d293005767330306969303061613017313130103531300666633"),
  (12, "0395d29300566633027652b30056e6b30000079302767633007595930075d593039612930055e5b30076561300008067"),
  (12, "0011342300b1382300c13c23f65ff0ef02a1302302b1342302c1382302d13c2304e1302301013503f49ff0ef0ac003ef"),
  (12, "02013683028137030301378300f60633098003ef01813283fff28293020286630381330308700393027302b302733333"),
  (12, "039296930072d71303931393007767330073579302c0006f04013303000043b773138393027302b30273333303229693"),
  (12, "00e2d713032313930077673300e3579300f60633034003ef0395d2930076161300566633087003930276763300759593"),
  (12, "0075d593039612930055e5b300765613008130830000806700d5053300d532b300e585b300e5b33300660633005585b3"),
  (12, "0055b3330066063300038067008462830054b0230004b4230044041301048493fea496e3210485130054b0230004b423"),
  (12, "01048493fea49ae3c08ff06f003b12930172e2b31ff2f2930004831334d000ef02028063006b5c93003cb29300029e63"),
  (12, "928ff0ef00060513e19ff0efed8ff06f918ff0efec8ff06f03fb729300200313006c8c630c028393006c931310028d13"),
  (12, "006d0d3300c0006f180283931c028d1303039393007465b38e0ff0ef0006330300863383046134230471382301063303"),
  (12, "0186338304613c2306713023030d1d1301a46d3301a53423000000730481051300060593000c8613e29ff0efe58ff06f"),
  (12, "0030029300540463c51ff06f0000153704000593040506130000029300500a930000333753033a0302c0006fc9050513"),
  (12, "02a0061300700693505000ef03500613006006934f9000efb81ff06f000000130356fa3340002337d003031300131313"),
  (12, "000534230205382302053c230065302300063383007538230086338300753c2301063383027530230186338302753423"),
  (12, "0000007300100393021393930073033301e31393fc03c4e300063683008637030106380301863883010686b30106b333"),
  (12, "01170733011737b30067073300673333006787b3035787b30356b333035686b3035733b303570733007787b300670733"),
  (12, "00673333006787b300f686b300f6b3330067073300673333006686b300e6f33300130313000316630000069300000713"),
  (12, "014686b30146b3330067073300d6302300e63423b89ff06f00043283fe54bc2300840413250485130004b02300848493"),
  (2, "fea49ce3ed4ff06f")]

/-- The prologue through the salt branch. -/
private def unpackPrologue : List (BitVec 32) := [
  0x45000413#32, 0x000044b7#32, 0x00001937#32, 0x000059b7#32,
  0xc0043303#32, 0xc0843383#32, 0x02539393#32, 0x0253d393#32,
  0x06693023#32, 0x06793423#32, 0xfd333e13#32, 0x001e4e13#32,
  0x01c383b3#32, 0x01b3d393#32, 0x00038463#32, 0xeb1fe06f#32]

/-- VCYC instruction indices 1470 through 1504. -/
private def topHex : List (Nat × String) := [
  (12, "000012b70902b3030982b3830001b5b72855859302b33e3302b383b301c383b302b303330083033300833e3301c383b3"),
  (12, "00fff5b77b0585930005b58300b3e463ab9fe06f002805b70005859302b33e3302b383b301c383b302b3033300003537"),
  (11, "526530235275342302003583028036030050069302d5f5b302d6763300c585b302d5f5b352b538239fdfe06f")]

/-- VCYC instruction indices 1647 through 1846. -/
private def helpersHex : List (Nat × String) := [
  (12, "0102be030182be8303c97f3303c9ffb303df8fb301ff0f3303cf7f330002b3030082b38301e3033301e33f3301e383b3"),
  (12, "ff9fe06f0103be030183be8303c97f3303c9ffb303df8fb301ff0f3303cf7f330003b2830083b30301e282b301e2bf33"),
  (12, "01e30333854ff06f00003e37520e0e1301c2946307c0006f0102be030182be8303ca7f3303caffb303df8fb301ff0f33"),
  (12, "03cf7f330002b3030082b38301e3033301e33f3301e383b3b20ff06f010c3e03018c3e8303ca7f3303caffb303df8fb3"),
  (12, "01ff0f3303cf7f33000c3303008c338301e3033301e33f3301e383b3b80ff06f00100e1337c2b8233602bc23990ff06f"),
  (12, "00280e37000e0e1300100eb7000e8e9303ca7f3303caffb303df8fb301ff0f3303cf7f3300080e37000e0e1303cf5eb3"),
  (12, "03cf7f330102bf83005f8f9341df8fb300500e9303dfffb303cf8fb301ff0f330002b3030082b38301e3033301e33f33"),
  (12, "01e383b3a74ff06f0117de931ffefe934dd2b0230102be831ffefe934dd2b4239edfe06f0ff0039301a7d31300001e37"),
  (12, "491e0e1303c3533302737333106830230a0808130102b3030093531303080f1306080f9302737e330273533301c83023"),
  (12, "00880813ffe868e30182b303030f0f13fff862e30000806702048c630010029302549263000012b71182b30300400293"),
  (12, "04531e63005b53130033331302031c6301c0006f00e0029304548e630640006f00fff337fb0303130640006f00ffe337"),
  (12, "7b03031300ffe2b77a0282930651342304c0006f00ffe337fa03031300ffe2b7f9028293065134230340006f00ffd337"),
  (12, "7903031300ffd2b7780282930651342301c0006f00ffd337380303130100006f00ffd337f80303130040006f00259593"),
  (12, "00b303330003428300563023001342830056342300234283005638230033428300563c230000806700049463cd4ff06f"),
  (12, "000013b71183b38300400e1301c39463a78ff06f0010039300749863004b12930172e2b31ff2f29300ffd337f7030313"),
  (12, "00930333000343030062d3930033b3930032de13007e7e13003e3e130013939301c3e3b30072fe13003e3e1300139393"),
  (8, "01c3e3b3007352b30012f2930002886300100313006494639d4ff06f00008067")]

/-- VCYC instruction indices 1847 through 2060. -/
-- Keep x24 as the unmodified chain header base. The last three stores
-- accumulate leaf high bits into x15, starting with x24 at the first root.
private def foldHex : List (Nat × String) := [
  (5, "088485130004b02300848493fea49ce326c0006f"),
  (11, "0014729300001a37260a0a130704ba8300000b1300ff4bb72a2b8b930d800f9379a00f13000a0c131ff00393"),
  (12, "00028c639f0b8b93fd4f8f93e74f0f13008c0c1320038393fb8c02930a82b303002313130173033300035303006b6b33"),
  (12, "0082829301fb8bb3ff8292e341eb8bb3907b1a6300003b37600b0b1300c41c1301099313006c6c330400059301b59c93"),
  (12, "00001d37040d061308700d9300000293012d3423020d3023020d3423020d3823020d3c232d0b0793fb8787930127b823"),
  (5, "ff679ce31e0b34231e0b382300000713000b8b13"),
  (12, "0014731300c3031303f30333406b8bb30020009302878793000b889301fb8bb3000abe03008abe83010abf03020a8a93"),
  (12, "000a3803008a0a1308080a630204b3030384b383007733b3fff303134073033301c716930186e6b34103033302131313"),
  (12, "0066e6b30028151300a888b3000d0513028f131300d363330168ea630008d503ffc88893ff8533830073633300653023"),
  (12, "01c5382301d53c230000007300063e0300863e8301063f0303bf7f33007e9e93007ede93039f1313006eeeb3007f5f13"),
  (12, "019686b3fff80813fa0814e301c7b02301d7b423010787930010d09302af1f1301e0e0b3001707130070f31300030863"),
  (12, "f36b94e3010787930010d09300c78e63fa17bc2301200313f06764e3fe8d079300400093f01ff06f0180e7b31007e313"),
  (12, "000d0513f9dfe06f0090071300015283002101130005202300450513000033375c0303130006039300000e1302de7e33"),
  (12, "001e0e1300f2fe9301de0e3300fe7e130042d29301cf1eb301d3633303fe0eb3006e8eb301d5202300450513fff38393"),
  (12, "fc0396e3fff70713fa0712e300052023004505130000806701848513000432830054b0230084041300848493fea498e3"),
  (8, "00300593038595930604851300b282b30054b02300848493fea49ae3b58ff06f")]

/-- VCYC instruction indices 2061 through 2296. -/
private def bootHex : List (Nat × String) := [
  (12, "00058413000016b700d586b300068593de06871300000793000438030006388300843283008633030104390301063983"),
  (12, "01843a0301863a83010787b3411787b300f6b023005787b3406787b300f6b423012787b3413787b300f6b823014787b3"),
  (12, "415787b300f6bc2300078a63020404130206061302068693fae410e300058413000438030104b0230084041300848493"),
  (10, "fff50513fe0516e3000080670075b02300100513fd9ff0ef01600b130e800c93ea858613000b0513"),
  (12, "f49ff0ef015b0b13ff9b18e3ea85861318f00513f35ff0ef00fea5b780058593eb0586130d200513f21ff0efeb058613"),
  (12, "18f00513f15ff0ef00fe15b78005859300100513f81ff0ef01b00b1301b00b9303500c1310a00c93e5058613000b0513"),
  (12, "ee9ff0ef017b0b33417c0bb3ff9b16e3e50586131bc00513ed1ff0efe58586131bc00513ec5ff0ef01000437d4840413"),
  (12, "00ffd4b7f80484930004328300843303fe54b823fe64bc2301040413030405130304059300000693ff010fb700044703"),
  (12, "001447830024480300344883004449030054498300644a0300744b030010029301429ab3fffa8a93001b729302028263"),
  (12, "000462830054a023050012b7904282930054a2230004a4230004a6230104849300070d130127446300090d1300000b93"),
  (12, "41790e3300078d9301c7c463000e0d9300000c13418e0eb3411e8cb3000cd46300000c930008039301d84463000e8393"),
  (12, "0793c063008c1293005bef33010c9293005f6f33419e82b301829293005f6f330146d8630005b6030085859304000693"),
  (12, "015672b3013282b301465633414686b300028a6301e4a02300448493fff28293fe029ae301ff0f33001c8c93fd93d2e3"),
  (12, "001c0c13f98dd0e3001b8b93f77d52e3002b7293000286630004a0230044849300840413eea414e300058413f81fd06f"),
  (12, "025404130084f31300031663000747830017071300f7f8130047d79300f0031300681663f004b2830240006f01040633"),
  (11, "0000029300c40c6300044303008292930062e2b300140413fec418e30054b02300848493faa498e3a5dff06f")]

/-- In division order, with the first divisor at the highest address. -/
def suffixDivisors : List Nat := [138067200, 84926556, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 332150625, 1660753125, 1793613375, 332150625, 36905625, 1660753125, 66430125, 66430125, 332150625, 273375]

/-- Fill each group to the largest radix product below the 32-bit limb base. -/
private def groupSuffix (digits : List Nat) (revGroup : List Nat) (product : Nat) :
    List (List Nat) :=
  match digits with
  | [] => if revGroup.isEmpty then [] else [revGroup.reverse]
  | radix :: rest =>
    if product * radix < 2 ^ 32 then groupSuffix rest (radix :: revGroup) (product * radix)
    else revGroup.reverse :: groupSuffix rest [radix] radix

def suffixGroups : List (List Nat) := groupSuffix smallRad [] 1

/-- The next group only scans words that can be nonzero at that stage. -/
def suffixLimits : List Nat := suffixDivisors.scanl (· / ·) (2 ^ SMALL_BITS - 1)

def suffixLimbCounts : List Nat := suffixLimits.dropLast.map fun n => (n.log2 + 32) / 32

/-- One step of the long division on the limb in half `h` of the doubleword at x6:
load the limb under the remainder, divide, and store the quotient limb back. -/
def suffixHalfCode (h : Nat) : List (BitVec 32) :=
  [BitVec.ofNat 32 (0x00036383 + 4 * h * 2 ^ 20), 0x02059593#32, 0x0075e5b3#32,
   0x0255d3b3#32, 0x0255f5b3#32, BitVec.ofNat 32 (0x00732023 + 4 * h * 2 ^ 7)]

/-- The scan clears the remainder, points x6 at the doubleword of the top limb, whose index
the caller passes in x31, and enters the loop at that limb's half. -/
def suffixScanHead : List (BitVec 32) :=
  [0x00000593#32, 0x001fd313#32, 0x00331313#32, 0x01330333#32, 0x001ff393#32, 0x00038e63#32]

/-- Before the first group: x15 becomes the base 0xfff800 for the divisor loads, x30 the digit
pointer, and x14 the address of the digit routine, which the jump skips. The routine splits one
digit off the remainder in a1 by the radix in t0, stores it through x30 and returns through x28;
entered one word early it uses the radix 135. -/
def suffixInitCode : List (BitVec 32) :=
  [0x010007b7#32, 0x80078793#32, 0x00048f13#32, 0x01c0076f#32,
   0x08700293#32, 0x0255f333#32, 0x0255d5b3#32, 0x006f3023#32, 0x008f0f13#32, 0x000e0067#32]

/-- Read the installed group divisor through the base register and set the index of the top
limb for the scan. -/
def suffixDivisorCode (i : Nat) : List (BitVec 32) :=
  let addr := RODATA_LO - 16 * (i + 1)
  [BitVec.ofNat 32 (((addr + 2048) % 4096) * 2 ^ 20 + 0x7b283),
   BitVec.ofNat 32 (0xf93 + (suffixLimbCounts.getD i 0 - 1) * 2 ^ 20)]

/-- One call of the digit routine: radix 135 has its own entry, any other radix is passed in t0. -/
def suffixDigitCall (r : Nat) : List (BitVec 32) :=
  if r = 135 then [0x00070e67#32] else [BitVec.ofNat 32 (r * 2 ^ 20 + 0x293), 0x00470e67#32]

/-- Split a grouped remainder and store the digits in wire order. -/
def suffixDigitCode : List Nat → List (BitVec 32)
  | [] => []
  | r :: rest => suffixDigitCall r ++ suffixDigitCode rest

def suffixDigitStart (i : Nat) : Nat := ((suffixGroups.take i).map List.length).sum

/-- Each division gets one link instruction and uses the same scan loop.
Only the digit calls are specific to a group. -/
private def suffixPlainLength (i : Nat) : Nat :=
  3 + (suffixDigitCode (suffixGroups.getD i [])).length

/-- Groups 2 through 33 all divide by 135^4 and store four digits. One loop serves them: its
nine-word setup loads the divisor once, and a bit mask records which groups keep the top limb. -/
def suffixLoopCode : List (BitVec 32) := [
  0x010002b7#32, 0xa4028293#32, 0x0002b283#32, 0x08700e93#32, 0x04020637#32, 0x20160613#32,
  0x02300f93#32, 0x05848f13#32, 0x45848693#32,
  0x26400e6f#32,
  0x03d5f333#32, 0x03d5d5b3#32, 0x006f3023#32, 0x03d5f333#32, 0x03d5d5b3#32, 0x006f3423#32,
  0x03d5f333#32, 0x03d5d5b3#32, 0x006f3823#32, 0x00bf3c23#32, 0x020f0f13#32,
  0x00167313#32, 0x00165613#32, 0x00031463#32, 0xffff8f93#32, 0xfcdf10e3#32]

def suffixInLoop (i : Nat) : Bool := decide (2 ≤ i) && decide (i < 34)

/-- The loop occupies the slot of group 2; the slots of groups 3 through 33 are empty. -/
private def suffixGroupLength (i : Nat) : Nat :=
  if suffixInLoop i then (if i = 2 then 26 else 0) else suffixPlainLength i

def suffixGroupOffset (i : Nat) : Nat :=
  42 + ((List.range i).map suffixGroupLength).sum

def suffixScanStart : Nat := 232

def suffixCallDelta (i : Nat) : Nat :=
  4 * (suffixScanStart - (suffixGroupOffset i + 2))

/-- JAL x28 enters the scan loop. -/
def suffixCallWord (i : Nat) : BitVec 32 :=
  let d := suffixCallDelta i
  BitVec.ofNat 32 (0xe6f + (d / 2 % 1024) * 2 ^ 21 + (d / 2048 % 2) * 2 ^ 20 +
    (d / 4096) * 2 ^ 12)

def suffixGroupCode (i : Nat) : List (BitVec 32) :=
  suffixDivisorCode i ++ [suffixCallWord i] ++
    suffixDigitCode (suffixGroups.getD i [])

private theorem suffixGroupCode_length (i : Nat) : (suffixGroupCode i).length = suffixPlainLength i := by
  simp only [suffixGroupCode, List.length_append, show (suffixDivisorCode i).length = 2 from rfl,
    List.length_cons, List.length_nil, suffixPlainLength]

def suffixSlotCode (i : Nat) : List (BitVec 32) :=
  if suffixInLoop i then (if i = 2 then suffixLoopCode else []) else suffixGroupCode i

private theorem suffixSlotCode_length (i : Nat) : (suffixSlotCode i).length = suffixGroupLength i := by
  unfold suffixSlotCode suffixGroupLength
  split_ifs
  · rfl
  · rfl
  · exact suffixGroupCode_length i

theorem suffixSlotCode_plain (i : Nat) (h : suffixInLoop i = false) :
    suffixSlotCode i = suffixGroupCode i := by
  simp only [suffixSlotCode, h, Bool.false_eq_true, if_false]

/-- The scan loop: the high half and the low half of a doubleword, the step down to the next
doubleword, and the return through x28. -/
def suffixShared : List (BitVec 32) :=
  suffixScanHead ++ (suffixHalfCode 1 ++ (suffixHalfCode 0 ++ [0xff830313#32, 0xfd3376e3#32, 0x000e0067#32]))

theorem suffixShared_length : suffixShared.length = 21 := rfl

def suffixLoadWidth (i : Nat) : Nat := if i = 37 then 19 else 32

/-- Copy the 1,203 suffix bits into the limb area. Each of the nineteen doublewords is put
together from two aligned loads, shifted by the 29 bits at which the suffix starts in its first
word; the last doubleword keeps its low 51 bits, so the final limb is 19 bits wide. -/
def suffixCutCode : List (BitVec 32) := [
  0x62840293#32, 0x00098313#32, 0x09898393#32,
  0x0002be03#32, 0x0082be83#32, 0x01de5e13#32, 0x023e9e93#32, 0x01de6e33#32, 0x01c33023#32,
  0x00828293#32, 0x00830313#32, 0xfe7310e3#32,
  0x0909be03#32, 0x00de1e13#32, 0x00de5e13#32, 0x09c9b823#32]

private def unpackEntryCode : List (BitVec 32) :=
  unpackPrologue ++ (suffixCutCode ++ suffixInitCode)

private def wireLd (base rd d : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((d % 4096) * 2 ^ 20 + base * 2 ^ 15 + 0x3003 + rd * 2 ^ 7)

private def wireSd (base rs d : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((d / 32) * 2 ^ 25 + rs * 2 ^ 20 + base * 2 ^ 15 + 0x3023 + (d % 32) * 2 ^ 7)

/-- The verifier loads a wire field wider than one word from aligned signature memory. -/
def wirePairCode (off width : Nat) : List (BitVec 32) :=
  let d := (8 * (off / 64) + 3072) % 4096
  let k := off % 64
  [wireLd 8 6 d] ++
    (if k = 0 then [wireLd 8 7 (d + 8)] else
      [BitVec.ofNat 32 (0x00035313 + k * 2 ^ 20), wireLd 8 7 (d + 8),
        BitVec.ofNat 32 (0x00039e13 + (64 - k) * 2 ^ 20), 0x01c36333#32,
        BitVec.ofNat 32 (0x0003d393 + k * 2 ^ 20)]) ++
    (if 128 < k + width then
      [wireLd 8 28 (d + 16), BitVec.ofNat 32 (0x000e1e13 + (64 - k) * 2 ^ 20),
        0x01c3e3b3#32] else []) ++
    [BitVec.ofNat 32 (0x00039393 + (128 - width) * 2 ^ 20),
      BitVec.ofNat 32 (0x0003d393 + (128 - width) * 2 ^ 20)]

def wireChainCode (i : Nat) : List (BitVec 32) :=
  -- S-type displacements are signed 12-bit values. The base moves by 4096 at slot 64.
  let d := 32 * (i % 128)
  (if i = 64 then [0x00003a37#32] else []) ++ wirePairCode (91 + 121 * i) 121 ++
    [wireLd 9 5 (80 + 8 * i), 0x03929e13#32, 0x01c3e3b3#32, 0x0072d293#32,
      wireSd 20 6 d, wireSd 20 7 (d + 8), wireSd 20 5 (d + 16)]

def wireCarryOffset (i : Nat) : Nat := if i = 0 then 16184 else 16264 + 105 * (i - 1)

def wireCarryWidth (i : Nat) : Nat := if i = 0 then 80 else 105

def wireCarryCode (i : Nat) : List (BitVec 32) :=
  wirePairCode (wireCarryOffset i) (wireCarryWidth i) ++
    [wireLd 9 5 (40 + 8 * i),
      BitVec.ofNat 32 (0x00029293 + (wireCarryWidth i - 64) * 2 ^ 20), 0x0053e3b3#32,
      wireSd 18 6 (144 + 16 * i), wireSd 18 7 (152 + 16 * i)]

private def wireChainPrefix (i : Nat) : List (BitVec 32) := (List.range i).flatMap wireChainCode
private def wireCarryPrefix (i : Nat) : List (BitVec 32) := (List.range i).flatMap wireCarryCode

def wireChainStart (i : Nat) : Nat := 187 + (wireChainPrefix i).length
/-- Advance an absolute bit offset by 121. Both variable shifts read the low
six bits of the amount. The split left shift also handles zero alignment. -/
def wireChainInit : List (BitVec 32) := [
  0x05b00613#32, 0x05048693#32, 0x47848793#32]

def wireChainLoop : List (BitVec 32) := [
  0x00665593#32, 0x00359593#32, 0x0505b303#32, 0x0585b383#32, 0x0605b803#32,
  0x03f64893#32, 0x00c35333#32, 0x00139593#32, 0x011595b3#32, 0x00b36333#32,
  0x00c3d3b3#32, 0x00181813#32, 0x01181833#32, 0x0103e3b3#32, 0x00739393#32,
  0x0073d393#32, 0x0006b283#32, 0x03929e13#32, 0x01c3e3b3#32, 0x0072d293#32,
  0x006a3023#32, 0x007a3423#32, 0x005a3823#32, 0x07960613#32, 0x00868693#32,
  0x020a0a13#32, 0xf8f69ce3#32]

def wireChainProgram := wireChainInit ++ wireChainLoop

def wireCarryStart (i : Nat) : Nat := 187 + wireChainProgram.length + (wireCarryPrefix i).length

theorem wireChainStart_next (i : Nat) :
    wireChainStart (i + 1) = wireChainStart i + (wireChainCode i).length := by
  simp only [wireChainStart, wireChainPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, Nat.add_assoc]

theorem wireCarryStart_next (i : Nat) :
    wireCarryStart (i + 1) = wireCarryStart i + (wireCarryCode i).length := by
  simp only [wireCarryStart, wireCarryPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, Nat.add_assoc]

private def unpackFieldEntry : List (BitVec 32) := [
  0x0009e283#32, 0x00028463#32, 0xc31fe06f#32, 0x00002a37#32, 0x0004b283#32,
  0xa25a3023#32, 0x0084b283#32, 0xa25a3423#32, 0x0104b283#32, 0xa25a3823#32,
  0x0184b283#32, 0xa25a3c23#32, 0x0204b283#32, 0xa45a3023#32]

private def unpackFieldReturn : List (BitVec 32) := [0x00100513#32, 0x00008067#32]

/-- One field loop serves all 138 wire fields (133 chains, the top quotient, four carried
quotients). It takes the field width in x14 (the shifts read its low six bits, and `sub`
puts the mask shift -width in x29), the slot stride in x31, and returns through x30. -/
def wireFieldBody : List (BitVec 32) := [
  0x00665593#32, 0x00359593#32, 0x0505b303#32, 0x0585b383#32, 0x0605b803#32,
  0x03f64893#32, 0x00c35333#32, 0x00139593#32, 0x011595b3#32, 0x00b36333#32,
  0x00c3d3b3#32, 0x00181813#32, 0x01181833#32, 0x0103e3b3#32, 0x01d393b3#32,
  0x01d3d3b3#32, 0x0006b283#32, 0x00e29e33#32, 0x01c3e3b3#32, 0x01d2d2b3#32,
  0x006a3023#32, 0x007a3423#32, 0x005a3823#32, 0x00e60633#32, 0x00868693#32,
  0x01fa0a33#32, 0xf8f69ce3#32]

/-- The three calls: chains (width 121, stride 32), the top quotient (80, 16) and the
carried quotients (105, 16); the last call falls into the loop and returns for the unpacker. -/
def wireCall1 : List (BitVec 32) := [
  0x05b00613#32, 0x05048693#32, 0x47848793#32, 0x07900713#32, 0x02000f93#32, 0x02c00f6f#32]
def wireCall2 : List (BitVec 32) := [
  0x02848693#32, 0x03048793#32, 0x05000713#32, 0x09090a13#32, 0x01000f93#32, 0x01400f6f#32]
def wireCall3 : List (BitVec 32) := [0x05048793#32, 0x06900713#32, 0x00100513#32, 0x00008f13#32]

private def unpackFieldsCode : List (BitVec 32) :=
  unpackFieldEntry ++ (wireCall1 ++ (wireCall2 ++ (wireCall3 ++
    ([0x40e00eb3#32] ++ (wireFieldBody ++ [0x000f0067#32])))))

private def unpackGroups : List (BitVec 32) := (List.range 43).flatMap suffixSlotCode

/-- The groups fall through to the fields. The shared scan follows the return. -/
def CODE_unpack : List (BitVec 32) :=
  ((unpackEntryCode ++ unpackGroups) ++ unpackFieldsCode) ++ suffixShared

private theorem unpackEntryCode_length : unpackEntryCode.length = 42 := rfl

private theorem unpackFieldsCode_length : unpackFieldsCode.length = 59 := by
  decide +kernel

theorem suffixGroupOffset_next (i : Nat) :
    suffixGroupOffset (i + 1) = suffixGroupOffset i + (suffixSlotCode i).length := by
  simp [suffixGroupOffset, List.range_succ, Nat.add_assoc, suffixSlotCode_length]

theorem suffixGroupOffset_end : suffixGroupOffset 43 = 173 := by decide +kernel

private theorem unpackGroups_length : (unpackEntryCode ++ unpackGroups).length = 173 := by
  rw [List.length_append, unpackEntryCode_length, unpackGroups, List.length_flatMap,
    show (fun i => (suffixSlotCode i).length) = suffixGroupLength from funext suffixSlotCode_length]
  rw [← show suffixGroupOffset 43 = 42 + ((List.range 43).map suffixGroupLength).sum from rfl,
    suffixGroupOffset_end]

private theorem unpackPrefix_length :
    ((unpackEntryCode ++ unpackGroups) ++ unpackFieldsCode).length = 232 := by
  rw [List.length_append, unpackGroups_length, unpackFieldsCode_length]

theorem code_unpack_length : CODE_unpack.length = 253 := by
  rw [CODE_unpack, List.length_append, unpackPrefix_length, suffixShared_length]


def pathOff (f : Fin 4) (i : Nat) :=
  OFF_STREAM + (((routeBits f).take i).map (fun b => 120 - b)).sum

def pathWidth (f : Fin 4) (i : Nat) := 120 - (routeBits f).getD i 0

/-- Select the chain entry for a slot's modulus. The chain is sixteen additions to x28
that fall into the core: entered at position `k` with x28 = 16384 it leaves
m + 1024 * trim in x28, which the core splits; the core computes 2^64 % m itself.
The block proof checks all choices. -/
def pathPadIndex (f : Fin 4) (i : Nat) : Nat :=
  (([1, 90, 54, 540, 60, 36, 216, 72, 80, 16, 32, 320, 64, 128, 256, 512] : List Nat).idxOf ((routeMods f).getD i 1)) % 16

/-- The core splits x28 into the modulus and the high-word trim, derives the radix
residue, and leaves x28 = 16384 for the next chain entry.
It takes the bit offset from x19 and the digit pointer from x5 and advances
both, so a route needs one link per slot.
The two left shifts by 1 and 63-k also implement the k=0 case.
The output pointer advances by one four-word slot on each return. -/
def pathCore : List (BitVec 32) := [
  0x00ae5713#32, 0x3ffe7e13#32, 0x03f9f513#32, 0x0069d593#32, 0x00359593#32, 0x00b405b3#32,
  0x03f54693#32, 0x00548633#32, 0xa2863603#32, 0x00828293#32, 0x0005b303#32, 0x0085b383#32,
  0x0105b803#32, 0x00a35333#32, 0x00139593#32, 0x00d595b3#32, 0x00b36333#32, 0x00a3d3b3#32,
  0x00181813#32, 0x00d81833#32, 0x0103e3b3#32, 0x00e393b3#32, 0x00e3d3b3#32, 0x08000693#32,
  0x40e686b3#32, 0x00d989b3#32, 0x00d61633#32, 0x00c3e3b3#32, 0x03c33833#32, 0x03c383b3#32,
  0x010383b3#32, 0x03c30333#32, 0x41c00533#32, 0x03c57533#32, 0x0a693023#32, 0x0a793423#32,
  0x0bc93823#32, 0x0aa93c23#32, 0x02090913#32, 0x00004e37#32, 0x000f8067#32]

def pathPads : List (BitVec 32) := [
  0xba7e0e13#32, 0x024e0e13#32, 0xa1ae0e13#32, 0x1e0e0e13#32, 0x018e0e13#32, 0xb4ce0e13#32,
  0x090e0e13#32, 0xbf8e0e13#32, 0x040e0e13#32, 0xbf0e0e13#32, 0xae0e0e13#32, 0x100e0e13#32,
  0xbc0e0e13#32, 0xb80e0e13#32, 0xb00e0e13#32, 0x600e0e13#32]

def pathEngine := pathPads ++ pathCore

theorem pathEngine_length : pathEngine.length = 57 := rfl

/-- The chain from entry `i` on, followed by the core. -/
def pathPadCode (i : Nat) := pathEngine.drop i
def pathPadPC (i : Nat) := 0x27d4#64 + BitVec.ofNat 64 (4*i)
def pathCorePC := 0x2814#64

def pathRet := [0x00100513#32, 0x00008067#32]

/-- Route bodies following the path dispatcher. A slot is one link into the pad chain,
preceded by a correction of the digit pointer where the slot order leaves the digit order.
All four classifications now share a single route with seven branches. -/
def pathRoutes : List (BitVec 32) := [
  0x12c00fef#32, 0x00078e63#32, 0x01828293#32, 0x13000fef#32, 0x01d89463#32, 0x12800fef#32,
  0xfe828293#32, 0x40f282b3#32, 0x12000fef#32, 0x0fc00fef#32, 0x10c00fef#32, 0x00f282b3#32,
  0x10800fef#32, 0x10400fef#32, 0x10400fef#32, 0x10800fef#32, 0x10800fef#32, 0x01d89463#32,
  0x01d282b3#32, 0x10000fef#32, 0x01d88463#32, 0x00f282b3#32, 0x0f800fef#32, 0x40f282b3#32,
  0x00078463#32, 0xff828293#32, 0x0c800fef#32, 0x00f282b3#32, 0x0a400fef#32, 0x00089463#32,
  0x0c400fef#32, 0x0bc00fef#32, 0x01de87b3#32, 0x01d282b3#32, 0x0b400fef#32, 0x40f282b3#32,
  0x08c00fef#32, 0x01d282b3#32, 0x0b000fef#32, 0x0b000fef#32, 0x01d282b3#32, 0x0ac00fef#32,
  0x40f282b3#32, 0x06c00fef#32, 0x01d282b3#32, 0x08400fef#32, 0x08000fef#32, 0x01d282b3#32,
  0x07c00fef#32, 0x40f282b3#32, 0x05c00fef#32, 0x01d282b3#32, 0x07800fef#32, 0x07800fef#32,
  0x01d282b3#32, 0x07400fef#32, 0x40f282b3#32, 0x05000fef#32, 0x01d282b3#32, 0x02800fef#32,
  0x000e9463#32, 0x04800fef#32, 0x04000fef#32, 0x04000fef#32, 0x02800fef#32, 0x04400fef#32,
  0x04400fef#32, 0x00100513#32, 0x00008067#32]

theorem pathRoutes_length : pathRoutes.length = 69 := by decide +kernel

/-- Word index in `pathRoutes` at which slot `i` of route `f` starts; index 36 is the return. -/
def pathSlotAt (f : Fin 4) (i : Nat) : Nat :=
  (([[0, 1, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 60, 62, 63, 64, 65, 66, 67],
    [0, 1, 4, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 60, 62, 63, 64, 65, 66, 67],
    [0, 1, 4, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 60, 63, 64, 65, 66, 67],
    [0, 1, 4, 6, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 27, 29, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 60, 63, 64, 65, 66, 67]] : List (List Nat)).getD f.val []).getD i 0

/-- Word index of the slot's own instructions, behind the jump of a joining route. -/
def pathMainAt (f : Fin 4) (i : Nat) : Nat :=
  (([[0, 8, 9, 10, 11, 13, 14, 15, 16, 18, 22, 26, 27, 30, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 61, 62, 63, 64, 65, 66],
    [0, 2, 6, 9, 10, 11, 13, 14, 15, 16, 19, 21, 25, 27, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 61, 62, 63, 64, 65, 66],
    [0, 2, 6, 9, 10, 11, 13, 14, 15, 16, 19, 21, 25, 27, 30, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 62, 63, 64, 65, 66],
    [0, 2, 5, 6, 9, 10, 11, 13, 14, 15, 16, 18, 22, 25, 27, 31, 32, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51, 53, 54, 56, 58, 62, 63, 64, 65, 66]] : List (List Nat)).getD f.val []).getD i 0

/-- Instructions before the slot's own ones: the jump of a joining route. -/
def pathPreLen (f : Fin 4) (i : Nat) : Nat :=
  (([[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]] : List (List Nat)).getD f.val []).getD i 0

/-- A slot is its link, with a digit-pointer correction in front where needed. -/
def pathItemLen (f : Fin 4) (i : Nat) : Nat :=
  (([[1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 3, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1],
    [1, 2, 3, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 3, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1],
    [1, 2, 3, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 3, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1],
    [1, 2, 1, 3, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 1, 3, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1]] : List (List Nat)).getD f.val []).getD i 0

/-- The dispatcher starts the digit pointer in x5, the bit offset in x19 and the chain base in x28,
then stores the scaled classification bits in x17 and x29 and their sum in x15. -/
private def dispatchCode : List (BitVec 32) := [
  0x00001437#32, 0x85040413#32, 0x000044b7#32, 0x00003937#32, 0x20040293#32, 0x6a02b303#32,
  0x6b02b383#32, 0x12c00993#32, 0x00004e37#32, 0x3c033313#32, 0x1383b393#32, 0x00134893#32,
  0x0013ce93#32, 0x00389893#32, 0x003e9e93#32, 0x01d887b3#32]

/-- The dispatch followed by the four path routes. -/
def CODE_pathDeep : List (BitVec 32) := dispatchCode ++ pathRoutes

theorem code_pathDeep_length : CODE_pathDeep.length = 85 := by decide +kernel

def verifyCode : List (BitVec 32) :=
  entryHex.flatMap (hexChunk 32 8) ++
  oldRoutinesHex.flatMap (hexChunk 32 8) ++
  CODE_unpack ++
  topHex.flatMap (hexChunk 32 8) ++
  CODE_pathDeep ++
  pathEngine ++
  helpersHex.flatMap (hexChunk 32 8) ++
  foldHex.flatMap (hexChunk 32 8) ++
  bootHex.flatMap (hexChunk 32 8)

set_option maxRecDepth 8192 in
theorem verifyCode_length : verifyCode.length = 2144 := by
  simp only [verifyCode, code_unpack_length, code_pathDeep_length, pathEngine_length, List.length_append, List.length_flatMap, hexChunk_length]
  decide +kernel


private def wideMasks : List (Nat × String) := [
  (16, "007fd73fffff173fffff173fffff0000")]

/-- Four bytes per weighted rank. Three-digit words have a zero fourth byte. -/
def rankRow (ds : List Nat) : List Byte :=
  (List.range 4).map fun j => BitVec.ofNat 8 (ds.getD j 0)

/-- The 255-rank tables end with four more zero bytes for alignment. -/
def rankTable (U ow r : Nat) : List Byte :=
  (CodeW.wordsAt U ow r).flatMap rankRow ++ List.replicate (if r < 2 then 0 else 4) 0

theorem rankTable_length (U ow r : Nat) (hr : r < 15) :
    (rankTable U ow r).length = if r < 2 then 2048 else 1024 := by
  simp only [rankTable, List.length_append, List.length_replicate, List.length_flatMap, rankRow,
    List.length_map, List.length_range, List.map_const', List.sum_replicate,
    (CodeW.wordsAt_ok U ow r hr).1, CodeW.roundN]
  split <;> rfl

private def f_r1_raw_cap : List (Nat × String) := [
  (16, "06060705040900050000000000000000")]

private def f_r1_syn_cap : List (Nat × String) := [
  (16, "05060705040900050000000000000000")]

private def f_r1_wide_cap : List (Nat × String) := [
  (16, "07070603040900050000000000000000")]

private def fold_even : List (Nat × String) := [
  (48, "00000000083601005036030098360700e0360f0028371f0070373f0008363f0050363f0098363f00e0363f0028373f00"),
  (48, "70373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f00"),
  (48, "70373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f00"),
  (48, "70373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f00"),
  (48, "70373f0008363f0050363f0098363f00e0363f0028373f000000000098360400e0360c0028371c0070373c0008363d00"),
  (48, "50363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f00"),
  (48, "50363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f00"),
  (48, "50363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f00"),
  (48, "50363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f00"),
  (48, "00000000e036080028371800703738000836390050363b0098363f00e0363f0028373f0070373f0008363f0050363f00"),
  (48, "98363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f00"),
  (48, "98363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f00"),
  (48, "98363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f00"),
  (48, "98363f00e0363f0028373f0070373f0008363f0050363f000000000070372000083621005036230098362700e0362f00"),
  (48, "28373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f00"),
  (48, "28373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f00"),
  (48, "28373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f00"),
  (48, "28373f0070373f0008363f0050363f0098363f00e0363f0028373f0070373f0008363f0050363f0098363f00e0363f00"),
  (48, "00000000b83740000038c0005036c2009836c600e036ce002837de007037fe000836ff005036ff009836ff00e036ff00"),
  (48, "2837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff00"),
  (48, "2837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff00"),
  (48, "2837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff00"),
  (48, "2837ff007037ff000836ff005036ff009836ff00e036ff000000000000388000b837c0002837d0007037f0000836f100"),
  (48, "5036f3009836f700e036ff002837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff00"),
  (48, "5036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff00"),
  (48, "5036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff00"),
  (48, "5036ff009836ff00e036ff002837ff007037ff000836ff005036ff009836ff00e036ff002837ff007037ff000836ff00"),
  (48, "0000000048380001b83740010038c0010836c1015036c3019836c701e036cf012837df017037ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff010836ff015036ff01000000004838000100388001b837c0019836c401e036cc01"),
  (48, "2837dc017037fc010836fd015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff01"),
  (48, "2837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff01"),
  (48, "2837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff01"),
  (48, "2837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff01"),
  (48, "0000000048380001b83740010038c0012837d0017037f0010836f1015036f3019836f701e036ff012837ff017037ff01"),
  (48, "0836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff01"),
  (48, "0836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff01"),
  (48, "0836ff015036ff019836ff01e036ff012837ff017037ff010836ff015036ff019836ff01e036ff012837ff017037ff01"),
  (32, "0836ff015036ff019836ff01e036ff012837ff017037ff010000000000000000")]

private def fold_odd : List (Nat × String) := [
  (48, "00000000083601005036030098360700e0360f0028371f0070373f00b8377f0008367f0050367f0098367f00e0367f00"),
  (48, "28377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f00"),
  (48, "98367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f00"),
  (48, "08367f0050367f0098367f00e0367f0028377f0070377f00b8377f000000000098360400e0360c0028371c0070373c00"),
  (48, "b8377c0008367d0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f00"),
  (48, "28377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f00"),
  (48, "98367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f00"),
  (48, "08367f0050367f00000000002837100070373000b8377000083671005036730098367700e0367f0028377f0070377f00"),
  (48, "b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f00"),
  (48, "28377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f00"),
  (48, "98367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f000000000070372000b8376000"),
  (48, "083661005036630098366700e0366f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f00"),
  (48, "70377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00"),
  (48, "e0367f0028377f0070377f00b8377f0008367f0050367f0098367f00e0367f0028377f0070377f00b8377f0008367f00"),
  (48, "50367f0098367f00e0367f0028377f000000000000388000483880015036820198368601e0368e0128379e017037be01"),
  (48, "b837fe010836ff015036ff019836ff01e036ff012837ff017037ff01b837ff010836ff015036ff019836ff01e036ff01"),
  (48, "2837ff017037ff01b837ff010836ff015036ff019836ff01e036ff012837ff017037ff01b837ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff01b837ff010836ff015036ff019836ff01e036ff012837ff017037ff0100000000"),
  (48, "4838000100388001e0368801283798017037b801b837f8010836f9015036fb019836ff01e036ff012837ff017037ff01"),
  (48, "b837ff010836ff015036ff019836ff01e036ff012837ff017037ff01b837ff010836ff015036ff019836ff01e036ff01"),
  (48, "2837ff017037ff01b837ff010836ff015036ff019836ff01e036ff012837ff017037ff01b837ff010836ff015036ff01"),
  (48, "9836ff01e036ff012837ff017037ff01b837ff010836ff01000000009038000200388002483880030836810350368303"),
  (48, "98368703e0368f0328379f037037bf03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff03"),
  (48, "0836ff035036ff039836ff03e036ff032837ff037037ff03b837ff030836ff035036ff039836ff03e036ff032837ff03"),
  (48, "7037ff03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff030836ff035036ff039836ff03"),
  (48, "e036ff0300000000903800024838000300388003e0368803283798037037b803b837f8030836f9035036fb039836ff03"),
  (48, "e036ff032837ff037037ff03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff030836ff03"),
  (48, "5036ff039836ff03e036ff032837ff037037ff03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03"),
  (48, "b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff0300000000903800020038800248388003"),
  (48, "b837c0030836c1035036c3039836c703e036cf032837df037037ff03b837ff030836ff035036ff039836ff03e036ff03"),
  (48, "2837ff037037ff03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff030836ff035036ff03"),
  (48, "9836ff03e036ff032837ff037037ff03b837ff030836ff035036ff039836ff03e036ff032837ff037037ff03b837ff03"),
  (16, "0836ff035036ff039836ff0300000000")]

def topLimitHigh : Nat := 3710851743744

def metaRows : List (List Nat) := [
  [9, 512, 0, 21, 54, 443, 47072, 1, 5849872800, 407522543267126333, 206657114015782, 12562589203046505110, 16761232, 512, 9696, 3891026171583775112],
  [10, 992, 9, 22, 43, 398, 56759, 2, 7053724725, 13351955701372436487, 171386862691908, 15147884665666264820, 20959457149368, 960, 10368, 3098316770864233248],
  [9, 512, 19, 21, 54, 443, 47072, 1, 5849872800, 407522543267126333, 206657114015782, 12562589203046505110, 16761232, 512, 11072, 3891026171583775112],
  [9, 412, 28, 22, 43, 398, 55139, 0, 6852399225, 13496445348408587409, 176421695926351, 14715584813056049260, 16740016, 312, 11744, 3098316770864233248]]

def digestWords : List Nat := [274877462925, 36017401592671875, 1342575, 274941996890625, 67093, 13736545893, 111237, 18446683397382703125]

private def roundBytes : List (Nat × String) := [
  (48, "040608080400000106060705040000050808060003000009080806000300000c080806000300000f0808060003000012"),
  (48, "08080600030000150808060003000018080806000300001b080806000300001e08080600030000210808060003000024"),
  (24, "0808060003000027080806000300002a090c11000300002d")]

def bytesLE (n bytes : Nat) : List Byte :=
  (List.range bytes).map fun i => BitVec.ofNat 8 (n >>> (8 * i))

def wordsLE (words : List Nat) : List Byte := words.flatMap (fun n => bytesLE n 8)

theorem wordsLE_length (words : List Nat) : (wordsLE words).length = words.length * 8 := by
  simp [wordsLE, bytesLE, List.sum_replicate, Nat.mul_comm]

private def metadataBytes : List Byte :=
  wordsLE (metaRows.flatten ++ digestWords) ++ List.replicate 136 0 ++
    hexBytes roundBytes ++ List.replicate 592 0

def divisorBytes : List Byte := wordsLE (suffixDivisors.reverse.flatMap fun d => [d, 0])

/-- One row of counts for suffixes of a half-word. The running total adds the new
    coefficient and drops the coefficient which is now outside the width. -/
def dpRow (width : Nat) (previous : List Nat) : List Nat :=
  let prev := previous.toArray
  ((List.range 444).scanl (fun count i =>
    count + prev[i]! - (if i < width then 0 else prev[i-width]!)) 0).tail

theorem dpRow_length (width : Nat) (previous : List Nat) :
    (dpRow width previous).length = 444 := by
  simp [dpRow, List.length_scanl]

/-- Row zero counts the empty suffix. Later rows add coordinates right to left. -/
def dpRows : List Nat → List (List Nat)
  | [] => [1 :: List.replicate 443 0]
  | width :: widths =>
    let rows := dpRows widths
    rows ++ [dpRow width (rows.getLastD [])]

/-- Largest sum in the row of k remaining digits. The first plain digits
have width w and any remaining digit has width w-1. -/
def dpDegree (w plain k : Nat) := k*(w-1) - (k-plain)

/-- The split reads entire terminal rows. Every other row needs only the
left half, including its midpoint. -/
def dpSpan (w plain k : Nat) : Nat :=
  min 444 (if k = 11 then (if w = 43 then 399 else 444)
    else if w = 54 ∧ k = 10 then 444 else dpDegree w plain k / 2 + 1)

def dpStart (w plain : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => dpStart w plain k + dpSpan w plain k

def dpPack (w plain : Nat) : List Nat → List Byte
  | [] => wordsLE ((1 :: List.replicate 443 0).take (dpSpan w plain 0))
  | a :: ws => dpPack w plain ws ++ wordsLE
      ((dpRow a ((dpRows ws).getLastD [])).take (dpSpan w plain (ws.length+1)))

theorem dpPack_length (w plain : Nat) (ws : List Nat) :
    (dpPack w plain ws).length = 8 * dpStart w plain (ws.length+1) := by
  induction ws with
  | nil =>
    rw [dpPack, wordsLE_length, List.length_take, List.length_cons, List.length_replicate,
      min_eq_left (show dpSpan w plain 0 ≤ 444 from min_le_left ..),
      List.length_nil, dpStart, dpStart, Nat.zero_add, Nat.mul_comm]
  | cons a ws ih =>
    rw [dpPack, List.length_append, ih, wordsLE_length, List.length_take, dpRow_length,
      min_eq_left (show dpSpan w plain (ws.length+1) ≤ 444 from min_le_left ..),
      List.length_cons, show dpStart w plain (ws.length+1+1) =
        dpStart w plain (ws.length+1) + dpSpan w plain (ws.length+1) from rfl]
    omega

def dpBytes (width cut count : Nat) : List Byte :=
  dpPack width (count-cut) (List.replicate cut (width - 1) ++ List.replicate (count - cut) width)

private theorem dpBytes_length (width cut count : Nat) :
    (dpBytes width cut count).length =
      8 * dpStart width (count-cut) (cut + (count - cut) + 1) := by
  rw [dpBytes, dpPack_length, List.length_append, List.length_replicate, List.length_replicate]

def dataSections : List (Nat × List Byte) := [
  (RO_FOLD_ODD, hexBytes fold_odd),
  (RO_FOLD_EVEN, hexBytes fold_even),
  (RO_DP_43, dpBytes 43 0 11),
  (RO_DP_43_TAIL, (dpBytes 43 2 11).drop 7640),
  (RO_DP_54, []), -- zero-length marker for the shared prefix of the next table
  (RO_DP_54_CUT1, dpBytes 54 1 11),
  (RO_F_MASKS_WIDE, hexBytes wideMasks),
  (RO_F_MID, rankTable 16 0 2),
  (RO_F_R14, rankTable 16 0 14),
  (RO_F_R1_WIDE_CAP, hexBytes f_r1_wide_cap),
  (RO_F_R1_WIDE, rankTable 32 0 1),
  (RO_F_R1_SYN_CAP, hexBytes f_r1_syn_cap),
  (RO_F_R1_SYN, rankTable 16 0 1),
  (RO_F_R1_RAW_CAP, hexBytes f_r1_raw_cap),
  (RO_F_R1_RAW, rankTable 16 96 1),
  (RO_F_R0, rankTable 16 0 0),
  (RO_TOP_LIMIT, wordsLE [topLimitHigh, 0]),
  (RO_SUFFIX_DIVS, divisorBytes),
  (RODATA_LO, metadataBytes)]

def verifyData : List Byte := dataSections.flatMap Prod.snd

theorem dataSections_layout : dataSections.map (fun (addr, bytes) => (addr, bytes.length)) = [
  (RO_FOLD_ODD, 1552),
  (RO_FOLD_EVEN, 1952),
  (RO_DP_43, 12520),
  (RO_DP_43_TAIL, 4872),
  (RO_DP_54, 0),
  (RO_DP_54_CUT1, 16704),
  (RO_F_MASKS_WIDE, 16),
  (RO_F_MID, 1024),
  (RO_F_R14, 1024),
  (RO_F_R1_WIDE_CAP, 16),
  (RO_F_R1_WIDE, 2048),
  (RO_F_R1_SYN_CAP, 16),
  (RO_F_R1_SYN, 2048),
  (RO_F_R1_RAW_CAP, 16),
  (RO_F_R1_RAW, 2048),
  (RO_F_R0, 2048),
  (RO_TOP_LIMIT, 16),
  (RO_SUFFIX_DIVS, 688),
  (RODATA_LO, 1424)] := by
  simp only [dataSections, List.map_cons, List.map_nil,
    List.length_drop, dpBytes_length, hexBytes_length, rankTable_length _ _ 0 (by decide),
    rankTable_length _ _ 1 (by decide), rankTable_length _ _ 2 (by decide),
    rankTable_length _ _ 14 (by decide), metadataBytes, divisorBytes, List.length_append,
    List.length_replicate, wordsLE_length]
  decide +kernel

theorem verifyData_length : verifyData.length = 50032 := by
  rw [verifyData, List.length_flatMap]
  change (dataSections.map (Prod.snd ∘ fun (addr, bytes) => (addr, bytes.length))).sum = _
  rw [← List.map_map, dataSections_layout]
  decide

/-- The full verifier table above describes the reconstructed memory.
The image stores the fold dictionary, the masks, compressed ranks and a short suffix. -/
def diskMasks := (dataSections[6]?.getD (0,[])).2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 in
def diskRest : List Byte :=
  let top := (dataSections[16]?.getD (0,[])).2
  let info := (dataSections[18]?.getD (0,[])).2
  let ds0 := suffixDivisors.reverse.map (BitVec.ofNat 32) ++ [0#32]
  -- Yukon Y1: divisors 9..40 are equal; only divisors 0..9, 41 and 42 are stored
  let ds := ds0.take 10 ++ (ds0.drop 41).take 2
  let packed := ds.flatMap fun c => (List.range 4).map fun j => extractByte (c.zeroExtend 64) j
  -- Yukon Y2: info rows 32..47 are rows 0..15 except rows 34 and 46; rows 0..31 and 48..71 are stored
  -- Yukon Y3: round rows 3..13 are row 2 plus multiples of 3 << 56; rows 0, 1, 2 and 14 are stored
  -- Yukon Y6: the 72 info rows as a stream (header nibbles, a zero byte, big-endian values)
  top.take 8 ++ (packed ++ ([0x21#8,0x10#8,0x21#8,0x12#8,0x85#8,0x86#8,0x23#8,0x82#8,0x21#8,0x11#8,0x21#8,0x12#8,0x85#8,0x86#8,0x26#8,0x82#8,0xff#8,0xf1#8,0xff#8,0xff#8,0xff#8,0xff#8,0xff#8,0xf2#8,0x21#8,0x11#8,0x21#8,0x02#8,0x85#8,0x86#8,0x23#8,0x82#8,0x75#8,0x63#8,0x53#8,0x83#8,0x00#8,0x09#8,0x02#8,0x00#8,0x15#8,0x36#8,0x01#8,0xbb#8,0xb7#8,0xe0#8,0x01#8,0x01#8,0x5c#8,0xad#8,0xf9#8,0xa0#8,0x05#8,0xa7#8,0xcf#8,0x98#8,0x0d#8,0x66#8,0x9c#8,0x3d#8,0xbb#8,0xf4#8,0x1b#8,0xdf#8,0x08#8,0x26#8,0xae#8,0x57#8,0x48#8,0x52#8,0x1a#8,0xbe#8,0x9a#8,0x96#8,0xff#8,0xc1#8,0x90#8,0x02#8,0x00#8,0x25#8,0xe0#8,0x35#8,0xff#8,0xb3#8,0xb0#8,0x00#8,0xff#8,0xc1#8,0x88#8,0x0a#8,0x03#8,0xe0#8,0x09#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xdd#8,0xb7#8,0x02#8,0x01#8,0xa4#8,0x6f#8,0x4c#8,0x35#8,0xb9#8,0x4b#8,0xac#8,0xf7#8,0xfd#8,0x0e#8,0x40#8,0x07#8,0x9b#8,0xe0#8,0x1d#8,0x11#8,0xe6#8,0x44#8,0xd2#8,0x38#8,0x18#8,0xd8#8,0xb3#8,0x9f#8,0xde#8,0xf4#8,0x13#8,0x10#8,0x00#8,0xff#8,0x81#8,0xb8#8,0x03#8,0xc0#8,0x28#8,0x80#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x13#8,0x2b#8,0x40#8,0x09#8,0x01#8,0x9c#8,0x1c#8,0x16#8,0x2b#8,0x01#8,0x8e#8,0xd7#8,0x63#8,0x01#8,0x98#8,0x6f#8,0x50#8,0x79#8,0xbb#8,0x4d#8,0x01#8,0x89#8,0x82#8,0x5d#8,0xf4#8,0x91#8,0xa0#8,0x74#8,0x60#8,0x84#8,0x30#8,0x4f#8,0xcc#8,0x38#8,0x42#8,0x6b#8,0xc4#8,0x56#8,0xc0#8,0x6c#8,0xff#8,0x6e#8,0xb0#8,0x01#8,0x38#8,0x2d#8,0xe0#8,0x2a#8,0xff#8,0x6e#8,0xb0#8,0x00#8,0xff#8,0x7b#8,0x20#8,0x3f#8,0xff#8,0xf9#8,0x39#8,0x8d#8,0x7f#8,0xf5#8,0xa2#8,0xcb#8,0xa9#8,0xee#8,0x83#8,0x14#8,0x7c#8,0x6f#8,0xfa#8,0x0e#8,0xec#8,0x0e#8,0xfa#8,0x01#8,0x01#8,0x06#8,0x15#8,0x03#8,0x32#8,0xc3#8,0x0e#8,0x65#8,0x01#8,0xb2#8,0x85#8,0xff#8,0xff#8,0xc8#8,0xd0#8,0xb1#8,0x17#8,0x88#8,0x15#8] ++
    (((info.drop 712).take 120).take 24 ++ ((info.drop 712).take 120).drop 112)))

def verifyDisk := VTape.descDisk ++
  (diskMasks ++ (wordsLE RankBoot.CwGen.cwCells ++ diskRest))

theorem verifyDisk_length : verifyDisk.length = 736 := by
  have hm : diskMasks.length = 16 := by decide +kernel
  have hr : diskRest.length = 328 := by decide +kernel
  rw [verifyDisk,List.length_append,List.length_append,List.length_append,
    hm,wordsLE_length,RankBoot.CwGen.cwCells_len,VTape.descDisk_length,hr]

abbrev diskBase : Nat := 0xfffd20
def verifyImage : Image := ⟨verifyCode, verifyDisk⟩

/-- The verifier-only submission uses the frozen 2,754-byte wire. -/
def vfSub : Submission := ⟨⟨2754⟩, layout69, fun _ => verifyImage⟩

attribute [local irreducible] verifyCode verifyData verifyDisk

private theorem imageSize (code : List (BitVec 32)) (data : List Byte) (c d : Nat)
    (hc : code.length = c) (hd : data.length = d) :
    (Image.mk code data).byteSize = 4 * c + d := by
  exact congrArg₂ (fun words bytes : Nat => 4 * words + bytes) hc hd

private theorem imageBase (code : List (BitVec 32)) (data : List Byte) (d : Nat)
    (hd : data.length = d) : dataBase (Image.mk code data) = 16 * ((MEMORY_BYTES - d) / 16) := by
  exact congrArg (fun bytes : Nat => 16 * ((MEMORY_BYTES - bytes) / 16)) hd

theorem verify_byteSize : verifyImage.byteSize = 9312 :=
  imageSize verifyCode verifyDisk 2144 736 verifyCode_length verifyDisk_length

theorem dataBase_verify : dataBase verifyImage = diskBase :=
  imageBase verifyCode verifyDisk 736 verifyDisk_length

private theorem verifyLayoutValid (image : Image) (base : dataBase image = diskBase) :
    LayoutValid layout69 ⟨2754⟩ image := by
  unfold LayoutValid
  rw [base]
  decide

theorem verify_valid : verifyImage.Valid vfSub.sizes layout69 := by
  exact ⟨verify_byteSize.trans_lt (by decide), verifyLayoutValid _ dataBase_verify⟩

open ShrincsGolfCandidate.S2795.Machine.Base (CodeAt.sub)

theorem codeAt_unpack : CodeAt verifyImage VF_PC_unpack_sig CODE_unpack := by
  apply CodeAt.of_append
    (pre := entryHex.flatMap (hexChunk 32 8) ++ oldRoutinesHex.flatMap (hexChunk 32 8))
    (post := topHex.flatMap (hexChunk 32 8) ++ CODE_pathDeep ++
      pathEngine ++ helpersHex.flatMap (hexChunk 32 8) ++
      foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, List.append_assoc]
  · simp only [List.length_append, List.length_flatMap, hexChunk_length]
    decide +kernel
  · rw [code_unpack_length]
    simp only [List.length_append, List.length_flatMap, hexChunk_length]
    decide +kernel

/-- The limb-copy loop follows the sixteen-word prologue. -/
theorem codeAt_suffixCut :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 16)) suffixCutCode := by
  have hcode : CODE_unpack =
      unpackPrologue ++ (suffixCutCode ++ (suffixInitCode ++ (unpackGroups ++ unpackFieldsCode ++ suffixShared))) := by
    simp only [CODE_unpack, unpackEntryCode, List.append_assoc]
  have hp : unpackPrologue.length = 16 := rfl
  have hl : suffixCutCode.length = 16 := rfl
  have hend : 16 + suffixCutCode.length ≤ CODE_unpack.length := by
    rw [code_unpack_length, hl]
    decide
  have htail : (CODE_unpack.drop unpackPrologue.length).take suffixCutCode.length = suffixCutCode := by
    rw [hcode]
    conv_lhs => rw [← Nat.add_zero unpackPrologue.length, List.drop_length_add_append, List.drop_zero]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [hp] at htail
  simpa only [htail] using CodeAt.sub codeAt_unpack 16 suffixCutCode.length hend

/-- The base registers and the digit routine follow the limb copy. -/
theorem codeAt_suffixInit :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 32)) suffixInitCode := by
  have ht : (CODE_unpack.drop 32).take 10 = suffixInitCode := by decide +kernel
  simpa only [ht] using CodeAt.sub codeAt_unpack 32 10 (by rw [code_unpack_length]; decide)

/-- The code layout puts the forty-three groups in order after the digit routine. -/
theorem codeAt_suffixSlot (i : Fin 43) :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * suffixGroupOffset i.val))
      (suffixSlotCode i.val) := by
  let pre := (List.range i.val).flatMap suffixSlotCode
  let post := ((List.range 43).drop (i.val + 1)).flatMap suffixSlotCode
  have hi : i.val < (List.range 43).length := List.length_range.symm ▸ i.isLt
  have htake : (List.range 43).take i.val = List.range i.val := by
    rw [List.take_range, Nat.min_eq_left i.isLt.le]
  have hdrop : (List.range 43).drop i.val = i.val :: (List.range 43).drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_range]
  have hgroup : unpackGroups = pre ++ suffixSlotCode i.val ++ post := by
    unfold unpackGroups
    conv_lhs => rw [← List.take_append_drop i.val (List.range 43), List.flatMap_append, htake, hdrop]
    simp only [pre, post, List.flatMap_cons, List.append_assoc]
  have hsplit : CODE_unpack = (unpackEntryCode ++ pre) ++ (suffixSlotCode i.val ++ (post ++ unpackFieldsCode ++ suffixShared)) := by
    simp only [CODE_unpack, hgroup, List.append_assoc]
  have hoff : (unpackEntryCode ++ pre).length = suffixGroupOffset i.val := by
    simp only [List.length_append, unpackEntryCode_length, pre, List.length_flatMap,
      suffixSlotCode_length, suffixGroupOffset]
  have hend : suffixGroupOffset i.val + (suffixSlotCode i.val).length ≤ CODE_unpack.length := by
    rw [← hoff, hsplit]
    simp only [List.length_append]
    omega
  have htail : (CODE_unpack.drop (suffixGroupOffset i.val)).take (suffixSlotCode i.val).length =
      suffixSlotCode i.val := by
    rw [← hoff, hsplit]
    conv_lhs => rw [← Nat.add_zero (unpackEntryCode ++ pre).length, List.drop_length_add_append, List.drop_zero]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  simpa only [htail] using CodeAt.sub codeAt_unpack (suffixGroupOffset i.val) (suffixSlotCode i.val).length hend

theorem codeAt_suffixGroup (i : Fin 43) (h : suffixInLoop i.val = false) :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * suffixGroupOffset i.val))
      (suffixGroupCode i.val) := by
  have hc := codeAt_suffixSlot i
  rwa [suffixSlotCode_plain i.val h] at hc

theorem suffixLoopOffset : suffixGroupOffset 2 = 70 := by decide +kernel

/-- The setup of the group loop starts where group 2 used to start. -/
theorem codeAt_suffixLoop :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 70)) suffixLoopCode := by
  have hc := codeAt_suffixSlot ⟨2, by decide⟩
  change CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * suffixGroupOffset 2))
    suffixLoopCode at hc
  rwa [suffixLoopOffset] at hc

theorem codeAt_suffixShared :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 232)) suffixShared := by
  have hl : 232 + suffixShared.length ≤ CODE_unpack.length := by
    rw [CODE_unpack, List.length_append, unpackPrefix_length]
  have ht : (CODE_unpack.drop 232).take suffixShared.length = suffixShared := by
    rw [← unpackPrefix_length, CODE_unpack]
    conv_lhs => rw [← Nat.add_zero ((unpackEntryCode ++ unpackGroups) ++ unpackFieldsCode).length,
      List.drop_length_add_append, List.drop_zero, List.take_length]
  simpa only [ht] using CodeAt.sub codeAt_unpack 232 suffixShared.length hl

/-- The suffix canonicality branch and signature field stores follow the generated groups. -/
theorem codeAt_unpackFields :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 173)) unpackFieldsCode := by
  have h : CODE_unpack =
      (unpackEntryCode ++ unpackGroups) ++ (unpackFieldsCode ++ suffixShared) := by
    rw [CODE_unpack, List.append_assoc (unpackEntryCode ++ unpackGroups)]
  have hl : 173 + unpackFieldsCode.length ≤ CODE_unpack.length := by
    rw [code_unpack_length, unpackFieldsCode_length]
    decide
  have ht : (CODE_unpack.drop 173).take unpackFieldsCode.length = unpackFieldsCode := by
    rw [h, ← unpackGroups_length]
    conv_lhs => rw [← Nat.add_zero (unpackEntryCode ++ unpackGroups).length,
      List.drop_length_add_append, List.drop_zero]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  simpa only [ht] using CodeAt.sub codeAt_unpack 173 unpackFieldsCode.length hl

private theorem wirePrefix_split (code : Nat → List (BitVec 32)) (i n : Nat) (hi : i < n) :
    ∃ tail, (List.range n).flatMap code = (List.range i).flatMap code ++ (code i ++ tail) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i = n
    · subst i
      exact ⟨[], by simp⟩
    · obtain ⟨tail, ht⟩ := ih (by omega)
      exact ⟨tail ++ code n, by simp [ht, List.append_assoc]⟩

private theorem codeAt_wireField (pre code post : List (BitVec 32)) (offset : Nat)
    (h : unpackFieldsCode = pre ++ (code ++ post)) (hlen : pre.length = offset) :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * (173 + offset))) code := by
  have hb : offset + code.length ≤ unpackFieldsCode.length := by
    simp [h, ← hlen]
  have ht : (unpackFieldsCode.drop offset).take code.length = code := by simp [h, ← hlen]
  convert CodeAt.sub codeAt_unpackFields offset code.length hb using 1
  · rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  · exact ht.symm

theorem codeAt_call1 : CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 187)) wireCall1 :=
  codeAt_wireField unpackFieldEntry _ _ 14 rfl rfl

theorem codeAt_call2 : CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 193)) wireCall2 :=
  codeAt_wireField (unpackFieldEntry ++ wireCall1) _
    (wireCall3 ++ ([0x40e00eb3#32] ++ (wireFieldBody ++ [0x000f0067#32]))) 20 (by simp only [unpackFieldsCode, List.append_assoc]) rfl

theorem codeAt_call3 : CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 199)) wireCall3 :=
  codeAt_wireField (unpackFieldEntry ++ wireCall1 ++ wireCall2) _
    ([0x40e00eb3#32] ++ (wireFieldBody ++ [0x000f0067#32])) 26
    (by simp only [unpackFieldsCode, List.append_assoc]) rfl

theorem codeAt_fieldEntry :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 203)) [0x40e00eb3#32] :=
  codeAt_wireField (unpackFieldEntry ++ wireCall1 ++ wireCall2 ++ wireCall3) _
    (wireFieldBody ++ [0x000f0067#32]) 30
    (by simp only [unpackFieldsCode, List.append_assoc]) rfl

theorem codeAt_fieldBody : CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 204)) wireFieldBody :=
  codeAt_wireField (unpackFieldEntry ++ wireCall1 ++ wireCall2 ++ wireCall3 ++ [0x40e00eb3#32]) _
    [0x000f0067#32] 31
    (by simp only [unpackFieldsCode, List.append_assoc]) rfl

theorem codeAt_fieldRet :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 231)) [0x000f0067#32] :=
  codeAt_wireField (unpackFieldEntry ++ wireCall1 ++ wireCall2 ++ wireCall3 ++ [0x40e00eb3#32] ++ wireFieldBody)
    _ [] 58 (by simp only [unpackFieldsCode, List.append_assoc, List.append_nil]) rfl

theorem codeAt_suffixCheck :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 173)) [0x0009e283#32, 0x00028463#32] :=
  CodeAt.sub codeAt_unpackFields 0 2 (by rw [unpackFieldsCode_length]; decide)

theorem codeAt_suffixReject :
    CodeAt verifyImage (VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 175)) [0xc31fe06f#32] :=
  CodeAt.sub codeAt_unpackFields 2 1 (by rw [unpackFieldsCode_length]; decide)

def entryWords : List (BitVec 32) := entryHex.flatMap (hexChunk 32 8)

theorem codeAt_entryWords : CodeAt verifyImage VF_PC_vf_start entryWords := by
  refine ⟨by decide, by decide, by
    simp only [entryWords, List.length_flatMap, hexChunk_length]
    decide +kernel, ?_⟩
  change entryWords <+: verifyCode.drop 0
  rw [List.drop_zero, verifyCode]
  exact List.prefix_append _ _

/-- The first instruction links into the trampoline, with `ra = 0x1004`. -/
theorem codeAt_entry : CodeAt verifyImage VF_PC_vf_start [0x161000ef#32] :=
  CodeAt.sub codeAt_entryWords 0 1 (by decide)

private def preBoot : List (BitVec 32) :=
  entryHex.flatMap (hexChunk 32 8) ++ oldRoutinesHex.flatMap (hexChunk 32 8) ++ CODE_unpack ++
  topHex.flatMap (hexChunk 32 8) ++ CODE_pathDeep ++
  pathEngine ++ helpersHex.flatMap (hexChunk 32 8) ++ foldHex.flatMap (hexChunk 32 8)

private theorem preBoot_length : preBoot.length = 1955 := by
  simp only [preBoot, List.length_append, code_pathDeep_length, pathEngine_length, code_unpack_length, List.length_flatMap, hexChunk_length]
  decide +kernel

def bootWords := bootHex.flatMap (hexChunk 32 8)

theorem codeAt_boot : CodeAt verifyImage VF_PC_boot bootWords := by
  apply CodeAt.of_append (pre := preBoot) (post := [])
  · simp only [List.append_nil, verifyImage, verifyCode, preBoot, bootWords, List.append_assoc]
  · rw [preBoot_length]; decide
  · simp only [preBoot_length, bootWords, List.length_flatMap, hexChunk_length]
    decide +kernel

private theorem bootWords_len_vt : bootWords.length = 189 := by
  simp only [bootWords,List.length_flatMap,hexChunk_length]
  decide +kernel

/-- The nonzero HALT sequence shared by verifier rejection paths. -/
theorem codeAt_fail : CodeAt verifyImage VF_PC_vf_fail [0x00100293#32, 0x00100513#32, 0x00000073#32] :=
  CodeAt.sub codeAt_entryWords 59 3 (by decide)

private def prePath : List (BitVec 32) :=
  entryWords ++ oldRoutinesHex.flatMap (hexChunk 32 8) ++ CODE_unpack ++ topHex.flatMap (hexChunk 32 8)

private theorem prePath_length : prePath.length = 1440 := by
  simp only [prePath, entryWords, List.length_append, code_unpack_length, List.length_flatMap,
    hexChunk_length]
  decide +kernel

theorem codeAt_pathDeep : CodeAt verifyImage VF_PC_path_slots CODE_pathDeep := by
  apply CodeAt.of_append (pre := prePath)
    (post := pathEngine ++ helpersHex.flatMap (hexChunk 32 8) ++
      foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, prePath, entryWords, CODE_pathDeep, List.append_assoc]
  · rw [prePath_length]; decide
  · rw [prePath_length, code_pathDeep_length]; decide

/-- All shallow flags enter the same route. -/
def pathRouteEntry (_f : Fin 4) : BitVec 64 := VF_PC_route_deep

theorem codeAt_pathRoutes : CodeAt verifyImage VF_PC_route_deep pathRoutes := by
  have h : (CODE_pathDeep.drop 16).take 69 = pathRoutes := by decide +kernel
  have g := CodeAt.sub codeAt_pathDeep 16 69 (by rw [code_pathDeep_length])
  rwa [h, show VF_PC_path_slots + BitVec.ofNat 64 (4 * 16) = VF_PC_route_deep from rfl] at g

/-- The shared routines have fixed relative offsets from the division routine. -/
def unrankCode : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x06053403#32,
  0x02045f13#32, 0x0004041b#32, 0x00040813#32, 0x01853903#32, 0xff590913#32, 0x07853483#32, 0x0384df93#32,
  0x00849893#32, 0x0288d893#32, 0x0004849b#32, 0x00043283#32, 0x0004b783#32, 0x02f283b3#32, 0x02f2be33#32,
  0x03c66463#32, 0x01c61463#32, 0x0275e063#32, 0x0075beb3#32, 0x407585b3#32, 0x41c60633#32, 0x41d60633#32,
  0x00840413#32, 0xff848493#32, 0xfcdff06f#32, 0x00058513#32, 0x00060593#32, 0x00078613#32, 0xb4dff0ef#32,
  0x00060993#32, 0x00040593#32, 0x000016b7#32, 0x26068693#32, 0x00b00713#32, 0xeb9ff0ef#32, 0x00098513#32,
  0x00048593#32, 0x00090713#32, 0x00088813#32, 0xea5ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x03010113#32, 0x00008067#32] ++
  hlpEmitVar ++ List.replicate 4 19

def halfCode : List (BitVec 32) := [
  0xfff70293#32, 0x03f282b3#32, 0x01e03333#32, 0x406282b3#32, 0x0092d313#32, 0x59000393#32, 0x02638333#32,
  0x0012d393#32, 0x00138393#32, 0x00339393#32, 0x006383b3#32, 0x40780833#32, 0x407585b3#32, 0x00058e13#32,
  0x00329293#32, 0x00580633#32, 0x010607b3#32, 0x00b67663#32, 0xff858593#32, 0xff9ff06f#32, 0x40b782b3#32,
  0x00b2fc63#32, 0x0002b283#32, 0x02556263#32, 0x40550533#32, 0xff858593#32, 0xfe9ff06f#32, 0x0005b283#32,
  0x00556863#32, 0x40550533#32, 0xff858593#32, 0xfd5ff06f#32, 0x40be0333#32, 0x00335313#32, 0x0066b023#32,
  0x00868693#32, 0xfff70713#32, 0x41e585b3#32, 0x41e80833#32, 0x00000f13#32, 0xf60710e3#32, 0x00008067#32]


/-- The signer keeps the old padding. The verifier stores only the executable prefix. -/
def unrankCore : List (BitVec 32) := unrankCode.take 53

structure WotsAt (image : Image) (b : BitVec 64) : Prop where
  divmod_128_64 : CodeAt image b CODE_divmod_128_64
  unrank_wots : CodeAt image (b + WOTS_unrank_wots) unrankCore
  unrank_half : CodeAt image (b + 0x384#64) halfCode

def routineWords := oldRoutinesHex.flatMap (hexChunk 32 8)

theorem routineWords_length : routineWords.length = 1090 := by
  simp only [routineWords, List.length_flatMap, hexChunk_length]
  decide +kernel

theorem codeAt_routines : CodeAt verifyImage VF_PC_routines routineWords := by
  apply CodeAt.of_append (pre := entryWords)
    (post := CODE_unpack ++ topHex.flatMap (hexChunk 32 8) ++ CODE_pathDeep ++
      pathEngine ++ helpersHex.flatMap (hexChunk 32 8) ++
      foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, routineWords, entryWords, List.append_assoc]
  · decide +kernel
  · rw [routineWords_length]
    decide +kernel

/-- The caller checks the quotient between the unpacker body and the path code. -/
def topWords := topHex.flatMap (hexChunk 32 8)

theorem codeAt_top : CodeAt verifyImage VF_PC_top topWords := by
  apply CodeAt.of_append (pre := entryWords ++ routineWords ++ CODE_unpack)
    (post := CODE_pathDeep ++ pathEngine ++ helpersHex.flatMap (hexChunk 32 8) ++
      foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, entryWords, routineWords, topWords, List.append_assoc]
  · rw [List.length_append, List.length_append, routineWords_length, code_unpack_length]; decide +kernel
  · rw [List.length_append, List.length_append, routineWords_length, code_unpack_length]; decide +kernel

/-- Small PC-relative routines following the path bodies. Use this link to avoid
reducing the unpacker and four generated paths for each instruction lookup. -/
def helperWords := helpersHex.flatMap (hexChunk 32 8)

theorem helperWords_length : helperWords.length = 200 := by
  simp only [helperWords, List.length_flatMap, hexChunk_length]
  decide +kernel

private theorem codeAt_pathEngine : CodeAt verifyImage 0x27d4#64 pathEngine := by
  apply CodeAt.of_append (pre := prePath ++ CODE_pathDeep)
    (post := helperWords ++ foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, prePath, entryWords, helperWords, List.append_assoc]
  · simp only [List.length_append, prePath_length, code_pathDeep_length]
    decide
  · simp only [List.length_append, prePath_length, code_pathDeep_length, pathEngine_length]
    decide

theorem codeAt_pathPad (f : Fin 4) (i : Nat) :
    CodeAt verifyImage (pathPadPC (pathPadIndex f i)) (pathPadCode (pathPadIndex f i)) := by
  have h := CodeAt.sub codeAt_pathEngine (pathPadIndex f i) (57 - pathPadIndex f i)
    (by rw [pathEngine_length]; unfold pathPadIndex; omega)
  rwa [List.take_of_length_le (by rw [List.length_drop, pathEngine_length])] at h

theorem codeAt_pathCore : CodeAt verifyImage pathCorePC pathCore := by
  have h := CodeAt.sub codeAt_pathEngine pathPads.length pathCore.length (by simp [pathEngine])
  rw [pathEngine, List.drop_left, List.take_length] at h
  exact h

theorem codeAt_helpers : CodeAt verifyImage 0x28b8#64 helperWords := by
  apply CodeAt.of_append (pre := prePath ++ CODE_pathDeep ++ pathEngine)
    (post := foldHex.flatMap (hexChunk 32 8) ++ bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, prePath, entryWords, helperWords, List.append_assoc]
  · rw [List.length_append, List.length_append, prePath_length, code_pathDeep_length, pathEngine_length]; decide
  · rw [List.length_append, List.length_append, prePath_length, code_pathDeep_length, pathEngine_length, helperWords_length]; decide

/-- The shared hypertree chain loops and the two parity schedules. -/
def foldWords := foldHex.flatMap (hexChunk 32 8)

theorem foldWords_length : foldWords.length = 173 := by
  simp only [foldWords, List.length_flatMap, hexChunk_length]
  decide +kernel

theorem codeAt_fold : CodeAt verifyImage VF_PC_fold foldWords := by
  apply CodeAt.of_append (pre := prePath ++ CODE_pathDeep ++ pathEngine ++ helperWords)
    (post := bootHex.flatMap (hexChunk 32 8))
  · simp only [verifyImage, verifyCode, prePath, entryWords, helperWords, foldWords, List.append_assoc]
  · simp only [List.length_append, prePath_length, code_pathDeep_length, pathEngine_length, helperWords_length]
    decide
  · simp only [List.length_append, prePath_length, code_pathDeep_length, pathEngine_length, helperWords_length, foldWords_length]
    decide

/-- Yukon F10 cash: the fold-table generator sits in fold words 172..199 (0x2e4c). -/
theorem codeAt_tab : CodeAt verifyImage 0x2de4 VTape.tabWords := by
  have g := CodeAt.sub codeAt_fold 131 28 (by rw [foldWords_length]; decide)
  rwa [show (foldWords.drop 131).take 28 = VTape.tabWords by decide +kernel,
    show VF_PC_fold + BitVec.ofNat 64 (4 * 131) = 0x2de4 from rfl] at g

theorem wotsAt_VF : WotsAt verifyImage VF_PC_divmod_128_64 := by
  constructor
  · have h : (routineWords.drop 0).take 18 = CODE_divmod_128_64 := by decide +kernel
    rw [← h]
    exact CodeAt.sub codeAt_routines 0 18 (by rw [routineWords_length]; decide)
  · have h : (routineWords.drop 267).take 53 = unrankCore := by decide +kernel
    rw [← h]
    exact CodeAt.sub codeAt_routines 267 53 (by rw [routineWords_length]; decide)
  · have h : (routineWords.drop 225).take 42 = halfCode := by decide +kernel
    rw [← h]
    exact CodeAt.sub codeAt_routines 225 42 (by rw [routineWords_length]; decide)

end Survive

/-- The public names select the same relocated verifier as the installed image map. -/
abbrev verifyImage := Survive.verifyImage
abbrev vfSub := Survive.vfSub
theorem verify_byteSize : verifyImage.byteSize = 9312 := Survive.verify_byteSize
theorem dataBase_verify : dataBase verifyImage = Survive.diskBase := Survive.dataBase_verify
theorem verify_valid : verifyImage.Valid vfSub.sizes layout69 := Survive.verify_valid

end ShrincsGolfCandidate.S2769.Machine
