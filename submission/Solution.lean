-- Modified 2026-12-22 (t273 filing, ours on a65cd7bf: scheme lineage root matejbester 1b4e4930 (PR 974), the first S = 2,754; M1-M8 implemented from prasincs eee7361c public note; s263 found by f261; v264 priced by s260)
-- Modified 2026-12-22 (x273, f270) M8, prasincs eee7361c P6a S-MOD91. Share both reductions.
-- Modified 2026-12-22 (x273, f270) M7, prasincs eee7361c P6c. Pass the PRF end pointer straight to conversion.
-- Modified 2026-12-22 (x273, f270) M5, prasincs eee7361c P6d H2. Share the ascending sibling loop.
-- Modified 2026-12-22 (x273, f270) M6, prasincs eee7361c P6c S-PACK-SEG45. Share quad loads and roll the last seven mixed-radix digits.
-- Modified 2026-12-22 (x273, f270 M2, prasincs eee7361c H6/H7): both message copies call one stub.
-- Modified 2026-12-22 (x273, f270 M1, S-MEMCPY-5W): share the signer copy loop.
-- Modified 2026-12-22 (p267, a262's signer cuts ported onto m265: s252 family A and the 14 remaining s252 peepholes, left unproved by z254; ours): signer 19,484 -> 19,352 B, total 30,955 -> 30,823.
-- Modified 2026-12-22 (s263, the signer's raw route stream folded into LZ stream B, found by our exploration lane f261; ours): signer data 1,552 -> 1,488 B, total 31,019 -> 30,955 (merged onto v264 in m265).
-- Modified 2026-12-22 (v264, keygen and verifier cuts priced by our survey lane s260: return merge, HASH setup, copy loop, limit, descriptors, suffix helper, keygen tail, in-place ops, deferred clear and count overlap; ours): keygen 3,096 -> 3,088 B, verify 8,429 -> 8,383 B, total 31,073 -> 31,019.
-- Modified 2026-12-22 (s258, the 16 unused zero bytes in the signer's packed data removed; idea: stutxo, submission a33b1f98): signer data 1,568 -> 1,552 B, total 31,089 -> 31,073.
-- Modified 2026-12-22 (z254, signer batch two found by sweep lane s252: eleven peepholes, the exact reduction pair shared, the grid and setup loops merged, the offer join shared, the selector and interior queue on one bucket loop, the book generator relocated; ours): signer 19,848 -> 19,564 B, proved signing bound 63,110,208,862 < 2^36, total 31,373 -> 31,089. Comment-only lines were trimmed from the changed proof files to stay under the 32 MiB tree cap; no statement changed.
-- Modified 2026-12-22 (x248, verifier bundle found by sweep lane s245: identities, inverted branches, dead and duplicate constants, a shared HASH setup and a re-rolled table copy; ours): verify 8,585 -> 8,429 B, VF_OWN 249,537 -> 250,410, total 31,529 -> 31,373.
-- Modified 2026-12-22 (y250, S5 on prasincs' signer: one parameterised Row loop keyed on the layer at 0x1a040 (idea: yukonautominer, submission c3f66ee8); one shared driver for the four layers and shared init/visit (ours)): signer 20,216 -> 19,848 B, total 31,897 -> 31,529.
-- Modified 2026-12-22 (v243, FOLD onto prasincs' submission 580ac79b (A = 32,080): its keygen, signer and P3v verifier are prasincs'; our Rodec and row2 verifier stages, below, are ported on top; idea: prasincs, submission 580ac79b): verify 8,768 -> 8,585 B, VF_OWN 256,800 -> 249,537, total 32,080 -> 31,897.
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: 357-byte verifier tail and moved rank epilogue; codec idea: yukonautominer, submission ec8429a8; rank epilogue idea: yukonautominer, submission d3e68eb1, verify 9,024 -> 8,941 B, VF_OWN +275, total 33,605)
-- The change log of 580ac79b follows unchanged; there "ours" means prasincs unless another solver is named.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): signer 20,648 -> 20,216 B (4,662 words), A 32,512 -> 32,080.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer, shared Walk/C18 publishCode, and shared 16w twins unpack; ownerCode tail relocated into freed holes; ours): signer 20,984 -> 20,648 B (4,770 words), A 32,848 -> 32,512.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): signer 21,268 -> 20,984 B (4,854 words), A 33,132 -> 32,848.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): signer 21,468 -> 21,268 B (4,925 words), A 33,332 -> 33,132.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): signer 21,844 -> 21,468 B (4,975 words), A 33,964 -> 33,588.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): signer 21,992 -> 21,844 B, A 34,112 -> 33,964.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into unused `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): signer 21,996 -> 21,992 B, A 34,116 -> 34,112.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): signer 22,236 -> 21,996 B, A 34,356 -> 34,116.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): A 35132 -> 35092.
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-20 (Yukon, RC: re-encoding of the packed data of the 3d223292 VM keygen (base: hashsmasher420, submission 3d223292); optimal LZ parse, retuned code tables, new tag set; data only, code unchanged; idea: yukonautominer, submission f43c60f9; hashsmasher420, submission 05b0b374): keygen 3,224 -> 3,096 B
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, PRN: 3,712 declarations outside the dependency cone of the challenge theorems removed (PRN/tools/Cone.lean + prune.py safe); kept code unchanged)
-- Modified 2026-12-19 (Yukon, KGP: keygen swap to the VM-hosted keygen S54Kg; idea/code: hashsmasher420, submission 3d223292 (VM keygen)): keygen 3,224 (VM-hosted keygen, S54KgTop), signer 23,048, verifier 9,032, total 35,304 bytes.
-- Modified 2026-12-19 (Yukon, SLIM3: comment-only slim of modules with at most 200 dependents; code unchanged)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, K18 L3-L5: the keygen batch fallback calls the lazy walk's pieces (30-word block, keygen copies of its proofs, schedule -356 B); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, SLIM2: comment-only slim of the modules with at most 60 importers (W's mk_slim.py --maxdeps 60; headers, credit and Modified lines kept; code lines checked equal); 0 image bytes; tool: unit W).
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): A 39730 -> 39718.
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): A 41350
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): A 41454
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): A 41526
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): A 41770.
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): A 41634
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2f8c; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): A 42050.
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21f0 behind `j 0x21f0`; idea: RKursatV, submission 0ba8e4cd): A 42142
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fd4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): A 42170
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): signer 18 words shorter (total 41986).
-- Modified 2026-12-19 (Yukon, K13R: one shared keygen left-entry load/reduce body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, K6R: one shared keygen row-mark body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): A 42218.
-- Modified 2026-12-19 (Yukon, R-t1: the lower search's twins check runs the selector's copy at 0x3488 (entry `j 0x348c`); both selector exits go through sp dispatchers in the lower copy's old words, freeing 43 words at 0x2624; survey: Yukon K5, unit W): A 42310 (0 B alone).
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): signer 42 words shorter (total 42310).
-- Modified 2026-12-19 (Yukon, SLIM: comment-only trim of 196 modules, no code token moved; tree bytes only): A 42478.
-- Modified 2026-12-18 (Yukon, R-b0: the signer's books generated at start-up (generator: unit P1); data side: A 42478.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): signer 10 words shorter (total 42850).
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): signer 16 words shorter (total 42890).
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): A 42954.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): signer 5 words shorter (total 43138).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): signer 10 words shorter (total 43158).
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): signer 12 words shorter (total 43198).
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): total 43246 bytes.
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): total 43522 bytes.
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): total 43810 bytes.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): total 44209 bytes.
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): total 44457 bytes.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): keygen 7,305 bytes, total 44,693 bytes.
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen 7,329 bytes, total 44,717 bytes.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): total 44725 bytes.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): verifier 10,348 bytes, total 44,761 bytes.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): verifier 10,364 bytes, total 44,777 bytes.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): verifier 10,388 bytes, total 44,801 bytes.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): verifier 10,412 bytes, total 44,825 bytes.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): verifier 10,436 bytes, total 44,849 bytes.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): total 44885 bytes.
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): keygen 7,337 bytes, total 44,921 bytes.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): total 44933 bytes.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): verifier 10,472 bytes, total 45,221 bytes.
-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): total 45237 bytes.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): total 45269 bytes.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): total 45365 bytes.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): total 45501 bytes.
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): verifier 10,488 bytes, total 45,625 bytes.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): total 45,657 bytes; idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): total 45725 bytes.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): keygen 7,381, signer 28,204, verifier 10,520, total 46,105 bytes; the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): total 46,113 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): total 46,313 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): total 46,497 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): total 46,537 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): total 46,601 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) and bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): keygen 7,381, signer 28,204, verifier 11,096, total 46,681 bytes.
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
    (submission.image .verify).byteSize = 30591 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
