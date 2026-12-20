-- Modified 2026-12-19 (Yukon, K18 L3-L5: the keygen batch fallback calls the lazy walk's pieces (30-word block, keygen copies of its proofs, schedule -356 B); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): twins ≤ 91 words; the twins proof takes the tail at 0x6238; signer 23048 bytes, A 39718.
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): A 41454 -> 41350
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): A 41526 -> 41454
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): signer 24596 bytes, A 41526
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): signer 24660 bytes, A 41770.
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): `guard_blocks` takes it (`node_at`).
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): A 41702 -> 41634
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2f8c; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): signer 24704 bytes, A 42050.
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21f0 behind `j 0x21f0`; idea: RKursatV, submission 0ba8e4cd): A 42170 -> 42142
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fd4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): A 42218 -> 42170
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): twins ≤ 94 words; the twins proof takes the pick at 0x2680; signer 24800 bytes.
-- Modified 2026-12-19 (Yukon, K13R: one shared keygen left-entry load/reduce body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, K6R: one shared keygen row-mark body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): signer 24872 bytes, A 42218.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): signer 42 words shorter (total 42310).
-- Modified 2026-12-19 (Yukon, R-h1: prepareCode's hash-merge copy jumps to ownerCode's; idea: Yukon K5): `prepare_run` takes `owner_merge`.
-- Modified 2026-12-18 (Yukon, R-b0: the signer's books generated at start-up (generator: unit P1); data side: signer 25132 bytes, A 42478.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): signer 10 words shorter (total 42850).
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): signer 16 words shorter (total 42890).
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): signer 25608 bytes, A 42954.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `parts_fit` takes `gap_disp`.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): signer 5 words shorter (total 43138).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): signer 10 words shorter (total 43158).
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): signer 12 words shorter (total 43198).
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): total 43246.
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): signer 25900 bytes, total 43522.
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): keygen 7274 bytes, total 43810.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): signer 26556 bytes, total 44209; the header proof takes `hlpHeader` at 0x3dc4.
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): signer 26804 bytes, total 44457; the header slot is 62 words.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): keygen 7,305 bytes, total 44,693.
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen 7,329 bytes, total 44,717.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): signer 27040 bytes, total 44725.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): total 44,761 bytes.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): total 44,777 bytes.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): total 44,801 bytes.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): total 44,825 bytes.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): total 44,849 bytes.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): signer 27076 bytes, total 44885.
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): keygen 7,337 bytes, total 44,921.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): signer 27112 bytes, total 44933.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): total 45,221 bytes.
-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): keygen 7349 bytes, total 45237.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `guard_blocks` without `pickCode`; signer 27400 bytes, total 45269.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): signer 27496 bytes, total 45365.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): signer 27632 bytes, total 45501.
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): total 45,625 bytes.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer 27,756 bytes, total 45,657; idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the signer image is 27824 bytes, the total 45725.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): total 46,105 bytes; the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): total 46,113 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): total 46,313 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): total 46,497 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): total 46,537 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): total 46,601 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) and bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): signer 28,204 bytes (cycle bound unchanged), verifier 11,096 bytes, total 46,681 bytes.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): signer 29,440 bytes (cycle bound 62,813,203,362), total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): signer 29,952 bytes (cycle bound 62,813,212,367), total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): verifier 11,104 bytes, total 49,509 bytes.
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
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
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
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
-- Modified 2026-12-16 (Yukon, packed data): sizes and the signer cycle bound for the packed key-generator and signer data segments.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolfCandidate.Match.Machine.RvsTwins
import ShrincsGolfCandidate.Match.Machine.RvsPaths
import ShrincsGolfCandidate.Match.Machine.RvsChains
import ShrincsGolfCandidate.Match.Machine.RvsHeader
import ShrincsGolfCandidate.Match.Machine.RvsSearch
import ShrincsGolfCandidate.Match.Machine.RvsRead
import ShrincsGolfCandidate.Match.Machine.RvsFOpen
import ShrincsGolfCandidate.Match.Machine.RvsRange
import ShrincsGolfCandidate.Match.Machine.RvsBounds
import ShrincsGolfCandidate.Match.Machine.RvsFields
import ShrincsGolfCandidate.Match.Machine.VerifyOk

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
open ShrincsGolf OracleComp OracleSpec
set_option maxRecDepth 8000

variable (b : Blocks)

open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)

private theorem trace_eq {β : Type} {R : Riscv.Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Riscv.Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) : asked h exec = asked h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: asked h (f (h q)) = q :: asked h (g (h q))
    rw [ih (h q)]

theorem sign_trace (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    asked h ((Top.sub69 layout69 (Keygen.images69 b.parts.image)).run .sign input) =
      asked h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input) := by
  obtain ⟨sk,msg⟩ := input
  unfold Submission.run
  rw [asked_bind,asked_pure,List.append_nil]
  exact trace_eq (b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl sk msg) h

/-- All exits, including rejection 26 and exhaustion, execute HALT. A
failure in the ideal program returns status one on the real machine. -/
theorem sign_halt (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    let imgs := Keygen.images69 b.parts.image
    let e := evalWithAnswerFn h (Riscv.execute (imgs .sign) CYCLE_LIMIT
      (initialState (Top.sub69 layout69 imgs) .sign input))
    let out := evalWithAnswerFn h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input)
    Loop.Done (imgs .sign) e.state out ∧ e.exit = (if out.isSome then .success else .failure) := by
  obtain ⟨sk,msg⟩ := input
  exact ((b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl sk msg).eval h).2

theorem sign_byteSize : (Keygen.images69 b.parts.image .sign).byteSize = 23048 :=
  b.size

theorem sign_cycles (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h
      ((Top.sub69 layout69 (Keygen.images69 b.parts.image)).run .sign input)).cycles ≤ 62904082084 :=
  (b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl).cycles_le h input

theorem admission : (Top.sub69 layout69 (Keygen.images69 b.parts.image)).Admission := by
  refine ⟨show Red.Sizes69.Valid by decide, ?_⟩
  intro pr
  cases pr with
  | keygen => exact Keygen.keygen_valid
  | sign => exact b.parts.valid (Signer.parts_fit b.length b.limit b.gap_bgp)
  | verify => exact Survive.verify_valid

theorem sign_all (proof : b.Proofs) : Top.ProgOkP layout69 (Keygen.images69 b.parts.image) .sign :=
  b.sign_ok proof rfl

theorem programs_ok (proof : b.Proofs) : ∀ pr, Top.ProgOkP layout69 (Keygen.images69 b.parts.image) pr
  | .keygen => Keygen.keygen_ok b.parts.image
  | .sign => b.sign_all proof
  | .verify => verify_ok rfl

theorem termination (proof : b.Proofs) :
    (Top.sub69 layout69 (Keygen.images69 b.parts.image)).Termination :=
  fun h p i => (b.programs_ok proof p h i).2.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleSpec Scheme Bud
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1000000 in
/-- This prefix has no run assumptions on the four open slots. A miss
includes marking the ban and restoring the loop or reaching the last HALT.
A hit stops before the twin test, even when the ideal answer is none. -/
theorem Blocks.search_or_retry (b : Blocks) (hs : b.search = searchCode)
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected}
    {a2 a1 a0 : Active} {s : MachineState} (cap : j ≤ REJ_CAP)
    (input : Row.Input b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    SimRun b.parts.image s
      (ftsRoundsM (skSeedOf sk) gd ROUNDS [] >>= fun o => query gd o (carry0 gd w0))
      396932383 fun t y cost =>
        cost.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 508495133 ∧
        ((y = none ∧ (if j+1 > REJ_CAP then Loop.Done b.parts.image t none else
            t.pc = 0x45cc ∧ Live b.parts t sk msg top x fuel i (j+1) (c.mark gd.pos 0))) ∨
          (Retained b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t ∧
            ∃ a d m n ans, Candidate gd.pos.uLog t a d m n ∧ y = chosen a d m n ans ∧
              WDigs t ((decodeHWotsTarget 0 (carry0 gd w0) ans).getD []) (htL 0))) := by
  obtain ⟨resume,l,_⟩ := b.linked_control
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit b.gap_bgp
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run l.controller (FtsSignP.owner_run l.owner)
    (FtsSignP.prepare_run l.prepare (FtsSignP.owner_merge l.owner)) input.pc (b.parts.data_at fit inp.1).2.1 input.digest sd
  refine FtsSignP.passBind call (m₂ := 300161051) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ := enter_run fit l.init l.grid l.jump l.walk
    (retain fit input out) out
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have hc := l.search
  rw [hs] at hc
  have trial := search_run hc (reader fit) l.walk l.route (guard_blocks fit (ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.node_at l.owner))
    ready bound packet.fix packet.count packet.skip
  refine SimRun.then_steps_var (M := 44) ((SimRun.steps_then st trial).conseq
    (show n+300000000 ≤ 300161007 by omega) (fun _ _ _ h _ => h)) ?_
  rintro v y _ ⟨bill,⟨price,frame,exit⟩,_,rfl⟩ _
  have iv := iz.keep fit (t := v) (by intro q hq; apply frame; simp [searchWrites]; omega)
    (FtsSignP.dig_frame frame (by intro q ha hb hd; simp [searchWrites]; omega) iz.digest)
  rcases exit with ⟨pc,rfl⟩ | hit
  · obtain ⟨u,jump,pc',_,iu⟩ := retry_run fit l.retry iv pc
    obtain ⟨r,m,hm,restore,done⟩ := Resume.failure_run fit resume (by decide : 0 < 4)
      pc' cap iu.saved iu.pending
    exact ⟨_,_,r,by omega,jump.trans restore,by simp only [ExecCost.add]; omega,
      Or.inl ⟨rfl,done⟩⟩
  · exact ⟨0,0,v,by decide,Steps.refl _,by simp only [ExecCost.add]; omega,Or.inr ⟨iv,hit⟩⟩

variable (twins : {xs : List (BitVec 32) // xs.length ≤ 91})
  (paths : {xs : List (BitVec 32) // xs.length ≤ 16})
  (chains : {xs : List (BitVec 32) // xs.length ≤ 92})
  (header : {xs : List (BitVec 32) // xs.length ≤ 62})

/-- Yukon S-Lb: the cashed words are the walk from word 14, the route head, the reread and the search head. -/
theorem cash_eq : Survive.Link.cashWords = Sr.UO.Guard.Grid.Walk.moveCode ++
    ((Sr.UO.Guard.Grid.Route.code.take 119 ++ Survive.Signer.pad 25 rereadCode) ++
      (Survive.Signer.pad 17 searchCode ++ Survive.Signer.pad 2 retryCode)) := by decide

def assemble : Blocks :=
  ⟨searchCode, twins.val, rereadCode, fOpenCode, paths.val, chains.val, header.val,
    search_fits, twins.property, reread_fits, fOpen_fits, paths.property, chains.property,
    header.property, cash_eq⟩

theorem assemble_proofs
    (sort : ∀ {im : Image}, CodeAt im 0x627c twins.val →
      CodeAt im 0x2680 ((Sr.UO.Retry.Twins.code.drop 29).take 20) → CodeAt im 0x6238 twinsEnd → TwinsSpec im)
    (path : ∀ {im : Image}, CodeAt im 0x319c Sr.UO.Retry.Lower.pathHeadWords → CodeAt im 0x2b4c ShrincsGolfCandidate.S2769.Machine.hlpPathBody → CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop →
      CodeAt im 0x2308 Sr.UO.Retry.pathMidWords → CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead → PathsSpec im)
    (chain : ∀ {im : Image}, CodeAt im 0x20f8 Sr.UO.Retry.chainsWords → ChainsSpec im)
    (head : ∀ {im : Image}, CodeAt im 0x3dc4 ShrincsGolfCandidate.S2769.Machine.hlpHeader → HeaderSpec im) :
    (assemble twins paths chains header).Proofs :=
  ⟨@search_run, @sort, @reread_run, @fOpen_run, @path, @chain, @head,
    @opening_bounds, @fields, @owner_range⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec Loop.Row.Final
set_option maxRecDepth 8000

def signer : Blocks :=
  assemble ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩

theorem signer_proofs : signer.Proofs :=
  assemble_proofs ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩
    @twins_run @paths_run @chains_run_at @header_run

def signImage : Image := signer.parts.image
def images69 : Program → Image := Keygen.images69 signImage
def submission69 : Submission := Top.sub69 layout69 images69

theorem images69_keygen : images69 .keygen = Keygen.program Keygen.continuation := rfl
theorem images69_sign : images69 .sign = signImage := rfl
theorem images69_verify : images69 .verify = verifyImage := rfl
theorem keygen_byteSize : (images69 .keygen).byteSize = 6758 := Keygen.keygen_byteSize signImage
theorem sign_byteSize : (images69 .sign).byteSize = 23048 := signer.sign_byteSize
theorem algorithm_bytes :
    (images69 .keygen).byteSize + (images69 .sign).byteSize + (images69 .verify).byteSize =
      39118 :=
  by rw [keygen_byteSize, sign_byteSize, images69_verify, verify_byteSize]

theorem admission69 : submission69.Admission := signer.admission

theorem sign_ok : Signer.Simulation images69 := signer.simulation signer_proofs rfl
theorem sign_all : Top.ProgOkP layout69 images69 .sign := sign_ok.ok

theorem programs_ok : ∀ p, Top.ProgOkP layout69 images69 p := signer.programs_ok signer_proofs

theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ 62904082084 :=
  signer.sign_cycles signer_proofs h input

theorem sign_trace (h : Hash) (input : Input Red.Sizes69 .sign) :
    S2795.Red.asked h (submission69.run .sign input) =
      S2795.Red.asked h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input) :=
  signer.sign_trace signer_proofs h input

theorem sign_halt (h : Hash) (input : Input Red.Sizes69 .sign) :
    let e := evalWithAnswerFn h (execute signImage CYCLE_LIMIT (initialState submission69 .sign input))
    let out := evalWithAnswerFn h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input)
    Loop.Done signImage e.state out ∧ e.exit = (if out.isSome then .success else .failure) :=
  signer.sign_halt signer_proofs h input

end ShrincsGolfCandidate.S2769.Machine.Survive
