-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `prepareCode` trimmed 272 -> 183 words (`gap` 269, `rest` 1832, image end `0x5604`); `Lz.bR1` at `0x42bc` (inside `Strip.code`, dropping `Lz.BGap`), `prepMLQuot` (`0x1c04`), `prepSyn0` (`0x4c90`), `prepSyn1` (`0x4c38`), `prepSyn2p1` (`0x386c`), `prepSyn2p2` (`0x3134`), `prepBody` (`0x3068`) wired from holes; `setup_run` calls `ubStoreSub` (`0x13e0`), `enter_run` passes `descFillSub` (`0x382c`) and `back` (`0x2874`); signer 19,492 bytes (`A = 31,145`), `cycleBound` 63,249,899,039.
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `twinsMoved` & `twinsHoleA` eliminated; `prepareCode` trimmed 364 -> 272 words (`gap` 358, `rest` 1921, image end `0x5768`); `ownerHoleB1` (`0x2344`), `ownerHoleB2` (`0x2d38`), `ownerBLV0` (`0x3e58`), `ownerBMID1` (`0x519c`), `prepAdd192` (`0x423c`), `prepBodyD` (`0x2e2c`), `prepLCall` (`0x2fcc`), `twinsDesc` (`0x4350`), `twinsSetup` (`0x3620`), `twinsUp` (`0x3644`), `twinsLoop` (`0x32a0`), `twinsBonext` (`0x2e64`), `twinsBg3` (`0x2e70`) wired from holes; signer 19,848 bytes (`A = 31,712`), `cycleBound` 63,249,899,038.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): `ownerMain` (0x4a64), `prepBodyD` (0x4b14), `prepLCall` (0x4b4c), `ownerHoleB1` (0x4b7c), `ownerMid2` (0x4d54), `twinsTest` (0x4d68), `prepRawLoop` (0x5164), `twinsTailH` (0x519c) come from `Row.body` holes; `Carry.code 0` at `0x51b0`; `prepareCode` 364w, `ownerCode` 0w at end (`gap` 450, `rest` 2013, image end `0x58d8`), signer 20,216 bytes (`A = 32,080`), `cycleBound` 63,017,082,084 unchanged.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `ownerHoleW` (28w @ `0x33a4`), `ownerHoleC` (29w @ `0x3a6c`), `ownerHoleS1` (15w @ `0x34b8`), `ownerHoleS2` (3w @ `0x3734`), `ownerHoleP` (14w @ `0x5800`), `ownerCode` 49w (`gap` 558, `rest` 2121, image end `0x5a88`), signer 20,648 bytes (`A = 32,512`), `cycleBound` 63,017,082,084 unchanged.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): `ownerHoleA1` (9w @ `0x27b8`) & `ownerHoleA2` (46w @ `0x295c`) come from `Compact.bank`, `ownerHoleB1` (12w @ `0x598c`) & `ownerHoleB2` (10w @ `0x5790`) come from `prepareCode`, `prepare_run` takes `CODE_hout_node_c1` @ `0x3924`, `ownerCode` 133w (`gap` 642, `rest` 2205, image end `0x5bd8`); signer 20,984 bytes, `cycleBound` 63,017,082,084.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): `CODE_run_chain` (45w at `0x2ea4`) & `ownerNl4` (5w at `0x2d68`) come from `cashWords`, `ownerCode` 204w (`gap` 713, `rest` 2276, image end `0x5cf4`); signer 21,268 bytes.
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): `CODE_hout_node_c1` (12w) appended to `Blocks.moved` at `0x3924..0x3954` (51/51w), `setup` (0x4c58) & `carryCode` (0x4cb8) & `ownerEx` (0x4d1c) come from `Row.body`, `ownerCode` 254w (`gap` 763, `rest` 2326, image end `0x5dbc`); signer 21,468 bytes.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): `twinsEnd`, `Walk.stayCode`, `b.twins`, and 2 trampolines (`twinsTr`) move to `0x3888..0x3924` (with 12 filler words `0x3924..0x3954`); gap 857 (last segment 49), rest 2420, image end 0x5f34; signer 21,844 bytes.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): twins <= 20 words (`twinsTest` at `0x59bc`, `GapAt.twTest`, `Proofs.twins`); gap 894 (last segment 86), rest 2457, image end 0x5fc8; signer 21,992 bytes.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): twins <= 21 words (`twinsMoved` at 0x57f8, `twinsEnd` re-encoded at 0x5f34; `GapAt.moved`, `Proofs.twins`); gap 895 (last segment 87), rest 2458, image end 0x5fcc; signer 21,996 bytes.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): `gap_at` takes the walk's put in K18's form (`Packed.PutG`, x1 = 0x3388) and the put trampoline at 0x26e0 for `Walk.linked`.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): twins ≤ 81 words (`twinsHoleA/B/C` at 0x5abc, 0x2914, 0x1ec0; `GapAt.holeA/holeB`, `Proofs.twins`); gap 961 (last segment 147), rest 2679, image end 0x639c; signer 22972 bytes.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): `twinsEnd` fills the setup/carry slot's pad (0x6238; `GapAt.twEnd`, `Proofs.twins`); twins ≤ 91 words; gap 971 (last segment 157), rest 2695, image end 0x63e8; signer 23048 bytes.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): the tail is `Lz.bLR` (`bT` then the decoder), `parts_rt`; signer 24596 bytes
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): the tail is `Lz.bT` (5 words); `node_at`; `guard_blocks`, `msUF` and `walk_runs` take the node routine from ownerCode.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the tail is `Lz.bL` (`limit : tail = Lz.bL`), `parts_r3`/`parts_tl`.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): signer 24704 bytes.
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): `Proofs.twins` takes the pick at 0x2680; twins ≤ 94 words; the gap pads its last segment to 519 words (gap 1333, rest 3057); signer 24800 bytes.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): the loop tail and the signer tail lose the decoder tail and `bEnd` (23 words); `Loop.linked` takes them from the twins words; signer 24872 bytes.
-- Modified 2026-12-18 (Yukon, R-f2a: `Loop.Fields.run` and `attempt_of_fresh` take the placement `pc = 0x45cc`, passed from the Blocks-level callers (plan: unit K5); no image change): `simulate_of_fresh`, `simulate_of_trees` take `Release.entry children = 0x43ac`.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): the tail is `Lz.bEnd` (5 words); `parts_r1`/`parts_r2`, `gap_bgp`; the generic runs take `bgp`; signer 24964 bytes.
-- Modified 2026-12-19 (Yukon, R-h1: prepareCode's hash-merge copy jumps to ownerCode's; idea: Yukon K5): `prepare_run` takes `owner_merge`; the generic `prep` takes the owner code.
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): `Blocks.tail` ends with the books generator (`Lz.bgenCode`, 47 words at 0x6a20; the tail is 47 words); `parts_fit` and the generic runs take `tbg` (`parts_bgen`, `Parts.Fits.bgen`); signer 25132 bytes.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): the finish block is 18 words; the image ends at 0x6a20; rest 3075 words, signer 25504 bytes.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): `Proofs.paths` takes the head at 0x319c (`Lower.At.pathHead`); `FOpenSpec`/`PathsSpec` use 0x319c; the tail is empty.
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): `Proofs.paths` and `close_sites` take the moved words at 0x6288; the tail is 16 words; signer 25608 bytes.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `Parts.Fits.disp` from `parts_disp`/`Blocks.gap_disp` (the dispatcher at gap word 880); `Walk.linked` gets the walk's put and hop.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): the batch slot holds `fOpen` then `hlpPathHead` (`batch_at`); `Proofs.paths` takes it; the tail is 62 words.
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): `Proofs.paths` takes the words at 0x2308 (`Retry.Linked.mid`); the tail is 67 words.
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): `Proofs.paths` takes the loop at 0x1ac8 (split off the packer stub hole); the tail is 77 words.
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): signer 25900 bytes.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the tail is the paths block alone (89 words); the chains come from `Retry.Linked.chains` at 0x20f8.
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the chains exit to and `HeaderSpec` starts at 0x3dc4; `Proofs.header` takes `hlpHeader` there (from `orderCode`); the tail ends with the chains; signer 26556 bytes.
-- Modified 2026-12-18 (Yukon, R-d sort part: the signer's order subroutine calls the selector's CODE_sort; idea: iwantaname21, submission b2b61243; the third copy: Yukon): `scheduled` gives `signer_runs` the selector's `CODE_sort` (0x3560).
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): `HeaderSpec` takes the stub at 0x19dc and `PackSpec` at 0x19f8; `close_sites` takes both from the `put`; the tail ends with the 62-word header; signer 26804 bytes.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): `TwinsSpec` and `sort_site` use the selector's `CODE_sort` at 0x3560.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): `close_sites` passes stage 3's dispatch pieces to `pack_run`; the tail is 9 words shorter; signer 27040 bytes.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): the tail is 9 words shorter; signer 27076 bytes.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `close_sites` passes the moved stage 4 to `pack_run`; the tail is 72 words shorter; signer 27112 bytes.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `close_sites` passes the moved pieces of `seg5` to `pack_run`; `guard_blocks`, `walk_runs`, `prepared_runs`, `TwinsSpec` and `msUF` drop the unused `pickCode` fact at 0x2414; the tail is 24 words shorter; signer 27400 bytes.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): `close_sites` passes the moved `seg6` (`seg6Hole`) to `pack_run`; the tail is 34 words shorter; signer 27496 bytes.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): `close_sites` passes the moved callees (`tailHole`) to `pack_run`; the tail is 31 words shorter; signer 27632 bytes.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): `HeaderSpec` takes `RouteTabAt` (from `Parts.Inputs`); the packer is 231 words, so the tail is 481 words and the signer image 27824 bytes.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `parts_batch_at` checks that the 52-word fOpen slot at 0x1c48 avoids the generator holes; the signer image is 400 bytes smaller: sizes 13,760, 22,984 and 25,512 + 4 * words, 28,204.
-- Modified 2026-12-17 by ty-perbole. Link PR 1007’s 69-word header and rank scanner on PR 1008, moving the packer to 0x6e30.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 1,584 bytes smaller than PR 1006's and its proved start-up 38,359 cycles shorter (fold tables from RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a)): sizes, cycle bound (62,813,203,362) and margins follow.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 1,072 bytes smaller and its proved start-up 29,354 cycles shorter: sizes, cycle bound (62,813,212,367) and margins follow.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Use 42 reserved signer words for the new digit decoder.
-- Modified 2026-12-16 (Yukon, packed data): signer size 35,888 bytes and cycle bound 62,813,213,245 (the unpacking stage adds 81,414 cycles).
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.RvsOwner
import ShrincsGolfCandidate.Match.Machine.RvsCarry
import ShrincsGolfCandidate.Match.Machine.RvsPack
import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.C18Walk
import ShrincsGolfCandidate.Match.ProgramSearchDefs

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp Riscv Scheme Survive.Starts
open Survive.Release (At Ready)
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

def signRest (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig) := do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.signLoopS searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair, z.2⟩ (saltSeed a) M_FTS 0 0 {}

def cycleBound : Nat := 63249899057

def signResult (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
  (if e.exit = .success then some (readBuffer e.state 80 2754) else none) = o ∧
  e.compressions = blocks ∧ spent + e.cycles ≤ cycleBound

def signHalt (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
  signResult spent e o blocks calls ∧ Loop.Done im e.state o ∧
  e.exit = (if o.isSome then .success else .failure)

/-- Expose the indexed simulation before projecting away the cycle slack.
Every branch of this relation matches the next ideal query exactly. -/
def Simulation (imgs : Program → Image) : Prop :=
  ∀ sk msg, ExecSim (signHalt (imgs .sign) 0)
    (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
    (Bud.signIdealS searchP (Bud.againU fullUP) sk msg)

def AfterRelease (p : Parts) (pc : BitVec 64) : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (t : RiscvZkvm.Rv64.MachineState)
      (z : TreeOut × Sparse.Cache) (stepsUsed : Nat),
    stepsUsed ≤ Survive.Release.budget →
    Out (Sparse.treeM searchP (skSeedOf sk)) z →
    ∀ q, z.1.top = some q → t.pc = pc + 72 → Ready p t sk msg ⟨q, z.2⟩ →
    ExecSim (signHalt p.image (SFit.layer 3 + 13625056)) (execute p.image (CYCLE_LIMIT - stepsUsed) t)
      (signRest sk msg z)

def body (tail : List (BitVec 32)) :=
  Release.code ++ (Begin.code ++ (Strip.code ++ (Loop.code ++ tail)))

theorem linked {p : Parts} (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ body tail) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+336) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ CodeAt p.image (base+660) tail ∧
    p.image.byteSize = 12808 + 4*(children.length+tail.length) + p.extra.length := by
  obtain ⟨rel,child,init,b,size⟩ :=
    Begin.linked h children (Strip.code ++ (Loop.code ++ tail)) rest d dec target
  obtain ⟨strip,loop⟩ := Fold91.split_code b
  change CodeAt p.image (Release.entry children+336+208) (Loop.code ++ tail) at loop
  rw [BitVec.add_assoc] at loop
  obtain ⟨ctl,last⟩ := Fold91.split_code loop
  refine ⟨rel,child,init,strip,ctl,?_,?_⟩
  · change CodeAt p.image (Release.entry children+544+116) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [size,List.length_append,List.length_append,show Strip.code.length = 52 from rfl,
      show Loop.code.length = 29 from rfl]
    omega

def steps := 94+(1278+Loop.budget M_FTS 0)
def cycles := 229+1302+Loop.budget M_FTS 0

theorem cycle_account :
    SFit.layer 3 + 13625056 + (cycles+1) = cycleBound ∧
    cycleBound + 5469577679 = CYCLE_LIMIT := by
  constructor <;> decide

theorem room : Release.budget + (steps+1) ≤ CYCLE_LIMIT ∧
    SFit.layer 3 + 13625056 + (cycles+1) < CYCLE_LIMIT := by
  constructor <;> decide +kernel

theorem Simulation.cycles_le {imgs : Program → Image} (run : Simulation imgs)
    (hash : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles ≤ cycleBound := by
  obtain ⟨sk,msg⟩ := input
  refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
  have cost := ((run sk msg).eval hash).1.2.2
  rwa [Nat.zero_add] at cost

theorem Simulation.ok {imgs : Program → Image} (run : Simulation imgs) :
    Top.ProgOkP layout69 imgs .sign := by
  rintro hash ⟨sk,msg⟩
  let sub := Top.sub69 layout69 imgs
  have sim := run sk msg
  obtain ⟨out,blocks,_⟩ := (sim.eval hash).1
  exact ⟨(eval_run_output sub .sign (sk,msg) hash).trans out,
    (eval_run_compressions sub .sign (sk,msg) hash).trans blocks,
    (hashCalls_run sub .sign (sk,msg) hash).trans (sim.hashCalls_eq hash),
    lt_of_le_of_lt (run.cycles_le hash (sk,msg)) (by decide)⟩

section
variable {p : Parts} {base : Word} (h : p.Fits) (hbase : base = 0x4114)
    (init : CodeAt p.image (base+72) Begin.code)
    (hc : CodeAt p.image (base+544) Loop.code)
    (setup : CodeAt p.image (base+336) Strip.code)
    (miss : Loop.Miss p (base+544)) (attempt : Loop.Attempt p (base+544))
include h hbase init hc setup miss attempt

theorem finish_run (sk : SecretKey) (msg : Message) (s : MachineState)
    (z : TreeOut × Sparse.Cache) (q) (ok : z.1.top = some q) (range : Loop.CacheRange z.2)
    (pos : s.pc = base+72) (ready : Ready p s sk msg ⟨q,z.2⟩) :
    SimRun p.image s (signRest sk msg z) steps (Loop.Post p.image cycles) := by
  rw [signRest,ok]
  have init' : CodeAt p.image 0x415c Begin.code := by rw [hbase] at init; exact init
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
    (m₂ := 1278+Loop.budget M_FTS 0) (Begin.salt0_run h init' (pos.trans (by rw [hbase]; rfl)) ready) ?_
  rintro t x c ⟨last,first,rfl⟩ _
  have setup' : CodeAt p.image 0x4264 Strip.code := by rw [hbase] at setup; exact setup
  have last' : t.pc = 0x4264 := last.trans rfl
  obtain ⟨u,st,head⟩ := Strip.run h setup' last' first
  have head' := head
  rw [show (0x4334 : Word) = base+544 by rw [hbase]; rfl] at head'
  have hmod : CodeAt p.image (base+544-300#64) StrideRun.mod91Red := by
    have r := CodeAt.sub init 43 13 (by decide)
    rw [show (Begin.code.drop 43).take 13 = StrideRun.mod91Red by decide,
      show base+72+BitVec.ofNat 64 (4*43) = base+544-300#64 by bv_omega] at r
    exact r
  have tail := Loop.loop_run hc hmod miss attempt (top := ⟨q,z.2⟩) range (Nat.zero_add _) (by decide) head'
  refine (SimRun.steps_then st tail).conseq le_rfl ?_
  rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
  exact ⟨done,by simp only [ExecCost.add,cycles]; omega⟩

theorem after_release : AfterRelease p base := by
  intro sk msg t z n hn out q ok pos ready
  have fuel := room.1
  refine (finish_run h hbase init hc setup miss attempt sk msg t z q ok (Loop.Range.cache_range out) pos ready).halt (by omega) ?_
  rintro u o c ⟨⟨halt,service,status,out⟩,cap⟩ _
  refine ⟨halt,service,⟨?_,rfl,(Nat.add_le_add_left (Nat.add_le_add_right cap 1) _).trans_eq
    cycle_account.1⟩,⟨halt,service,status,out⟩,?_⟩
  · cases o <;> simp [status]
    exact out _ rfl
  · cases o <;> simp [status]

theorem simulate (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000) :
    Simulation imgs := by
  intro sk msg
  let sub := Top.sub69 layout69 imgs
  have pick : Sr.TopE.Select.Children p.image 0x3428 0xfa0000 := Sr.TopE.Select.signer_children (p.link h).children runs
  have release' : At p.image 0x4114 := by rw [hbase] at release; exact release
  have tree := Release.start_run h embeddedAt release' (sub := sub) rfl image pick sk msg
  have sim : ExecSim (signHalt p.image 0)
      (execute p.image CYCLE_LIMIT (initialState sub .sign (sk,msg)))
      (Bud.signIdealS searchP (Bud.againU fullUP) sk msg) := by
    have fuel := room.1
    refine tree CYCLE_LIMIT (by omega) (signRest sk msg) (signHalt p.image 0) ?_
    rintro t z c ⟨⟨post,_,bound⟩,out⟩ used
    unfold Release.ResultAt at post
    cases top : z.1.top with
    | none =>
      rw [top] at post
      obtain ⟨halt,service,fail⟩ := post
      have left : 1 ≤ CYCLE_LIMIT - c.steps := by omega
      rw [← Nat.sub_add_cancel left,execute_halt _ halt service,signRest,top]
      refine ExecSim.pure ⟨⟨?_,rfl,?_⟩,⟨halt,service,fail,by simp⟩,?_⟩
      · simp [Execution.charge,fail]
      · rw [Nat.zero_add]
        exact (Nat.add_le_add_right bound 1).trans (by decide)
      · simp [Execution.charge,fail]
    | some q =>
      rw [top] at post
      have finish := after_release h hbase init hc setup miss attempt
      have post1 : t.pc = base + 72 := post.1.trans (by rw [hbase])
      refine (finish sk msg t z c.steps used out q top post1 post.2).conseq ?_
      rintro e o b n ⟨⟨output,blocks,cost⟩,done⟩
      exact ⟨⟨output,congrArg (c.blocks + ·) blocks,
        by rw [Nat.zero_add]; exact (Nat.add_le_add_right bound _).trans cost⟩,done⟩
  rw [← image] at sim
  exact sim

theorem sign_ok (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000) :
    Top.ProgOkP layout69 imgs .sign := by
  exact (simulate h hbase init hc setup miss attempt embeddedAt image release runs).ok

end

theorem linked_attempt {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 962) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) (placed : Release.entry children = 0x4114) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+336) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ Loop.At p.image (base+544) ∧
    CodeAt p.image (base+1376) mid ∧ CodeAt p.image (base+5224) rest ∧
    p.image.byteSize = 17372 + 4*(children.length+rest.length) + p.extra.length := by
  obtain ⟨entry,child,init,strip,loop,tail,size⟩ :=
    linked h children (Loop.tail mid rest) bodyEq d dec target
  have pos : Release.entry children + 544 + 116 = Release.entry children + 660 :=
    BitVec.add_assoc _ 544 116
  rw [← pos] at tail
  obtain ⟨atLoop,m,r⟩ := Loop.linked len tail
    (by have r := CodeAt.sub ((p.link h).lower.search.body) 6 18 (by decide); exact r)
    (by rw [placed]; rfl)
  rw [BitVec.add_assoc] at m r
  refine ⟨entry,child,init,strip,loop,atLoop,m,r,?_⟩
  rw [size]
  simp only [Loop.tail,List.length_append,len,show Loop.Gate.code.length = 74 from rfl,
    show Loop.Fields.start.length = 77 from rfl,show Loop.Short.code.length = 28 from rfl]
  omega

section
variable {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 962) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000)
    (fresh : Loop.Fresh p (Release.entry children+544))
    (placed : Release.entry children = 0x4114)
include h len bodyEq dec target image runs fresh placed

theorem simulate_of_fresh
    (hrej : CodeAt p.image (Release.entry children + 544 + 1120) [0x001a8a93#32, 0xfe6a8313#32, 0xb8031ce3#32])
    (hfail : CodeAt p.image (Release.entry children + 544 + 1132) Release.fail)
    (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) : Simulation imgs := by
  obtain ⟨entry,_,init,strip,loop,atLoop,_⟩ := linked_attempt h children mid rest len bodyEq d dec target placed
  exact simulate h placed init loop strip (Loop.Gate.miss h atLoop.gate)
    (Loop.attempt_of_fresh h atLoop hrej hfail (by rw [placed]; rfl) fresh) embeddedAt image entry runs

end

section
variable {p : Parts} (h : p.Fits) (children trees rest : List (BitVec 32))
    (len : trees.length = 884)
    (bodyEq : p.rest = children ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000)
    (work : CodeAt p.image (Release.entry children+1688) trees →
      CodeAt p.image (Release.entry children+5224) rest →
      Loop.Resume.Trees p (Release.entry children+544) ∧ CodeAt p.image 0x4e68 DpBoot.embedded)
    (placed : Release.entry children = 0x4114)
include h len bodyEq dec target image runs work placed

theorem simulate_of_trees : Simulation imgs := by
  have size : (Loop.Resume.code ++ trees).length = 962 := by
    rw [List.length_append,len,show Loop.Resume.code.length = 78 from rfl]
  obtain ⟨_,_,_,_,_,_,mid,tail,_⟩ := linked_attempt h children _ rest size bodyEq d dec target placed
  have addr : Release.entry children+544+832 = Release.entry children+1376 := BitVec.add_assoc _ 544 832
  have mid' : CodeAt p.image (Release.entry children+544+832) (Loop.Resume.code ++ trees) := by
    rw [addr]; exact mid
  obtain ⟨atRes,start⟩ := Loop.Resume.linked mid'
  have embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded := by
    rw [BitVec.add_assoc] at start
    exact (work start tail).2
  exact simulate_of_fresh h children _ rest size bodyEq d dec target image runs
    (Loop.Resume.fresh_at h placed (fun x y => (work x y).1) mid tail) placed
    atRes.rejectAt atRes.endFailAt embeddedAt

end

open Sr.TopE.Select.Fallback.C18 (signerTail signer_runs)

theorem scheduled {p : Parts} (h : p.Fits) {suffix : List (BitVec 32)}
    (bodyEq : p.rest = signerTail ++ suffix) :
    Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000 := by
  have rest := (p.link h).rest
  rw [bodyEq] at rest
  apply signer_runs
  · exact (Fold91.split_code rest).1
  · exact Sr.TopE.Select.Fallback.C18.walkS_of (p.link h).lower.walk (p.link h).lower.search.stub
      (p.indexSub_at h) (p.pubSub_at h) (p.childPairSub_at h) (p.packSub_at h)
  · exact (p.link h).lower.search.sort

section
variable {p : Parts} (h : p.Fits) (trees rest : List (BitVec 32))
    (len : trees.length = 884)
    (bodyEq : p.rest = signerTail ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (stop : p.stop = 0x4f10006f) {imgs : Program → Image} (image : imgs .sign = p.image)
    (work : CodeAt p.image (0x4114+1688) trees → CodeAt p.image (0x4114+5224) rest →
      Loop.Resume.Trees p (0x4114+544) ∧ CodeAt p.image 0x4e68 DpBoot.embedded)
include h len bodyEq stop image work

theorem simulate_scheduled : Simulation imgs := by
  have entry : Release.entry signerTail = 0x4114 := by
    rw [Release.entry,Fold91.next,Sr.TopE.Select.Fallback.C18.signerTail_length]
    rfl
  exact simulate_of_trees h signerTail trees rest len bodyEq 0xcf0 (by rw [stop]; rfl)
    (by rw [entry]; rfl) image (scheduled h bodyEq) (by rw [entry]; exact work) entry

end

def parts (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := [])
    (moved : List (BitVec 32) := []) : Parts :=
  ⟨[19],(fOpen ++ List.replicate 52 19).take 52,0x6210206f,0x2410206f,0x4f10006f,
    signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail),[],moved⟩

theorem parts_layout (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := [])
    (moved : List (BitVec 32) := []) :
    Loop.Row.Layout (parts gap tail fOpen moved) :=
  ⟨rfl,rfl,rfl⟩

variable {gap tail fOpen moved : List (BitVec 32)}

theorem parts_length (len : gap.length = 235) :
    (parts gap tail fOpen moved).rest.length = 1798 + tail.length := by
  simp only [parts,Sr.TopE.Select.Fallback.C18.signerTail_length,body,Loop.tail,
    List.length_append,Loop.Row.body_length,len,
    show Release.code.length = 18 from rfl,show Begin.code.length = 66 from rfl,
    show Strip.code.length = 52 from rfl,show Loop.code.length = 29 from rfl,
    show Loop.Gate.code.length = 74 from rfl,show Loop.Fields.start.length = 77 from rfl,
    show Loop.Short.code.length = 28 from rfl,show Loop.Resume.code.length = 78 from rfl]
  omega

/-- Yukon P6c: `Lz.bR1` (30w at 0x42bc) lives inside `Strip.code` (rest words 598..627). -/
theorem parts_r1 : ((parts gap tail fOpen moved).rest.drop 598).take 30 = Lz.bR1 := by
  have e : (parts gap tail fOpen moved).rest.drop 576 =
      Strip.code ++ (Loop.code ++ Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  rw [show 598 = 576 + 22 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (show 22 ≤ Strip.code.length by decide),
    List.take_append_of_le_length (show 30 ≤ (Strip.code.drop 22).length by decide)]
  decide +kernel

/-- Yukon P6a: `Lz.bR2` (14w at 0x4b78) lives in `Row.body` hole0 (rest words 1157..1170). -/
theorem parts_r2 : ((parts gap tail fOpen moved).rest.drop 1157).take 14 = Lz.bR2 := by
  have e : (parts gap tail fOpen moved).rest.drop 914 = Loop.Row.body ++ (gap ++ tail) := rfl
  rw [show 1157 = 914 + 243 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (by rw [Loop.Row.body_length]; omega),
    List.take_append_of_le_length (by simp only [List.length_drop,Loop.Row.body_length]; omega)]
  decide +kernel

/-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): signer schedule words 482.. (0x40ec, `orderTail`'s pad) hold
`Lz.bP`. -/
theorem parts_r3 : ((parts gap tail fOpen moved).rest.drop 482).take 10 = Lz.bP := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

/-- Yukon R3B (ours): rest words 1313.. (`Row.body` word 399..) are the shared buffer init and its `ret`. -/
theorem parts_r4 : ((parts gap tail fOpen moved).rest.drop 1313).take 20 = ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole := by
  have e : (parts gap tail fOpen moved).rest.drop 914 = Loop.Row.body ++ (gap ++ tail) := rfl
  rw [show 1313 = 914 + 399 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (by rw [Loop.Row.body_length]; omega),
    List.take_append_of_le_length (by simp only [List.length_drop,Loop.Row.body_length]; omega)]
  decide +kernel

/-- Yukon P5a (ours): `leftBodyP5` (`0x3f9c`, 22w) and `ownerHoleC` (`0x3a6c`, 29w) in `signerTail`. -/
theorem parts_r5 : ((parts gap tail fOpen moved).rest.drop 398).take 22 = Sr.TopE.Select.leftBodyP5 := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

theorem parts_r6 : ((parts gap tail fOpen moved).rest.drop 66).take 29 = Sr.TopE.Select.Fallback.C18.ownerHoleC := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

/-- Yukon P6a (ours): `childPairSub` (`0x4b14`), `packSub` (`0x3e20`), hoisted `batchBuildCodeK6` (`0x3ba0`),
and `ownerBLV0` (`0x3e58`). -/
theorem parts_r7 : ((parts gap tail fOpen moved).rest.drop 1132).take 25 = Sr.Packed.childPairSub := by
  have e : (parts gap tail fOpen moved).rest.drop 914 = Loop.Row.body ++ (gap ++ tail) := rfl
  rw [show 1132 = 914 + 218 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (by rw [Loop.Row.body_length]; omega),
    List.take_append_of_le_length (by simp only [List.length_drop,Loop.Row.body_length]; omega)]
  decide +kernel

theorem parts_r8 : ((parts gap tail fOpen moved).rest.drop 303).take 14 = Sr.Packed.packSub := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

theorem parts_r9 : ((parts gap tail fOpen moved).rest.drop 143).take 20 =
    Sr.TopE.Select.batchBuildCodeK6 ++ [0x00100313#32,0xa6640ee3#32] := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

theorem parts_r10 : ((parts gap tail fOpen moved).rest.drop 317).take 9 = Sr.TopE.Select.Fallback.ownerBLV0 := by
  have e : (parts gap tail fOpen moved).rest =
      signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail) := rfl
  have hl : 492 ≤ signerTail.length := by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]
  rw [e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  decide +kernel

theorem parts_add192 : ((parts gap tail fOpen moved).rest.drop 566).take 10 = FtsSignP.prepAdd192 := by
  have e : (parts gap tail fOpen moved).rest.drop 510 =
      Begin.code ++ (Strip.code ++ (Loop.code ++ Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail)) := rfl
  rw [show 566 = 510 + 56 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (show 56 ≤ Begin.code.length by decide),
    List.take_append_of_le_length (show 10 ≤ (Begin.code.drop 56).length by decide)]
  decide +kernel

theorem parts_twinsDesc : ((parts gap tail fOpen moved).rest.drop 635).take 7 = StrideRun.twinsDescCode := by
  have e : (parts gap tail fOpen moved).rest.drop 628 =
      Loop.code ++ Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail := rfl
  rw [show 635 = 628 + 7 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (show 7 ≤ Loop.code.length by decide),
    List.take_append_of_le_length (show 7 ≤ (Loop.code.drop 7).length by decide)]
  decide +kernel

theorem parts_fit (len : gap.length = 235) (limit : tail = []) (hm : moved.length ≤ 51) :
    (parts gap tail fOpen moved).Fits := by
  refine ⟨by simp only [parts,List.length_cons,List.length_nil,List.length_take,
    List.length_append,List.length_replicate]; omega,Nat.zero_le _,rfl,?_,
    by rw [parts_length len,limit,List.length_nil],rfl,hm,parts_r1,parts_r2,
    parts_r3,parts_r4,parts_r5,parts_r6,parts_r7,parts_r8,parts_r9,parts_r10⟩
  rw [parts_length len,limit,List.length_nil]
  change 140148+4*(1798+0)+0 < 2^20
  omega

theorem parts_size (len : gap.length = 235) (limit : tail = []) (hm : moved.length ≤ 51) :
    (parts gap tail fOpen moved).image.byteSize = 19340 + 4*tail.length := by
  rw [Parts.byteSize _ (parts_fit len limit hm),parts_length len]
  change 12148+4*(1798+tail.length)+0 = _
  omega

/-- Yukon R-d (idea: iwantaname21, submission b2b61243; extended by Yukon): the header block at 0x3ff4, words 30.. of the signer's `orderCode`
(signer schedule word 420, from 0x3964). -/
theorem header_at (fit : (parts gap tail fOpen moved).Fits) : CodeAt (parts gap tail fOpen moved).image 0x3ff4 ShrincsGolfCandidate.S2769.Machine.hlpHeader := by
  have rest := ((parts gap tail fOpen moved).link fit).rest
  change CodeAt _ 0x3964 (signerTail ++ _) at rest
  have h := CodeAt.sub (Fold91.split_code rest).1 420 62
    (by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]; decide)
  have heq := Sr.TopE.Select.Fallback.C18.signerTail_header
  rw [heq] at h
  exact h

theorem parts_batch_at (fit : (parts gap tail fOpen moved).Fits) (hf : fOpen.length ≤ 52) :
    CodeAt (parts gap tail fOpen moved).image 0x1c48 fOpen := by
  have hb : (parts gap tail fOpen moved).body.length < 2 ^ 32 := by
    have cap := ((parts gap tail fOpen moved).runtime_valid fit).1
    rw [(parts gap tail fOpen moved).image_eq,Link.convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm := Link.fallback_length (parts gap tail fOpen moved).scan (parts gap tail fOpen moved).batch fit.space
  have hc : CodeAt (parts gap tail fOpen moved).runtime
      (Link.fallbackRoot Sr.UO.offerPre (parts gap tail fOpen moved).scan + 268#64)
      (parts gap tail fOpen moved).batch := by
    rw [(parts gap tail fOpen moved).image_eq]
    refine (Link.fallback_code Sr.UO.offerPre _ _
      (parts gap tail fOpen moved).scan (parts gap tail fOpen moved).batch fit.space ?_).2.2.2.2.1
    rw [← Link.wots_length Sr.UO.offerPre _ _ hm]
    exact hb
  change CodeAt _ 0x1c48 _ at hc
  have hl : ((parts gap tail fOpen moved).batch).length ≤ 52 := by
    change ((fOpen ++ List.replicate 52 19).take 52).length ≤ 52
    exact List.length_take_le _ _
  have hc' := (parts gap tail fOpen moved).lift_at hc (by
    change DpBoot.clear 7240 _ = true
    simp only [DpBoot.clear,DpBoot.holes,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    omega)
  have sub := CodeAt.sub hc' 0 fOpen.length (by
    change 0 + fOpen.length ≤ ((fOpen ++ List.replicate 52 19).take 52).length
    simp only [List.length_take,List.length_append,List.length_replicate]; omega)
  have e : (((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length = fOpen := by
    rw [List.drop_zero,List.take_take,Nat.min_eq_left hf,List.take_left' rfl]
  change CodeAt _ 0x1c48 ((((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length) at sub
  rw [e] at sub
  exact sub

section
variable (len : gap.length = 235) (limit : tail = []) (hm : moved.length ≤ 51)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen moved).image)
    (work : let p := parts gap tail fOpen moved
      (∀ k, Loop.Row.At p k) → CodeAt p.image 0x4bb0 Loop.Carry.tailCode →
      CodeAt p.image 0x51b0 (Loop.Carry.code 0) →
      CodeAt p.image 0x4e38 Loop.Row.scanRankCode →
      CodeAt p.image 0x4c58 Loop.Row.ftsSetup → CodeAt p.image 0x4cb8 carryCode →
      CodeAt p.image 0x4d1c Loop.Row.ownerEx → Loop.Row.HolesAt p.image →
      CodeAt p.image 0x51d0 gap → CodeAt p.image 0x557c tail → Loop.Resume.Trees p 0x4334)
include len limit hm image work

theorem simulate_parts : Simulation imgs := by
  have fit : (parts gap tail fOpen moved).Fits := parts_fit len limit hm
  refine simulate_scheduled fit (Loop.Row.body ++ gap) tail ?_ rfl rfl image ?_
  · rw [List.length_append,Loop.Row.body_length,len]
  intro rows post
  obtain ⟨hc,last⟩ := Fold91.split_code rows
  rw [Fold91.next,Loop.Row.body_length] at last
  obtain ⟨placed,tailR,fSet,cCode,exCode,carry,holes⟩ := Loop.Row.linked (parts_layout gap tail fOpen moved) hc
  obtain ⟨scan,embedded⟩ := Loop.Row.scan_and_embedded_at hc
  exact ⟨work placed tailR carry scan fSet cCode exCode holes last post, embedded⟩

end

section
variable (len : gap.length = 235) (limit : tail = []) (hm : moved.length ≤ 51)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen moved).image)
    (work : let p := parts gap tail fOpen moved
      CodeAt p.image 0x4e38 Loop.Row.scanRankCode →
      CodeAt p.image 0x4c58 Loop.Row.ftsSetup → CodeAt p.image 0x4cb8 carryCode →
      CodeAt p.image 0x4d1c Loop.Row.ownerEx → Loop.Row.HolesAt p.image →
      CodeAt p.image 0x51d0 gap → CodeAt p.image 0x557c tail → Loop.Row.Suffix p)
include len limit hm image work

theorem simulate_of_suffix : Simulation imgs := by
  refine simulate_parts len limit hm image ?_
  intro p hc tailR carry scan fSet cCode exCode holes front back
  have fit : (parts gap tail fOpen moved).Fits := parts_fit len limit hm
  exact @Loop.Row.trees (parts gap tail fOpen moved) fit (parts_layout gap tail fOpen moved) hc tailR carry
    (Loop.Row.finish_of_suffix fit (work scan fSet cCode exCode holes front back))

end

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

structure Retained (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

def Stable (s t : MachineState) := ∀ q : Word,
  q.toNat < 80 ∨ (0x10000 ≤ q.toNat ∧ q.toNat < 0x40000) ∨
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x700000) ∨
    (0xb80000 ≤ q.toNat ∧ q.toNat < 0xeda000) ∨ 0xfa0000 ≤ q.toNat →
      t.getMem q = s.getMem q

theorem Retained.keep (fit : p.Fits)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (keep : Stable s t) (dig : DigMem t gd) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  have held {r : Fin 3} {win : Selected} {active : Active}
      (h : Held r gd win active s (s.getMem (Carry.slot r.castSucc))) :
      Held r gd win active t (t.getMem (Carry.slot r.castSucc)) := by
    rw [keep _ (by fin_cases r <;> decide)]
    apply h.keep
    · have := FreshRows.slab_room r
      intro q lo hi
      apply keep; omega
    · intro k hk q hq
      obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
      apply keep; omega
  refine ⟨input.saved.keep fit (fun q hq => keep q (by omega)),
    ⟨input.pending.prefixAt.keep ?_,input.pending.one,input.pending.zero⟩,
    dig,held input.two,held input.one,held input.zero,
    (keep _ (by decide)).trans input.carry⟩
  · intro a ha
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem retain (fit : p.Fits) (input : Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (ready : FtsSignP.Ready s t gd o) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  refine Retained.keep fit ⟨input.saved,input.pending,input.digest,input.two,input.one,input.zero,input.carry⟩
    ?_ (FtsSignP.dig_frame ready.frame ?_ input.digest)
  · intro q hq
    apply ready.frame
    simp [FtsSignP.rdR,slotA]
    omega
  · intro n lo mid hi
    simp [FtsSignP.rdR,slotA]
    omega

theorem loaded_prefix {a : Nat} {xs ys : List Byte} (h : DataAt (xs ++ ys) a t)
    (len : xs.length % 8 = 0) : DataAt xs a t := by
  intro i hi
  have v := h i (by rw [List.length_append]; omega)
  rw [Machine.drop_take_left (by omega)] at v
  exact v

theorem loaded_suffix {a n b : Nat} {xs ys : List Byte} (h : DataAt xs a t)
    (atBase : a+n = b) (aligned : n%8 = 0) (part : xs.drop n = ys) : DataAt ys b t := by
  subst ys b
  intro i hi
  rw [List.length_drop] at hi
  have v := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at v
  exact v

theorem f_loaded (fit : p.Fits) (data : DataAt p.runtime.data (dataBase p.runtime) t)
    {u : Nat} (hu : u = 4 ∨ u = 5 ∨ u = 6) : DataAt (fTable u) (fAddr u) t := by
  let extra := p.extra ++ Sr.UO.Retry.Lower.books
  obtain ⟨le,al⟩ := p.data_fit fit
  obtain ⟨_,_,_,pos,eq⟩ := Link.linked (Link.conversions p.body) extra le al
  have all : DataAt fTables RO_SEARCH_F t := by
    refine loaded_prefix (ys := signDataSections.flatMap Prod.snd) ?_ (by rw [fTables_length])
    exact loaded_suffix (n := 74624 + extra.length) data ((Nat.add_assoc _ _ _).symm.trans pos)
      (by change extra.length%16 = 0 at al; omega) eq
  have len (k : Nat) : (fTable k).length%8 = 0 := by rw [fTable_length]; omega
  have l4 := fTable_length 4
  have l5 := fTable_length 5
  unfold fTables at all
  have mid : DataAt (fTable 5 ++ fTable 6) (fAddr 5) t :=
    loaded_suffix all (n := (fTable 4).length) (by rw [l4]; rfl) (len _) List.drop_left
  rcases hu with rfl | rfl | rfl
  · exact loaded_prefix all (len _)
  · exact loaded_prefix mid (len _)
  · exact loaded_suffix mid (n := (fTable 5).length) (by rw [l5]; rfl) (len _) List.drop_left

theorem search_inputs (fit : p.Fits)
    (old : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) t ∧
    Sr.UO.Guard.Describes gd.pos.uLog 0 (ftsShape gd.pos.uLog) ∧
    (∀ d < 3, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
      t.getMem (0x1240 + w (8*d)) = w ((gd.ch.digits 0).getD d 0)) ∧
    (∀ i < fTips gd.pos.uLog, NodeAt t (w (0xc0000+64*i)) (o.1.getD i 0).1 ∧
      NodeAt t (w (0xc0020+64*i)) (o.1.getD i 0).2) := by
  have u := FtsSignP.uLog_mem gd.pos
  refine ⟨f_loaded fit old.saved.inp.1 u,Sr.UO.Guard.describes_fts (by omega),?_,?_⟩
  · intro d hd
    have caps := owner_caps gd 0 (gd.owner 0) (by decide)
    have len : d < (ownerDigits gd 0 (gd.owner 0)).length := by
      rw [caps.1]
      exact lt_of_lt_of_le hd (show 3 ≤ 4 by decide)
    exact ⟨caps.2.2 d len,out.digits d len⟩
  · intro i hi
    have h := out.tops i (by rw [out.length]; exact hi)
    rw [show 0xc0000+64*i+32 = 0xc0020+64*i by omega] at h
    exact h

def after (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : GoodDigest) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active)
    (o : FtsSignP.OwnerOut) : OracleComp HashSpec Outcome := do
  let cr := (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat o.1 (gd.ch.digits 0)
  let r ← fullUP (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) k
  let some (f,d0) ← askFts gd (r.map fun v =>
      (openFts gd v.1 o.2.1 o.2.2, (decodeHWotsTarget 0 cr v.2).getD []))
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [openLayer gd.pos 0 w0 a0 d0,openLayer gd.pos 1 w1 a1 w0.word,
    openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))

theorem last_eq : last sk top x i gd c w2 w1 w0 a2 a1 a0 =
    ftsRoundsM (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c w2 w1 w0 a2 a1 a0 := by
  rw [last,fts_again]
  simp only [ftsOfferU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => ?_
  simp only [after,pure_bind]
  rfl

structure SearchReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x3894
  stack : t.getReg .x2 = 0xfa0000
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  digits : ∀ d < 3, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
    t.getMem (0x1240 + w (8*d)) = w ((gd.ch.digits 0).getD d 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
  rows : ∀ d < gd.pos.uLog+4, ∀ z < 2^d, Sr.UO.Guard.Grid.Row t gd.pos.uLog d z
  clear : ∀ k < 49152, t.getMem (w (0x9e0000+8*k)) = 0

/-- Yukon P2 / OD (idea: RKursatV, submission 9801fd29): guard's `CODE_hash_merge_m` at 0x2460, shared by `prepareCode` and `ownerCode`. -/
theorem guard_merge (fit : p.Fits) :
    CodeAt p.image 0x2460 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨_,_,blocks,_,_⟩ := Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
  exact (p.lift_guard blocks).merge

theorem guard_blocks (fit : p.Fits) (node : CodeAt p.image 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1) :
    Sr.UO.Guard.Blocks p.image := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨_,_,blocks,_,_⟩ := Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
  exact (p.lift_guard blocks).blocks node

structure WalkReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x2d7c
  here : Sr.Packed.Here t 1
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  args : ∀ d < 3, Sr.UO.Guard.Grid.Walk.Input t gd.pos.nat d (gd.ch.digits 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
theorem WalkReady.env (ready : WalkReady gd o t) :
    Sr.UO.Guard.Grid.Walk.Env t gd.pos.uLog gd.pos.nat o.1 (gd.ch.digits 0) := by
  have lg := FtsSignP.uLog_mem gd.pos
  exact ⟨by omega,by omega,ready.desc,ready.args,ready.tops,ready.length⟩

open Sr.UO.Guard.Grid in
theorem walk_entry_frame (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧ MemEqOutside [(0xf90078,0xf90080)] t v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,pc,fixed,here,frame⟩ := Walk.enter_run hc out.pc
  have u := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  have keep (q : Word) (hq : q.toNat < 0xf90078) : v.getMem q = t.getMem q :=
    frame q (by simp; omega)
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,?_,rfl,fun _ _ => rfl⟩
    · intro d hd z hz
      have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
      rw [pow_succ] at lim
      refine (out.rows d hd z hz).keep ?_ (by omega)
      intro q _ hi
      apply keep
      unfold Sr.Packed.stateAddr at hi
      omega
    · intro k hk
      exact (keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (out.clear k hk)
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node} (bound : n+16 < 0xf90078) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp; omega)
  have dg := FtsSignP.dig_frame frame (by intro n h1 h2 h3; simp; omega) input.digest
  refine ⟨v,run,frame,input.keep fit ?_ dg,pc,here,built.descriptors hu hv,built.tree hu hv,?_,?_,
    out.length,node (by decide) out.guard,out.size,
    fun k hk => node (by unfold slotA; omega) (out.edges k hk)⟩
  · intro q hq
    apply frame
    simp; omega
  · intro d hd
    refine ⟨fixed,dg.pos,(keep _ ?_).trans (out.digits d hd).2,(out.digits d hd).1,?_⟩
    · interval_cases d <;> decide
    · have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat
      omega
  · intro k hk
    have lim : o.1.length ≤ 512 := by
      rw [out.length,fTips]
      rcases u with h|h|h <;> rw [h] <;> decide
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩

open Sr.UO.Guard.Grid in
theorem walk_entry (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,_,st,ready⟩ := walk_entry_frame fit hc input out
  exact ⟨v,run,st,ready⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

def pad (n : Nat) (xs : List (BitVec 32)) := xs ++ List.replicate (n - xs.length) 19

theorem pad_length {n : Nat} {xs : List (BitVec 32)} (h : xs.length ≤ n) :
    (pad n xs).length = n := by
  rw [pad,List.length_append,List.length_replicate]
  omega

def fGap (row : List (BitVec 32)) :=
  FtsSignP.controller ++ pad 149 row

variable {row tail : List (BitVec 32)}

theorem fGap_length (hr : row.length ≤ 149) :
    (fGap row).length = 235 := by
  simp only [fGap,List.length_append,FtsSignP.controller_length,
    pad_length hr]

theorem fGap_linked {im : Image} (_hr : row.length ≤ 149)
    (hc : CodeAt im 0x51d0 (fGap row)) :
    FtsSignP.At im ∧ CodeAt im 0x5328 row := by
  obtain ⟨ctrl,prep⟩ := Fold91.split_code hc
  exact ⟨ctrl,(Fold91.split_code prep).1⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000

def putRem : List (BitVec 32) := [0x00a43023,0x00b43423]

shrincs_block putRemBlock := symRun {} putRem 0x1000#64 2

def remSlot (l : Nat) := ADDR_CARRY + w (16*(l+1))

theorem putRem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat}
    (hc : CodeAt im pc putRem) (hp : s.pc = pc) (hl : l < 4)
    (ptr : s.getReg .x8 = remSlot l) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧
      t.getMem (remSlot l) = s.getReg .x10 ∧ t.getMem (remSlot l+8#64) = s.getReg .x11 ∧
      (∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have ok : accessValid (s.getReg .x8) 8 = true ∧ accessValid (s.getReg .x8+8) 8 = true := by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,symRun_reloc putRemBlock rfl hc s hp (by
    simp only [Result.obligs,putRemBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l ≠ remSlot l+8#64 := by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl

theorem rem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat} {o : LayerOut}
    (hc : CodeAt im 0x4cb8 carryCode) (hs : CodeAt im pc putRem) (hl : l < 4)
    (hp : s.pc = 0x4cb8) (ra : s.getReg .x1 &&& ~~~1#64 = pc)
    (ptr : s.getReg .x8 = remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
    (d : s.getReg .x13 = w (htCarryT l)) :
    ∃ t k c, k ≤ 514 ∧ c ≤ 514 ∧ Steps im s k c t ∧ t.pc = pc+8 ∧
      W2At t (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      t.getReg .x12 = w (auth0Strip l (o.path.getD 0 0)).2 ∧ RegsPreserved callerClob s t ∧
      ∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a := by
  obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
    carry_run hc s _ l hl hp node.1 node.2.1 node.2.2 d
  obtain ⟨t,save,pt,x,y,mem,regs⟩ := putRem_run hs (ret.1.trans ra) hl
    ((ret.2.1 .x8 (by decide)).trans ptr)
  exact ⟨t,k+2,c+2,by omega,by omega,call.trans save,pt,⟨x.trans lo,y.trans hi⟩,
    (regs _).trans bit,fun r h => (regs _).trans (ret.2.1 r h),
    fun a ha hb => (mem a ha hb).trans (ret.2.2 a (by simp))⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

open Sr.UO.Guard.Grid in
theorem WalkReady.first {im : Image} {m n : Nat} {l r : Tr}
    (ready : WalkReady gd o t) (hc : Route.At im) (hw : Walk.At im) (blocks : Sr.UO.Guard.Blocks im)
    (eq : ftsShape gd.pos.uLog = .join m n l r) :
    let u := gd.pos.uLog
    let ctx := Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    let h := Route.initial l r
    SimRun im t (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (Route.fillCost u l r h) fun v y k =>
        k.cycles + SFit.sortBelow false (ftsShape u) + 1999728 ≤ Sr.Wk.listBudget u ∧
        k.blocks ≤ (ftsShape u).lazyHard ftsWeight (u+3) ∧
        ∃ fee ≤ Route.fillCost u l r h, Route.RootResult u m n l r t h v y fee k.blocks := by
  intro u ctx h
  refine (Route.first_run (tree := htTree 0 gd.pos.nat) (lf := gd.pos.leafAt 0)
    hc hw blocks ready.env ready.pc ready.here ready.tree eq).conseq le_rfl ?_
  rintro v y k ⟨fee,le,_,bill,post⟩ _
  have cap := post.blocks
  rw [← eq] at cap
  have room := Route.room_first ready.env.lo ready.env.hi eq
  unfold ORACLE_QUERY_RISCV_CYCLES at bill
  exact ⟨by dsimp only [u]; omega,by dsimp only [u]; omega,fee,le,post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000

open Sr.UO.Guard.Grid

end ShrincsGolfCandidate.S2769.Machine.Survive.Signer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000

structure Reader (im : Image) : Prop where
  code : PartnersAt im
  hit : ∀ s : MachineState, s.pc = hitPC → Steps im s 2 2 (s.setPC 0x3318)
  hitSub : CodeAt im 0x3318 Sr.UO.Retry.hitSub
  lost : ∀ s : MachineState, s.pc = failPC → s.getReg .x3 = 0x2fc8 →
    Steps im s 2 2 (s.setPC 0x2fbc)
  more : ∀ s : MachineState, s.pc = u1P 44 → s.getReg .x3 = 0x2fc8 →
    Steps im s 1 1 (s.setPC 0x2d7c)

def parentF (gd : GoodDigest) (cr : Nat) : Up :=
  ⟨0, htTree 0 gd.pos.nat, gd.pos.leafAt 0, cr, RO_META⟩

def query (gd : GoodDigest) (o : FtsSignP.OwnerOut) (cr : Nat) :=
  let u := gd.pos.uLog
  fullUP (Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape u) (u+3)

abbrev Answer := Option ((VT × VT) × BitVec 256)
def chosen (a b : PSt) (x y : Nat) (ans : BitVec 256) : Answer :=
  if a.twins || b.twins then none else some ((a.pick x,b.pick y),ans)

structure Candidate (u : Nat) (s : MachineState) (a b : PSt) (x y : Nat) : Prop where
  pc : s.pc = 0x38cc
  sp : s.getReg .x2 = 0xf90000
  desc : Descriptors u s
  rows : ∃ m n l r, ftsShape u = .join m n l r ∧
    Route.StateAt u s l 2 a ∧ Route.StateAt u s r 3 b ∧
    Even l a ∧ Even r b ∧ Indexed a ∧ Indexed b
  left : x < a.es.length
  right : y < b.es.length
  xl : s.getReg .x24 = w (x+1)
  xr : s.getReg .x25 = w (y+1)

def searchWrites : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x49b8),(0x40000,0x50000),
   (0x700000,0xb40000),(0xf80000,0xfa0000)]

def SearchSpec (im : Image) : Prop :=
  Reader im → Walk.At im → Route.At im → Guard.Blocks im →
  ∀ {gd o s cr}, WalkReady gd o s → cr < htCarryT 0 → OfferFix (parentF gd cr) s →
    ub s 112 = w (mTop 4) → ub s 120 = w SKIP_K →
    SimRun im s (query gd o cr) 300000000 fun t z c =>
      c.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000 ∧
      MemEqOutside searchWrites s t ∧
      ((t.pc = 0x3000 ∧ z = none) ∨ ∃ a b x y ans,
        Candidate gd.pos.uLog t a b x y ∧ z = chosen a b x y ans ∧
        WDigs t ((decodeHWotsTarget 0 cr ans).getD []) (htL 0))

def twinWrites : List (Nat × Nat) :=
  [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]

def TwinsSpec (im : Image) : Prop :=
  CodeAt im 0x3500 CODE_sort →
  ∀ {u s a b x y}, 4 ≤ u → u ≤ 6 → Candidate u s a b x y →
    ∃ t k c, k ≤ c ∧ c ≤ SFit.sortBelow false (ftsShape u) + 20000000 ∧
      Steps im s k c t ∧ MemEqOutside twinWrites s t ∧
      if a.twins || b.twins then t.pc = 0x3000 else
        t.pc = 0x2f58 ∧ VTAt t 0x60000 (a.pick x) 2 ∧ VTAt t 0x60000 (b.pick y) 3 ∧
        MidAt t (a.pick x) (u+2) 2 ∧ MidAt t (b.pick y) (u+2) 3

def ReadSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : GoodDigest} {q : VT × VT} {g es ds},
    s.pc = 0x2f58 → DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    SimRun im s (askFts gd (some (openFts gd q g es,ds))) 1000 fun t y c =>
      c.cycles ≤ 1000 ∧ t.pc = 0x1c48 ∧ y = some (openFts gd q g es,ds) ∧
      MemEqOutside [(0x1000,0x1060),(0x4900,0x49b8)] s t

def fWrites : List (Nat × Nat) :=
  [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]

def FOpenSpec (im : Image) : Prop :=
  CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop →
  ∀ {s : MachineState} {gd : GoodDigest} {q : VT × VT} {g es},
    s.pc = 0x1c48 → DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    NodeAt s (w (slotA 0)) g → (∀ i < 43, NodeAt s (w (slotA (4+i))) (es.getD i 0)) →
    ∃ t k c, k ≤ 100000 ∧ c ≤ 100000 ∧ Steps im s k c t ∧ t.pc = 0x3140 ∧
      MemEqOutside fWrites s t ∧ FtsInMem t gd (openFts gd q g es)

def topLayer (p : HTPos) (top : Scheme.Top) (ds : List Nat) : LayerOut :=
  let lf := p.leafAt 3
  let path := authPath 3 lf top.pair
  ⟨0,path.2,(List.range (htL 3)).map fun c =>
    Sparse.read (top.cache.getD lf []) c (htWidth 3 c - 1 - ds.getD c 0),path.1,(0,0)⟩

def layers (p : HTPos) (top : Scheme.Top) (w2 w1 w0 : Selected)
    (a2 a1 a0 : Active) (ds : List Nat) (l : Nat) : LayerOut :=
  let o3 := topLayer p top w2.word
  [openLayer p 0 w0 a0 ds,openLayer p 1 w1 a1 w0.word,openLayer p 2 w2 a2 w1.word,o3].getD l o3

structure PathMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + w (8*l)) = w o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
  path : ∀ j < pathLen l (p.leafAt l) - 1,
    NodeAt s (w (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)

def pathWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070,0x1090),(0x10a0,0x10e0),(0x1a20,0x1a40),(mnodeA p.uLog,mnodeA 37),
    (0x40000,0x50000),(0xf80000,0xfa0000)]

def PathsSpec (im : Image) : Prop :=
  CodeAt im 0x4cb8 carryCode → CodeAt im 0x1cc0 [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32] →
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x3140 →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x20f8 ∧
      MemEqOutside (pathWrites gd.pos) s t ∧
      ∀ l < 4, PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)

def chainWrites := [(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]

def ChainsSpec (im : Image) : Prop :=
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x20f8 →
    WDigs s ds (htL 0) → WotsOK 0 ds →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x3ff4 ∧
      MemEqOutside chainWrites s t ∧
      ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((layers gd.pos top w2 w1 w0 a2 a1 a0 ds l).chains.getD b 0)

def OwnerOK (o : FtsSignP.OwnerOut) :=
  InStep1 o.2.1 ∧ ∀ z ∈ o.2.2, InChain z

def OwnerRange : Prop :=
  ∀ seed gd, PathInv OwnerOK (ftsRoundsM seed gd ROUNDS [])

structure Limits (gd : GoodDigest) (f : FtsOut) (os : Nat → LayerOut) : Prop where
  guard : InStep1 f.guard
  edges : f.edges.length = 46 ∧ ∀ x ∈ f.edges, InChain x
  path : f.path.length = gd.pos.uLog ∧ ∀ x ∈ f.path, InMerkle x
  nonce : f.nonce < mNonce 4
  lengths : ∀ l < 4, (os l).path.length = pathLen l (gd.pos.leafAt l)
  values : ∀ l < 4, ∀ x ∈ (os l).path, InMerkle x
  chains : ∀ l < 4, Range.Opened l (os l)
  ctr : ∀ l < 4, (os l).ctr = 0
  nonces : ∀ l < 4, (os l).nonce < mNonce l

def OpeningBounds : Prop :=
  ∀ {gd : GoodDigest} {o : FtsSignP.OwnerOut} {q : VT × VT} {top : Scheme.Top}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} (ds : List Nat),
    OwnerOK o → o.2.2.length = 43 → Guard.FitsPair (gd.pos.uLog+2) (ftsShape gd.pos.uLog) q →
    CacheRange top.cache → FitPair (htShape 3) top.pair →
    FitPair (htShape 2) w2.pair → FitPair (htShape 1) w1.pair → FitPair (htShape 0) w0.pair →
    Range.Valid a2 → Range.Valid a1 → Range.Valid a0 →
    Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)

def FieldsSpec : Prop :=
  ∀ {gd f os r} {s : MachineState}, Limits gd f os → r.toNat < SALT_P →
    FtsInMem s gd f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 →
    s.getMem (ADDR_R97+8) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 →
    Encodable (mkSig r gd.pos f os) ∧ (∀ x ∈ sentNodes f os, InMerkle x) ∧
    PackMem s (mkSig r gd.pos f os) (sentNodes f os)

def HeaderSpec (im : Image) : Prop :=
  FieldsSpec → PackSpec im 0x19f8 → CodeAt im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub → CodeAt im 0x4e38 Loop.Row.scanRankCode →
  ∀ {s : MachineState} {gd f os x fuel i j}, s.pc = 0x3ff4 → Survive.RodataAt s → RouteTabAt s →
    Resume.Spill s x fuel i j gd.pos → DigMem s gd → Limits gd f os →
    FtsInMem s gd f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧
      Loop.Done im t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f os)))

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {s t : MachineState} {gd : GoodDigest} {o : FtsSignP.OwnerOut} {cr : Nat}

theorem reader (fit : p.Fits) : Reader p.image := by
  have h := (p.link fit).lower.search.retry
  refine ⟨h.offers,fun s pc => Sr.UO.Retry.win_exit h pc,p.hitSub_at fit,?_,?_⟩
  · intro s pc ret
    have run := Sr.UO.Retry.miss_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    exact Sr.UO.Retry.return3 h.again 0xdb4 rfl pc (by rw [ret]; rfl)

theorem sort_site (fit : p.Fits) : CodeAt p.image 0x3500 CODE_sort :=
  (p.link fit).lower.search.sort

def postSearch (gd : GoodDigest) (cr : Nat) (s t : MachineState) (y : Answer) (c : ExecCost) :=
  c.cycles ≤ 320000000 ∧ MemEqOutside (searchWrites ++ twinWrites) s t ∧
  match y with
  | none => t.pc = 0x3000
  | some (q,a) => t.pc = 0x2f58 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧
      WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0) ∧
      WotsOK 0 ((decodeHWotsTarget 0 cr a).getD [])

theorem twin_digits {ds : List Nat} (f : MemEqOutside twinWrites s t)
    (h : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro i hi
  change i < 21 at hi
  refine (f _ ?_).trans (h i hi)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [twinWrites]
  omega

theorem msUF (fit : p.Fits) (node : CodeAt p.image 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (query gd o cr) 365000000 (postSearch gd cr s) := by
  have blocks := guard_blocks fit node
  have trial := search (reader fit) walk route blocks ready hcr fix top skip
  refine SimRun.then_steps_var (M := 65000000) (trial.inv (Out.all _)) ?_
  rintro t y cost ⟨⟨bill,frame,h⟩,out⟩ _
  rcases h with ⟨pc,rfl⟩ | ⟨a,b,x,y,ans,cand,rfl,digits⟩
  · exact ⟨0,0,t,by decide,Steps.refl _,by simp [ExecCost.add]; omega,
      fun z hz => frame z (fun r hr => hz r (List.mem_append_left _ hr)),pc⟩
  obtain ⟨u,n,c,bn,bc,st,frame',h⟩ := twins (sort_site fit) ready.env.lo ready.env.hi cand
  obtain ⟨_,_,_,_,eq,_⟩ := cand.rows
  have room := Route.room_first ready.env.lo ready.env.hi eq
  have limit : Wk.listBudget gd.pos.uLog ≤ 44415636 := by
    unfold Wk.listBudget
    rw [if_neg (Nat.not_lt.mpr ready.env.lo)]
    split_ifs <;> decide
  refine ⟨n,c,u,by omega,st,by simp only [ExecCost.add]; omega,?_,?_⟩
  · intro z hz
    exact (frame' z (fun r hr => hz r (List.mem_append_right _ hr))).trans
      (frame z (fun r hr => hz r (List.mem_append_left _ hr)))
  · unfold chosen at *
    split at h
    · rename_i hbad
      rw [if_pos hbad]
      exact h
    · rename_i hok
      rw [if_neg hok] at out ⊢
      have pair := out _ (Guard.full_fts gd.pos.nat gd.pos.uLog (htTree 0 gd.pos.nat)
        (gd.pos.leafAt 0) cr o.1 (gd.ch.digits 0)) _ _ rfl
      have acc := out _ (Store.full_acc _ _ _ _) _ _ rfl
      refine ⟨h.1,⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩,twin_digits frame' digits,
        Store.acc_word (by decide : 0 < 4) acc⟩
      rw [eq]
      rw [eq] at pair
      exact pair

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : FtsSignP.OwnerOut}

def againWrites : List (Nat × Nat) := [(0x1000,0x1060),(0x4900,0x49b8)]

theorem move_tree (frame : MemEqOutside againWrites s t) {k : Nat} {tr : Tr} {v : VT}
    (fit : FFit k tr v) (i : Nat) (size : (i+1)*2^k ≤ 1024)
    (tree : VTAt s 0x60000 v i) (mid : MidAt s v k i) :
    VTAt t 0x60000 v i ∧ MidAt t v k i := by
  have sm : i < 1024 := by
    have := Nat.le_mul_of_pos_right (i+1) (show 0 < 2^k from pow_pos (by decide) _)
    omega
  have node {z} (h : NodeAt s (0x60000 + w (32*i)) z) :
      NodeAt t (0x60000 + w (32*i)) z := by
    change NodeAt _ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i)) _ at h ⊢
    rw [bv_ofNat_add] at h ⊢
    exact FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega) h
  have cp {z} : NodeAt s (w (0x70000 + 32*i)) z → NodeAt t (w (0x70000 + 32*i)) z :=
    FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega)
  cases v with
  | low a b m =>
    rw [VTAt] at tree ⊢
    exact ⟨⟨node tree.1,(frame _ (by
      change ∀ r ∈ againWrites, (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat < r.1 ∨
        r.2 ≤ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [againWrites]; omega)).trans tree.2⟩,cp mid⟩
  | up a l r m =>
    cases k with
    | zero => cases tr <;> simp [FFit] at fit
    | succ k =>
      cases tr with
      | tip => simp [FFit] at fit
      | join _ _ tl tr =>
        rw [FFit] at fit
        rw [VTAt] at tree ⊢
        rw [MidAt] at mid ⊢
        rw [pow_succ,← Nat.mul_assoc] at size
        have left := move_tree frame fit.2.1 (2*i) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1 ≤ (i+1)*2)).trans size) tree.2.1 mid.2.1
        have right := move_tree frame fit.2.2 (2*i+1) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1+1 ≤ (i+1)*2)).trans size) tree.2.2 mid.2.2
        exact ⟨⟨node tree.1,left.1,right.1⟩,fun h => cp (mid.1 h),left.2,right.2⟩
termination_by v

theorem move_pair {q : VT × VT} (frame : MemEqOutside againWrites s t)
    (pair : PairFAt s 0x60000 gd.pos.uLog q) : PairFAt t 0x60000 gd.pos.uLog q := by
  have lg := FtsSignP.uLog_mem gd.pos
  have lim : 2^(gd.pos.uLog+2) ≤ 256 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show gd.pos.uLog+2 ≤ 8 by omega)
  suffices h : VTAt t 0x60000 q.1 2 ∧ VTAt t 0x60000 q.2 3 ∧ MidAt t q.1 (gd.pos.uLog+2) 2 ∧ MidAt t q.2 (gd.pos.uLog+2) 3 from ⟨pair.fit,h.1,h.2.1,h.2.2⟩
  have fit := pair.fit
  cases eq : ftsShape gd.pos.uLog with
  | tip => rw [eq] at fit; exact False.elim fit
  | join m n l r =>
    rw [eq] at fit
    have a := move_tree frame fit.1 2 (by omega) pair.left pair.mids.1
    have b := move_tree frame fit.2 3 (by omega) pair.right pair.mids.2
    exact ⟨a.1,b.1,a.2,b.2⟩

theorem layers_keep {os : Nat → LayerOut} (frame : MemEqOutside chainWrites s t)
    (path : ∀ l < 4, PathMem s gd.pos l (os l))
    (chain : ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((os l).chains.getD b 0)) :
    ∀ l < 4, LayerInMem t gd.pos l (os l) := by
  intro l hl
  obtain ⟨ctr,nonce,rem,auth⟩ := path l hl
  refine ⟨(frame _ ?_).trans ctr,(frame _ ?_).trans nonce,
    ⟨(frame _ ?_).trans rem.1,(frame _ ?_).trans rem.2⟩,chain l hl,?_⟩
  all_goals try interval_cases l <;> decide
  intro k hk
  have lg := FtsSignP.uLog_mem gd.pos
  have bound : laySlot gd.pos l + k < 64 := by
    interval_cases l <;> simp [laySlot,layLen,pathLen,htHeight] at hk ⊢ <;> omega
  apply FtsSignP.node_frame frame _ _ (auth k hk)
  · unfold mnodeA; omega
  · simp [chainWrites,slotA,mnodeA]; omega

theorem fts_keep {f : FtsOut} (frame : MemEqOutside (pathWrites gd.pos ++ chainWrites) s t)
    (mem : FtsInMem s gd f) : FtsInMem t gd f := by
  have lg := FtsSignP.uLog_mem gd.pos
  have move {n z} (lo : 0x2000 ≤ n) (hi : n+16 < slotA 47 ∨
      mnodeA 0 ≤ n ∧ n+16 < mnodeA gd.pos.uLog) :
      NodeAt s (w n) z → NodeAt t (w n) z := by
    unfold mnodeA slotA at *
    exact FtsSignP.node_frame frame (by omega) (by simp [pathWrites,chainWrites,mnodeA,slotA]; omega)
  refine ⟨move (by decide) (by left; decide) mem.guard,?_,?_,(frame _ ?_).trans mem.nonce⟩
  · intro k hk
    exact move (by unfold slotA; omega) (by left; unfold slotA; omega) (mem.edges k hk)
  · intro k hk
    exact move (by unfold mnodeA; omega) (by right; unfold mnodeA; omega) (mem.path k hk)
  · simp [pathWrites,chainWrites,mnodeA,slotA,ADDR_SMALL_DIGS]
    omega

theorem across {r r' : List (Nat × Nat)} {u : MachineState}
    (a : MemEqOutside r s t) (b : MemEqOutside r' t u) : MemEqOutside (r ++ r') s u :=
  fun z hz => (b z (fun _ hr => hz _ (List.mem_append_right _ hr))).trans
    (a z (fun _ hr => hz _ (List.mem_append_left _ hr)))

def retryCode : List (BitVec 32) := [0x00fa0137,0x6980106f]
shrincs_block retryBlock := symRun {} retryCode 0x3000#64 2

theorem retry_run (fit : p.Fits) (hc : CodeAt p.image 0x3000 retryCode)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc = 0x3000) :
    ∃ t, Steps p.image s 2 2 t ∧ t.pc = Resume.exitPC 0x4334 0 ∧ t.getReg .x2 = 0xfa0000 ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
  ⟨_,symRun_sound retryBlock hc s pc trivial,rfl,rfl,
    input.keep fit (fun _ _ => rfl) (Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩

theorem opening (limits : OpeningBounds)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (range : CacheRange top.cache) (ok : OwnerOK o) (len : o.2.2.length = 43)
    {q : VT × VT} (pair : PairFAt t 0x60000 gd.pos.uLog q) (ds : List Nat) :
    Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds) := by
  obtain ⟨_,_,_,h2⟩ := input.two.record
  obtain ⟨_,_,_,h1⟩ := input.one.record
  obtain ⟨_,_,_,h0⟩ := input.zero.record
  refine limits ds ok len ?_ range input.saved.heap.fit h2.pair.fit h1.pair.fit h0.pair.fit
    input.two.valid input.one.valid input.zero.valid
  have fit := pair.fit
  unfold Guard.FitsPair
  cases eq : ftsShape gd.pos.uLog <;> rw [eq] at fit <;> exact fit

structure Closing (im : Image) : Prop where
  read : ReadSpec im
  fts : FOpenSpec im
  paths : PathsSpec im
  chains : ChainsSpec im
  header : HeaderSpec im
  carry : CodeAt im 0x4cb8 carryCode
  sib : CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop
  stub2330 : CodeAt im 0x1cc0 [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32]
  pack : PackSpec im 0x19f8
  stub : CodeAt im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub
  scanRank : CodeAt im 0x4e38 Loop.Row.scanRankCode
  bounds : OpeningBounds
  fields : FieldsSpec

theorem digits_keep {rs : List (Nat × Nat)} {ds : List Nat} (frame : MemEqOutside rs s t)
    (free : ∀ a, 0x1260 ≤ a → a < 0x1310 → ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a)
    (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro l hl
  change l < 21 at hl
  refine (frame _ ?_).trans (dig l hl)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
  exact free _ (by omega) (by omega)

theorem close_run (fit : p.Fits) (hc : Closing p.image) {q : VT × VT} {ds : List Nat}
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (pc : s.pc = 0x1c48) (pair : PairFAt s 0x60000 gd.pos.uLog q)
    (guard : NodeAt s (w (slotA 0)) o.2.1)
    (edges : ∀ i < 43, NodeAt s (w (slotA (4+i))) (o.2.2.getD i 0))
    (lim : Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
    (wd : WDigs s ds (htL 0)) (ok : WotsOK 0 ds) :
    ∃ t k b, k ≤ 3100000 ∧ b ≤ 3100000 ∧ Steps p.image s k b t ∧
      Loop.Done p.image t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
        (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))) := by
  obtain ⟨v,n₀,b₀,hn₀,hb₀,s₀,pc₀,f₀,mem⟩ :=
    hc.fts hc.sib pc input.digest pair guard edges
  have iv := input.keep fit (t := v) (by
    intro z hz; apply f₀; simp [fWrites,slotA,mnodeA]; omega)
    (FtsSignP.dig_frame f₀ (by intro a ha hb hd; simp [fWrites,slotA,mnodeA]; omega) input.digest)
  obtain ⟨u,n₁,b₁,hn₁,hb₁,s₁,pc₁,f₁,path⟩ := hc.paths hc.carry hc.stub2330 ds iv pc₀
  have lg := FtsSignP.uLog_mem gd.pos
  have iu := iv.keep fit (t := u) (by
    intro z hz; apply f₁; simp [pathWrites,mnodeA]; omega)
    (FtsSignP.dig_frame f₁ (by intro a ha hb hd; simp [pathWrites,mnodeA]; omega) iv.digest)
  have dig := digits_keep (across f₀ f₁)
    (by intro a ha hb; simp [fWrites,pathWrites,mnodeA,slotA]; omega) wd
  obtain ⟨z,n₂,b₂,hn₂,hb₂,s₂,pc₂,f₂,chain⟩ := hc.chains iu pc₁ dig ok
  have iz := iu.keep fit (t := z) (by
    intro r hr; apply f₂; simp [chainWrites,slotA]; omega)
    (FtsSignP.dig_frame f₂ (by intro a ha hb hd; simp [chainWrites,slotA]; omega) iu.digest)
  obtain ⟨t,n₃,b₃,hn₃,hb₃,s₃,done⟩ := hc.header hc.fields hc.pack hc.stub hc.scanRank pc₂
    (p.data_at fit iz.saved.inp.1).2.1 iz.saved.inp.2.2.2 iz.saved.spill iz.digest lim
    (fts_keep (across f₁ f₂) mem) (layers_keep f₂ path chain)
  exact ⟨t,_,_,by omega,by omega,((s₀.trans s₁).trans s₂).trans s₃,done⟩

def carry0 (gd : GoodDigest) (w0 : Selected) :=
  (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

theorem after_run (fit : p.Fits) (node : CodeAt p.image 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (retry : CodeAt p.image 0x3000 retryCode) (hc : Closing p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (ready : WalkReady gd o s)
    (fix : OfferFix (parentF gd (carry0 gd w0)) s)
    (count : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368101000
      (post p gd sk msg top x fuel i j 323101000) := by
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have run := msUF fit node walk route search twins ready bound fix count skip
  rw [after]
  refine FtsSignP.passBind run (m₂ := 3101000) ?_ le_rfl
  rintro t y cost ⟨bill,frame,h⟩
  have it := input.keep fit (t := t) (by
    intro z hz; apply frame; simp [searchWrites,twinWrites]; omega)
    (FtsSignP.dig_frame frame (by intro a ha hb hd; simp [searchWrites,twinWrites]; omega) input.digest)
  cases y with
  | none =>
    obtain ⟨v,st,pc,_,iv⟩ := retry_run fit retry it h
    simp only [Option.map_none,askFts,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,0,by decide,c,rfl,pc,iv.saved,iv.pending⟩
  | some val =>
    obtain ⟨q,a⟩ := val
    let ds := (decodeHWotsTarget 0 (carry0 gd w0) a).getD []
    change t.pc = 0x2f58 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧ WDigs t ds (htL 0) ∧ WotsOK 0 ds at h
    obtain ⟨pc,pair,wd,valid⟩ := h
    have lim := opening hc.bounds input range ok ready.size pair ds
    have read := hc.read (g := o.2.1) (es := o.2.2) (ds := ds) pc it.digest pair
    refine FtsSignP.passBind read (m₂ := 3100000) ?_ le_rfl
    rintro u z b ⟨price,site,rfl,mem⟩
    change MemEqOutside againWrites t u at mem
    have iu := it.keep fit (t := u) (by intro z hz; apply mem; simp [againWrites]; omega)
      (FtsSignP.dig_frame mem (by intro a ha hb hd; simp [againWrites]; omega) it.digest)
    have node {n a} (lo : 0x2000 ≤ n) (hi : n+16 < 0x3000) :
        NodeAt s (w n) a → NodeAt u (w n) a :=
      FtsSignP.node_frame (across frame mem) (by omega)
        (by simp [searchWrites,twinWrites,againWrites]; omega)
    obtain ⟨v,k,r,steps,cycles,st,done⟩ := close_run fit hc iu site (move_pair mem pair)
      (node (by decide) (by decide) ready.guard)
      (fun l hl => node (by unfold slotA; omega) (by unfold slotA; omega) (ready.edges l hl))
      lim (digits_keep mem (by intro n hn hm; simp [againWrites]; omega) wd) valid
    simp only [signTopM,Sparse.openM,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq steps ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,done⟩

def args : List (BitVec 32) := Loop.Row.ftsArgs
def init : List (BitVec 32) := Loop.Row.ftsInit
def setup := Loop.Row.ftsSetup
def back : List (BitVec 32) := [0x0200106f#32]

shrincs_block argsBlock := symRun {} args 0x4c58#64 12
shrincs_block backBlock := symRun {} back 0x2874#64 1

structure Packet (s : MachineState) (gd : GoodDigest) (win : Selected) : Prop where
  fix : OfferFix (parentF gd (carry0 gd win)) s
  count : ub s 112 = w (mTop 4)
  skip : ub s 120 = w SKIP_K

theorem setup_run (fit : p.Fits) (hc : CodeAt p.image 0x4c58 setup)
    (pc : s.pc = 0x4c58) (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    ∃ t, Steps p.image s 26 26 t ∧ t.pc = 0x27dc ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Packet t gd w0 := by
  obtain ⟨front,tail⟩ := Fold91.split_code hc
  change CodeAt p.image 0x4c88 Loop.Row.ftsInit at tail
  have ro := (p.data_at fit input.saved.inp.1).2.1
  have pos : s.getMem 0x10e0 = w gd.pos.nat := input.digest.pos
  have leaf : s.getMem 0x10e8 = w (gd.pos.leafAt 0) := input.digest.leaf 0 (by decide)
  have bound : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hdr : (s.getMem 0x10e8 <<< 12) + w 4 = w (4 + gd.pos.leafAt 0*2^12) := by
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree : s.getMem 0x10e0 >>> 9 = w (htTree 0 gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have first := symRun_sound argsBlock front s pc (by simp only [Result.obligs,argsBlock.res,Oblig.all])
  let v := argsBlock.res.toState s
  have hCall : CodeAt p.image 0x4c88 [0xf58fc0ef#32] := by
    have r := CodeAt.sub tail 0 1 (by decide)
    rwa [show (Loop.Row.ftsInit.drop 0).take 1 = [0xf58fc0ef#32] by decide] at r
  have hJmp : CodeAt p.image 0x4c8c [0xb51fd06f#32] := by
    have r := CodeAt.sub tail 1 1 (by decide)
    rwa [show (Loop.Row.ftsInit.drop 1).take 1 = [0xb51fd06f#32] by decide] at r
  have sJal := Steps.of_jal_ra ((CodeAt.fetch_at hCall 0 0xf58fc0ef#32 rfl v rfl).trans
    (show decodeInstruction 0xf58fc0ef#32 = some (.base (.JAL .x1 0x1fc758)) from rfl))
  let v1 := (v.setReg .x1 0x4c8c#64).setPC 0x13e0#64
  have hv1 : Steps p.image v 1 1 v1 := by
    simpa only [show v.pc = 0x4c88#64 from rfl,
      show (0x4c88#64 : Word) + 4#64 = 0x4c8c#64 from rfl,
      show (0x4c88#64 : Word) + signExtend21 0x1fc758 = 0x13e0#64 from rfl] using sJal
  have hv1r : RegsPreserved [.x1] v v1 := fun r hr => by
    have hne : r ≠ .x1 := fun e => hr (by simp [e])
    exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hne.symm)
  have par : Sr.UO.Retry.Lower.Parent v1 (parentF gd (carry0 gd w0)) :=
    ⟨(hv1r .x10 (by decide)).trans hdr, (hv1r .x11 (by decide)).trans tree,
     (hv1r .x28 (by decide)).trans input.carry, (hv1r .x29 (by decide)).trans rfl, rfl, ro⟩
  obtain ⟨u0,runSub,pu0,ru0,mSub,fixSub,cntSub,skpSub⟩ :=
    Sr.UO.Retry.Lower.ubStoreSub_run p.ubStoreSub_at rfl par
      ((hv1r .x30 (by decide)).trans (show v.getReg .x30 = w (mTop 4) from rfl))
  have pu0' : u0.pc = 0x4c8c#64 := by
    rw [pu0]
    have h1 : v1.getReg .x1 = 0x4c8c#64 :=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
    rw [h1]; decide
  have sJmp := Sr.UO.Retry.jump hJmp 0x1fdb50 rfl pu0'
  rw [show (0x4c8c : Word) + signExtend21 0x1fdb50 = 0x27dc#64 from rfl] at sJmp
  let u := u0.setPC 0x27dc#64
  refine ⟨u,((first.trans hv1).trans runSub).trans sJmp,rfl,
    (ru0 .x2 (by decide)).trans (hv1r .x2 (by decide)),mSub,
    fixSub.placed (fun _ _ => rfl),cntSub,skpSub⟩

theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k, k ≤ 120 → ub t k = ub s k)
    (ro : Survive.RodataAt t) : Packet t gd w0 :=
  ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
    (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
    (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
    pack.fix.addr,ro⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩

theorem enter_run (fit : p.Fits) (prep : CodeAt p.image 0x4c58 setup)
    (grid : CodeAt p.image 0x27dc Sr.UO.Guard.Grid.code) (jump : CodeAt p.image 0x2874 back)
    (walk : Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    ∃ z n, n ≤ 161028 ∧ Steps p.image t n n z ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 z ∧ WalkReady gd o z ∧ Packet z gd w0 := by
  have lg := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  obtain ⟨_,_,dg,_⟩ := search_inputs fit input out
  obtain ⟨a,init,site,sp,mem,packet⟩ := setup_run fit prep out.pos input
  have ia := input.keep fit (t := a) (by intro q hq; apply mem; simp [UB]; omega)
    (FtsSignP.dig_frame mem (by intro n h1 h2 h3; simp [UB]; omega) input.digest)
  obtain ⟨u,run,pc,b⟩ := Sr.UO.Guard.Grid.run grid (p.descFillSub_at fit) site hu hv ia.digest.uLog
    (f_loaded fit ia.saved.inp.1 lg)
  have last := symRun_sound backBlock jump u pc trivial
  let v := backBlock.res.toState u
  have frame : MemEqOutside ([(UB,UB+128)] ++ writes) t v := across mem b.frame
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,b.clear,rfl,fun _ _ => rfl⟩
    intro d hd z hz
    have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
    rw [pow_succ] at lim
    exact (b.rows d hd z hz).keep (fun _ _ _ => rfl) (by omega)
  have node {n : Nat} {y : Node}
      (bound : n+16 < 0x4900 ∨ 0x50000 ≤ n ∧ n+16 < 0x9e0000) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp [writes,UB]; omega)
  have iv := input.keep fit (t := v) (by intro q hq; apply frame; simp [writes,UB]; omega)
    (FtsSignP.dig_frame frame (by intro n h1 h2 h3; simp [writes,UB]; omega) input.digest)
  have ready : SearchReady gd o v := by
    refine ⟨rfl,b.sp.trans (sp.trans out.stack),built.descriptors hu hv,built.tree hu hv,?_,?_,
      out.length,node (by decide) out.guard,out.size,fun k hk =>
        node (by unfold slotA; omega) (out.edges k hk),built.rows,built.clear⟩
    · intro d hd
      refine ⟨(dg d hd).1,(frame _ ?_).trans (dg d hd).2⟩
      interval_cases d <;> simp [writes,w,UB]
    · intro k hk
      have le := (Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
      change 0xc0000 + 64*(8*gd.pos.U) ≤ 0xc8000 at le
      have := out.length
      exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
  obtain ⟨z,go,frame',iz,hz⟩ := walk_entry_frame fit walk iv ready
  have price := charge_le hu hv
  refine ⟨z,26 + Sr.UO.Guard.Grid.charge gd.pos.uLog + 1 + 10,by omega,((init.trans run).trans last).trans go,
    iz,hz,packet.keep ?_ (p.data_at fit iz.saved.inp.1).2.1⟩
  intro k hk
  have fresh : MemEqOutside writes a v := b.frame
  apply across fresh frame'
  rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
  simp [writes,UB]; omega

structure Sites (im : Image) : Prop where
  prep : CodeAt im 0x4c58 setup
  grid : CodeAt im 0x27dc Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x2874 back
  walk : Walk.At im
  route : Route.At im
  search : SearchSpec im
  twins : TwinsSpec im
  retry : CodeAt im 0x3000 retryCode
  close : Closing im
  owner : OwnerRange
  /-- Yukon P2 / NODE-IN-HOLE (ours): `CODE_hout_node_c1` relocated to `0x3924` inside `Starts`. -/
  node : CodeAt im 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1

open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)

theorem run_sites (fit : p.Fits) (sites : Sites p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : FtsSignP.Ready s t gd o) :
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838615
      (post p gd sk msg top x fuel i j 346399204) := by
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ :=
    enter_run fit sites.prep sites.grid sites.jump sites.walk input out
  have done := after_run fit sites.node sites.walk sites.route sites.search sites.twins sites.retry sites.close
    range ok iz ready packet.fix packet.count packet.skip
  have enough : n + 368101000 ≤ 457838615 := (Nat.add_le_add_right hn 368101000).trans (by decide)
  refine (SimRun.steps_then st done).conseq enough ?_
  rintro u y b ⟨bill,⟨le,result⟩,_,rfl⟩ _
  exact ⟨(Nat.add_le_add hn le).trans (by decide),result⟩

attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM ftsRoundsM ftsMergeRowM last
theorem suffix_run (fit : p.Fits) (hc : FtsSignP.At p.image)
    (hO : FtsSignP.OwnerRun p.image) (hP : FtsSignP.RowRun p.image)
    (sites : Sites p.image) : Suffix p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run hc hO hP input.pc (p.data_at fit inp.1).2.1 input.digest sd
  rw [last_eq]
  refine FtsSignP.passBind (call.inv (sites.owner (skSeedOf sk) gd)) (m₂ := 457838615) ?_ (by decide)
  rintro t o k ⟨⟨out,_,cy⟩,ok⟩
  refine (run_sites fit sites range ok (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩

/-- Yukon T1 + P6a: the twins check's last three words at `0x3888` (`twinsEnd[2]` jumps to `0x4354 = twinsDesc + 4`). -/
def twinsEnd : List (BitVec 32) := [0x006a3c23#32, 0x08080863#32, 0x2c50006f#32]

/-- Yukon P2a / S4a + P6a: two far-branch trampolines at `0x391c..0x3924` (`j 0x3644` for `twinsUp`, `j 0x3620` for `twinsSetup`). -/
def twinsTr : List (BitVec 32) := [0xd29ff06f#32, 0xd01ff06f#32]

/-- Yukon R-w2+: `twinsHoleB` (`wbWords`' 7 words, `0x2914`) and `twinsHoleC` (`unrankCode`'s 4 pad words, `0x1ec0`). -/
def twinsHoleB : List (BitVec 32) := [0x00131e13#32, 0x006e0e33#32, 0x003e1e13#32, 0x015e0e33#32, 0x010e6783#32,
  0x0107d813#32, 0xd94ff06f#32]
def twinsHoleC : List (BitVec 32) := [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32]

/-- Yukon Z1 + P5f + P6a (ours): 3-word `twinsTest` in `Row.body` hole1 (`0x4d68..0x4d74`). -/
def twinsTest : List (BitVec 32) := Loop.Row.twinsTest

structure Blocks where
  search : List (BitVec 32)
  twins : List (BitVec 32)
  reread : List (BitVec 32)
  fOpen : List (BitVec 32)
  paths : List (BitVec 32)
  chains : List (BitVec 32)
  header : List (BitVec 32)
  hs : search.length ≤ 17
  ht : twins.length ≤ 20
  hr : reread.length ≤ 25
  hf : fOpen.length ≤ 46
  hp : paths.length ≤ 16
  hc : chains.length ≤ 92
  hh : header.length ≤ 62
  hstub2330 : (fOpen.drop 30).take 4 = [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32]
  hprepH2 : (fOpen.drop 34).take 11 = FtsSignP.prepH2
  /-- Yukon S-Lb: the words cashed at 0x2b40 are the walk from word 14, the route head and reread, and
  `searchHead`. -/
  hcash : Survive.Link.cashWords =
    Walk.moveCode ++ ((Route.code.take 119 ++ Survive.Signer.pad 25 reread) ++
      (Survive.Signer.pad 17 search ++ Survive.Signer.pad 2 retryCode))

namespace Blocks
open Survive.Signer (pad pad_length)
variable (b : Blocks)

/-- Yukon P2 / NODE-IN-HOLE (ours): `twinsEnd` (3w), `Walk.stayCode` (14w), `pad 20 b.twins` (20w),
`twinsTr` (2w) and `CODE_hout_node_c1` (12w at `0x3924..0x3954`) fill all 51 words of `Starts`' moved slot. -/
def moved := twinsEnd ++ (Walk.stayCode ++ (pad 20 b.twins ++ (twinsTr ++ CODE_hout_node_c1)))

theorem moved_length : b.moved.length = 51 := by
  simp only [moved,List.length_append,Walk.stay_length,pad_length b.ht,
    show twinsEnd.length = 3 from rfl,show twinsTr.length = 2 from rfl,
    show CODE_hout_node_c1.length = 12 from rfl]

theorem moved_fits : b.moved.length ≤ 51 := by rw [b.moved_length]

def body := b.twins

def route := Route.code.take 119 ++ pad 25 b.reread

def gap (_ : Blocks) := Signer.fGap FtsSignP.prepareCode

def tail0 : List (BitVec 32) := b.paths.take 0
def tail : List (BitVec 32) := b.tail0
/-- Yukon R-g3: the 52-word batch slot at 0x1c48 holds `fOpen` (46 words) and then the paths words 61..65 and
their jump (`hlpPathHead`, at 0x1d00). -/
def parts := Signer.parts b.gap b.tail (pad 46 b.fOpen ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) b.moved

theorem batch_at (fit : b.parts.Fits) :
    CodeAt b.parts.image 0x1c48 b.fOpen ∧ CodeAt b.parts.image 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead := by
  have foAll := Signer.parts_batch_at (gap := b.gap) (tail := b.tail)
    (fOpen := pad 46 b.fOpen ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) (moved := b.moved) fit
    (by rw [List.length_append,pad_length b.hf,ShrincsGolfCandidate.S2769.Machine.hlpPathHead_length])
  obtain ⟨a,c⟩ := Fold91.split_code foAll
  rw [Fold91.next,pad_length b.hf] at c
  exact ⟨(Fold91.split_code a).1,c⟩

theorem route_length : b.route.length = 144 := by
  rw [route,List.length_append,pad_length b.hr]
  rfl

/-- Yukon P6c: `wbWords` holds Grid (38w) + `back` (1w @ 0x2874) + `stripFillSub` (13w @ 0x2878) + `nop` + `Lz.bLR` + `twinsHoleB`. -/
theorem wb_eq : ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords =
    (Sr.UO.Guard.Grid.code ++ back) ++
      ((ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.stripFillSub ++ [0x00000013#32]) ++
        (Lz.bLR ++ twinsHoleB)) := by decide

theorem length : b.gap.length = 235 := by
  apply Signer.fGap_length FtsSignP.prepare_fits

theorem tail0_length : b.tail0.length = 0 := rfl

theorem tail_length : b.tail.length = 0 := by
  rw [tail,b.tail0_length]

theorem limit : b.tail = [] := rfl

theorem size : b.parts.image.byteSize = 19340 := by
  rw [parts,Signer.parts_size b.length b.limit b.moved_fits,b.tail_length]

structure Proofs : Prop where
  search : ∀ {im : Image}, CodeAt im 0x2fbc b.search → SearchSpec im
  twins : ∀ {im : Image}, CodeAt im 0x38cc b.twins →
    CodeAt im 0x2680 ((Sr.UO.Retry.Twins.code.drop 29).take 20) → CodeAt im 0x3888 twinsEnd →
    CodeAt im 0x391c twinsTr → CodeAt im 0x4d68 twinsTest →
    CodeAt im 0x4350 StrideRun.twinsDescCode → CodeAt im 0x3644 Sr.TopE.Select.twinsUpP6 →
    CodeAt im 0x3620 Sr.TopE.Select.twinsSetupP6 → CodeAt im 0x32a0 Sr.C18.twinsLoopP6 →
    CodeAt im 0x2e64 Sr.UO.Guard.Grid.Route.twinsBonext → CodeAt im 0x2e70 Sr.UO.Guard.Grid.Route.twinsBg3 →
    CodeAt im 0x2914 twinsHoleB → CodeAt im 0x1ec0 twinsHoleC →
    CodeAt im 0x36a4 Sr.TopE.Select.twinsUnpack → TwinsSpec im
  reread : ∀ {im : Image}, CodeAt im 0x2f58 b.reread → ReadSpec im
  fOpen : ∀ {im : Image}, CodeAt im 0x1c48 b.fOpen → CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop → FOpenSpec im
  paths : ∀ {im : Image}, CodeAt im 0x3140 Sr.UO.Retry.Lower.pathHeadWords → CodeAt im 0x2b4c ShrincsGolfCandidate.S2769.Machine.hlpPathBody → CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop →
    CodeAt im 0x1cc0 [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32] → CodeAt im 0x2308 Sr.UO.Retry.pathMidWords → CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead → PathsSpec im
  chains : ∀ {im : Image}, CodeAt im 0x20f8 Sr.UO.Retry.chainsWords → ChainsSpec im
  header : ∀ {im : Image}, CodeAt im 0x3ff4 ShrincsGolfCandidate.S2769.Machine.hlpHeader → HeaderSpec im
  bounds : OpeningBounds
  fields : FieldsSpec
  range : OwnerRange

open Fold91 (split_code)

structure TailAt (im : Image) : Prop where
  carry : CodeAt im 0x4cb8 carryCode
  reread : CodeAt im 0x2f58 b.reread
  fOpen : CodeAt im 0x1c48 b.fOpen

theorem tail_at {im : Image} (_h : CodeAt im 0x557c b.tail) (carry : CodeAt im 0x4cb8 carryCode)
    (read : CodeAt im 0x2f58 b.reread) (fo : CodeAt im 0x1c48 b.fOpen) : b.TailAt im := by
  exact ⟨carry,read,fo⟩

theorem close_sites (proof : b.Proofs) {im : Image} (h : CodeAt im 0x557c b.tail)
    (scanRank : CodeAt im 0x4e38 Loop.Row.scanRankCode)
    (carry : CodeAt im 0x4cb8 carryCode) (read : CodeAt im 0x2f58 b.reread)
    (fo : CodeAt im 0x1c48 b.fOpen)
    (hole : CodeAt im 0x2de0 ShrincsGolfCandidate.S2769.Machine.hlpMuladd)
    (varHole : CodeAt im 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar)
    (tailHole : CodeAt im 0x156c ShrincsGolfCandidate.S2769.Machine.hlpPackTail)
    (seg6Hole : CodeAt im 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6)
    (seg5aHole : CodeAt im 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a)
    (seg5bHole : CodeAt im 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b)
    (seg45Hole : CodeAt im 0x1afc ShrincsGolfCandidate.S2769.Machine.hlpSeg45)
    (dispAHole : CodeAt im 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA) (dispBHole : CodeAt im 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB)
    (pkHole : CodeAt im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub)
    (hdrHole : CodeAt im 0x3ff4 ShrincsGolfCandidate.S2769.Machine.hlpHeader)
    (chainsHole : CodeAt im 0x20f8 Sr.UO.Retry.chainsWords)
    (midHole : CodeAt im 0x2308 Sr.UO.Retry.pathMidWords)
    (headHole : CodeAt im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead)
    (bodyHole : CodeAt im 0x2b4c ShrincsGolfCandidate.S2769.Machine.hlpPathBody)
    (headTop : CodeAt im 0x3140 Sr.UO.Retry.Lower.pathHeadWords) : Closing im := by
  have l := b.tail_at h carry read fo
  -- Yukon R-g: the paths copy loop follows the packer in the same hole, at 0x1ac8
  obtain ⟨pkHole2, hloop⟩ := split_code (a := ShrincsGolfCandidate.S2769.Machine.hlpTailStub ++ ShrincsGolfCandidate.S2769.Machine.hlpPackMain) (b := ShrincsGolfCandidate.S2769.Machine.hlpPathLoop) pkHole
  have hloop' : CodeAt im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop := hloop
  obtain ⟨hstubC, hpk⟩ := split_code (a := ShrincsGolfCandidate.S2769.Machine.hlpTailStub) (b := ShrincsGolfCandidate.S2769.Machine.hlpPackMain) pkHole2
  rw [Fold91.next, ShrincsGolfCandidate.S2769.Machine.hlpTailStub_length] at hpk
  have hpack : CodeAt im 0x19f8 packCode := by rw [packCode_eq]; exact hpk
  have hmul : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427386630))
      ShrincsGolfCandidate.S2769.Machine.hlpMuladd :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427386630) = 0x2de0#64 from by decide])
  have hvar : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387609))
      ShrincsGolfCandidate.S2769.Machine.hlpEmitVar :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387609) = 0x1e94#64 from by decide])
  have htail : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 291))
      ShrincsGolfCandidate.S2769.Machine.hlpPackTail :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 291) = 0x156c#64 from by decide])
  have hseg6 : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387178))
      ShrincsGolfCandidate.S2769.Machine.hlpSeg6 :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387178) = 0x2550#64 from by decide])
  have hseg5a : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387257)) ShrincsGolfCandidate.S2769.Machine.hlpSeg5a :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387257) = 0x2414#64 from by decide])
  have hseg5b : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387144)) ShrincsGolfCandidate.S2769.Machine.hlpSeg5b :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387144) = 0x25d8#64 from by decide])
  have hseg45 : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387839)) ShrincsGolfCandidate.S2769.Machine.hlpSeg45 :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387839) = 0x1afc#64 from by decide])
  have hdA : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 259)) ShrincsGolfCandidate.S2769.Machine.hlpDispA :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 259) = 0x15ec#64 from by decide])
  have hdB : CodeAt im (0x19f8#64 - BitVec.ofNat 64 (4 * 4611686018427387136)) ShrincsGolfCandidate.S2769.Machine.hlpDispB :=
    (by rwa [show (0x19f8#64 : Word) - BitVec.ofNat 64 (4 * 4611686018427387136) = 0x25f8#64 from by decide])
  have hstub2330 : CodeAt im 0x1cc0 [0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32] := by
    have hlen : 34 ≤ b.fOpen.length := by
      have := congrArg List.length b.hstub2330
      simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil] at this
      omega
    have r := CodeAt.sub l.fOpen 30 4 hlen
    rwa [b.hstub2330] at r
  exact ⟨proof.reread l.reread,proof.fOpen l.fOpen hloop',proof.paths headTop bodyHole hloop' hstub2330 midHole headHole,proof.chains chainsHole,
    proof.header hdrHole,l.carry,hloop',hstub2330,pack_run hpack hmul hvar htail hseg6 hseg5a hseg5b hseg45 hdA hdB,hstubC,scanRank,proof.bounds,proof.fields⟩

structure GapAt (im : Image) : Prop where
  controller : FtsSignP.At im
  prepare : CodeAt im 0x5328 FtsSignP.prepareCode
  walk : Walk.At im
  route : Route.At im
  search : CodeAt im 0x2fbc b.search
  retry : CodeAt im 0x3000 retryCode
  grid : CodeAt im 0x27dc Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x2874 back
  twins : CodeAt im 0x38cc b.twins
  reread : CodeAt im 0x2f58 b.reread
  twEnd : CodeAt im 0x3888 twinsEnd
  twTr : CodeAt im 0x391c twinsTr
  node : CodeAt im 0x3924 CODE_hout_node_c1
  holeB : CodeAt im 0x2914 twinsHoleB
  chain : CodeAt im 0x2ea4 CODE_run_chain
  nl4 : CodeAt im 0x2d68 FtsSignP.ownerNl4
  ownB2 : CodeAt im 0x2d38 FtsSignP.ownerHoleB2
  bodyD : CodeAt im 0x2e2c FtsSignP.prepBodyD
  twBonext : CodeAt im 0x2e64 Sr.UO.Guard.Grid.Route.twinsBonext
  twBg3 : CodeAt im 0x2e70 Sr.UO.Guard.Grid.Route.twinsBg3
  lcall : CodeAt im 0x2fcc FtsSignP.prepLCall

theorem route_head {im : Image} (mv : CodeAt im 0x2b40 Walk.moveCode) (hc : CodeAt im 0x2d7c (Route.code.take 119))
    (hcp : CodeAt im 0x4b14 Sr.Packed.childPairSub) (hhash : CodeAt im 0x32e0 Sr.Packed.hashRedSub) : Route.At im :=
  ⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
   CodeAt.sub hc 40 1 (by decide),hcp,CodeAt.sub hc 41 2 (by decide),CodeAt.sub hc 43 1 (by decide),
   CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
   CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 1 (by decide),CodeAt.sub hc 73 1 (by decide),
   CodeAt.sub mv 91 18 (by decide),CodeAt.sub mv 109 7 (by decide),CodeAt.sub mv 116 8 (by decide),
   Sr.Packed.hashRedSub_call (sub := 0x32e0) (exitPC := 0x26e0) (off := 0x5b0#21) (joff := BitVec.ofInt 21 (-0x654))
     (by have h := CodeAt.sub mv 124 2 (by decide); rwa [show (Walk.moveCode.drop 124).take 2 = [0x5b0003ef#32, 0x9adff06f#32] by decide] at h)
     rfl (by decide) (by decide) rfl (by decide) hhash,
   (by
     have h : ((Route.code.take 119).drop 25).take 15 = ShrincsGolfCandidate.S2769.Machine.hlpMuladd := rfl
     have hc' := CodeAt.sub hc 25 15 (by decide)
     rw [h] at hc'
     convert hc' using 2
     decide)⟩

theorem gap_at {im : Image} (front : CodeAt im 0x51d0 b.gap) (mv : CodeAt im 0x3888 b.moved)
    (cash : CodeAt im 0x2b40 Survive.Link.cashWords)
    (wb : CodeAt im 0x27dc ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords)
    (put : Sr.Packed.PutG im 0x3350 0x3388 7) (hop : CodeAt im 0x3414 Sr.Packed.hopCode)
    (tr : CodeAt im 0x26e0 Sr.C18.sgTr)
    (hcp : CodeAt im 0x4b14 Sr.Packed.childPairSub)
    (hhash : CodeAt im 0x32e0 Sr.Packed.hashRedSub) : b.GapAt im := by
  obtain ⟨hc,prep⟩ := Signer.fGap_linked FtsSignP.prepare_fits front
  obtain ⟨endAt,mv1⟩ := split_code mv
  obtain ⟨stay,mv2⟩ := split_code mv1
  rw [Fold91.next,Walk.stay_length] at mv2
  obtain ⟨twPad,mv3⟩ := split_code mv2
  rw [Fold91.next,pad_length b.ht] at mv3
  obtain ⟨trAt,nodeAt⟩ := split_code mv3
  have twins : CodeAt im 0x38cc b.twins := (split_code twPad).1
  have lcallAt : CodeAt im 0x2fcc FtsSignP.prepLCall := by
    have r := CodeAt.sub cash 291 12 (by decide)
    rw [show (Survive.Link.cashWords.drop 291).take 12 = FtsSignP.prepLCall by decide] at r
    exact r
  rw [b.hcash] at cash
  obtain ⟨move,cash⟩ := split_code cash
  rw [Fold91.next,Walk.move_length] at cash
  obtain ⟨route,cash⟩ := split_code cash
  rw [Fold91.next,show (Route.code.take 119 ++ pad 25 b.reread).length = 144 from b.route_length] at cash
  obtain ⟨search,retry⟩ := split_code cash
  rw [Fold91.next,pad_length b.hs] at retry
  have holeB : CodeAt im 0x2914 twinsHoleB := by
    have r := CodeAt.sub wb 78 7 (by decide)
    rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords.drop 78).take 7 = twinsHoleB by
      decide] at r
    exact r
  rw [wb_eq] at wb
  obtain ⟨table,_⟩ := split_code wb
  obtain ⟨grid,jump⟩ := split_code table
  obtain ⟨head,hole⟩ := split_code route
  change CodeAt im 0x2f58 (pad 25 b.reread) at hole
  have chAt : CodeAt im 0x2ea4 CODE_run_chain := by
    have r := CodeAt.sub head 74 45 (by decide)
    rw [show ((Route.code.take 119).drop 74).take 45 = CODE_run_chain by decide] at r
    exact r
  have nl4At : CodeAt im 0x2d68 FtsSignP.ownerNl4 := by
    have r := CodeAt.sub move 138 5 (by decide)
    rw [show (Walk.moveCode.drop 138).take 5 = FtsSignP.ownerNl4 by decide] at r
    exact r
  have ownB2At : CodeAt im 0x2d38 FtsSignP.ownerHoleB2 := by
    have r := CodeAt.sub move 126 10 (by decide)
    rw [show (Walk.moveCode.drop 126).take 10 = FtsSignP.ownerHoleB2 by decide] at r
    exact r
  have bodyDAt : CodeAt im 0x2e2c FtsSignP.prepBodyD := by
    have r := CodeAt.sub head 44 14 (by decide)
    rw [show ((Route.code.take 119).drop 44).take 14 = FtsSignP.prepBodyD by decide] at r
    exact r
  have bonextAt : CodeAt im 0x2e64 Sr.UO.Guard.Grid.Route.twinsBonext := by
    have r := CodeAt.sub head 58 3 (by decide)
    rw [show ((Route.code.take 119).drop 58).take 3 = Sr.UO.Guard.Grid.Route.twinsBonext by decide] at r
    exact r
  have bg3At : CodeAt im 0x2e70 Sr.UO.Guard.Grid.Route.twinsBg3 := by
    have r := CodeAt.sub head 61 3 (by decide)
    rw [show ((Route.code.take 119).drop 61).take 3 = Sr.UO.Guard.Grid.Route.twinsBg3 by decide] at r
    exact r
  exact ⟨hc,prep,Walk.linked stay move put hop tr,route_head move head hcp hhash,
    (split_code search).1,(split_code retry).1,grid,jump,twins,(split_code hole).1,
    endAt,trAt,nodeAt,holeB,chAt,nl4At,ownB2At,bodyDAt,bonextAt,bg3At,lcallAt⟩

open Sr.TopE.Select.Fallback.C18 (signerTail signerTail_length) in
theorem linked_control : Resume.At b.parts.image 0x4334 ∧
    b.GapAt b.parts.image ∧ b.TailAt b.parts.image := by
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit b.moved_fits
  have len : (Resume.code ++ (Row.body ++ b.gap)).length = 962 := by
    rw [List.length_append,List.length_append,Row.body_length,b.length]
    rfl
  have entry : Release.entry signerTail = 0x4114 := by
    rw [Release.entry,Fold91.next,signerTail_length]
    rfl
  obtain ⟨_,_,_,_,_,_,mid,rest,_⟩ :=
    Signer.linked_attempt fit signerTail _ b.tail len rfl 0xcf0
      (by change decodeInstruction (0x4f10006f : BitVec 32) = _; rfl) (by rw [entry]; rfl) entry
  rw [entry] at mid rest
  obtain ⟨resume,rows⟩ := split_code mid
  obtain ⟨rbody,gap⟩ := split_code rows
  rw [Fold91.next,Row.body_length] at gap
  obtain ⟨_,_,_,cCode,_,_,_⟩ := Loop.Row.linked (Signer.parts_layout b.gap b.tail
    (pad 46 b.fOpen ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) b.moved) rbody
  have g := b.gap_at gap (b.parts.link fit).moved (b.parts.cash_at fit) (b.parts.wb_at fit)
    (b.parts.put_at fit) (b.parts.hop_at fit) (b.parts.tr_at fit)
    (b.parts.childPairSub_at fit) (b.parts.hashRedSub_at fit)
  have fo := (b.batch_at fit).1
  exact ⟨Resume.placed resume,g,b.tail_at rest cCode g.reread fo⟩

theorem linked : b.GapAt b.parts.image ∧ b.TailAt b.parts.image :=
  b.linked_control.2

theorem suffix (proof : b.Proofs)
    (scanRank : CodeAt b.parts.image 0x4e38 Loop.Row.scanRankCode)
    (ftsSetup : CodeAt b.parts.image 0x4c58 Loop.Row.ftsSetup)
    (carry : CodeAt b.parts.image 0x4cb8 carryCode)
    (ex : CodeAt b.parts.image 0x4d1c Loop.Row.ownerEx)
    (holes : Loop.Row.HolesAt b.parts.image)
    (front : CodeAt b.parts.image 0x51d0 b.gap) (tail : CodeAt b.parts.image 0x557c b.tail) :
    Suffix b.parts := by
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit b.moved_fits
  have l := b.gap_at front (b.parts.link fit).moved (b.parts.cash_at fit) (b.parts.wb_at fit)
    (b.parts.put_at fit) (b.parts.hop_at fit) (b.parts.tr_at fit)
    (b.parts.childPairSub_at fit) (b.parts.hashRedSub_at fit)
  have fo := (b.batch_at fit).1
  have hm := Loop.Row.guard_merge fit
  have ownMain : CodeAt b.parts.image 0x4a64 FtsSignP.ownerCode := by
    have r := holes.ownMain
    rwa [show Loop.Row.ownerMain = FtsSignP.ownerCode by decide] at r
  have ownMid2 : CodeAt b.parts.image 0x4d54 FtsSignP.ownerMid2 := by
    have r := holes.ownMid2
    rwa [show Loop.Row.ownerMid2 = FtsSignP.ownerMid2 by decide] at r
  have ownB1 : CodeAt b.parts.image 0x2344 FtsSignP.ownerHoleB1 := by
    have r := (b.parts.link fit).lower.search.retry.ownB1
    rwa [show Sr.UO.Retry.ownerHoleB1 = FtsSignP.ownerHoleB1 by decide] at r
  have pRawLoop : CodeAt b.parts.image 0x5164 FtsSignP.prepRawLoop := by
    have r := holes.rawLoop
    rwa [show Loop.Row.prepRawLoop = FtsSignP.prepRawLoop by decide] at r
  have pSyn0 : CodeAt b.parts.image 0x4c90 FtsSignP.prepSyn0 := by
    have r := holes.pSyn0
    rwa [show Loop.Row.prepSyn0 = FtsSignP.prepSyn0 by decide] at r
  have pSyn1 : CodeAt b.parts.image 0x4c38 FtsSignP.prepSyn1 := by
    have r := holes.pSyn1
    rwa [show Loop.Store.prepSyn1 = FtsSignP.prepSyn1 by decide] at r
  have pMLQ : CodeAt b.parts.image 0x1c04 FtsSignP.prepMLQuot := by
    have r := b.parts.bMLQuot_at fit
    rwa [show ShrincsGolfCandidate.S2769.Machine.hlpBMLQuot = FtsSignP.prepMLQuot by decide] at r
  have pSyn2p1 : CodeAt b.parts.image 0x386c FtsSignP.prepSyn2p1 := by
    have r := b.parts.prepSyn2p1_at fit
    rwa [show Starts.prepSyn2p1 = FtsSignP.prepSyn2p1 by decide] at r
  have pSyn2p2 : CodeAt b.parts.image 0x3134 FtsSignP.prepSyn2p2 := by
    have r := CodeAt.sub (b.parts.link fit).lower.bSyn2Tail 0 2 (by decide)
    rwa [show (Sr.UO.Retry.Lower.bSyn2TailWords.drop 0).take 2 = FtsSignP.prepSyn2p2 by decide] at r
  have pBody : CodeAt b.parts.image 0x3068 FtsSignP.prepBody := by
    have r := (b.parts.link fit).lower.prepBody
    rwa [show Sr.UO.Retry.Lower.prepBodyWords = FtsSignP.prepBody by decide] at r
  have ownBMID1 : CodeAt b.parts.image 0x519c FtsSignP.ownerBMID1 := by
    have r := holes.ownBMID1
    rwa [show Loop.Row.ownerBMID1 = FtsSignP.ownerBMID1 by decide] at r
  have ownBLV0 : CodeAt b.parts.image 0x3e58 FtsSignP.ownerBLV0 := by
    have r := b.parts.ownerBLV0_at fit
    rwa [show Sr.TopE.Select.Fallback.ownerBLV0 = FtsSignP.ownerBLV0 by decide] at r
  have pAdd192 : CodeAt b.parts.image 0x423c FtsSignP.prepAdd192 := by
    have r := CodeAt.sub (b.parts.link fit).rest 566 10 (by have := fit.words; omega)
    change CodeAt b.parts.image 0x423c (((Signer.parts b.gap b.tail b.fOpen b.moved).rest.drop 566).take 10) at r
    rw [Signer.parts_add192] at r; exact r
  have twDesc : CodeAt b.parts.image 0x4350 StrideRun.twinsDescCode := by
    have r := CodeAt.sub (b.parts.link fit).rest 635 7 (by have := fit.words; omega)
    change CodeAt b.parts.image 0x4350 (((Signer.parts b.gap b.tail b.fOpen b.moved).rest.drop 635).take 7) at r
    rw [Signer.parts_twinsDesc] at r; exact r
  have ownA1 : CodeAt b.parts.image 0x27b8 FtsSignP.ownerHoleA1 := by
    have r := b.parts.ownerA1_at fit
    rwa [show ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1 = FtsSignP.ownerHoleA1 by decide] at r
  have ownA2 : CodeAt b.parts.image 0x295c FtsSignP.ownerHoleA2 := by
    have r := b.parts.ownerA2_at fit
    rwa [show ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2 = FtsSignP.ownerHoleA2 by decide] at r
  have ownW : CodeAt b.parts.image 0x33a4 FtsSignP.ownerHoleW := by
    have r := b.parts.ownerW_at fit
    rwa [show Sr.C18.ownerHoleW = FtsSignP.ownerHoleW by decide] at r
  have ownC : CodeAt b.parts.image 0x3a6c FtsSignP.ownerHoleC := by
    have r := b.parts.ownerC_at fit
    rwa [show Sr.TopE.Select.Fallback.C18.ownerHoleC = FtsSignP.ownerHoleC by decide] at r
  have ownS1 : CodeAt b.parts.image 0x34b8 FtsSignP.ownerHoleS1 := by
    have r := b.parts.ownerS1_at fit
    rwa [show Sr.TopE.Select.ownerHoleS1 = FtsSignP.ownerHoleS1 by decide] at r
  have ownS2 : CodeAt b.parts.image 0x3734 FtsSignP.ownerHoleS2 := by
    have r := b.parts.ownerS2_at fit
    rwa [show Sr.TopE.Select.ownerHoleS2 = FtsSignP.ownerHoleS2 by decide] at r
  have entry : Release.entry Sr.TopE.Select.Fallback.C18.signerTail = 0x4114 := by
    rw [Release.entry,Fold91.next,Sr.TopE.Select.Fallback.C18.signerTail_length]; rfl
  have la := by
    have len : (Resume.code ++ (Row.body ++ b.gap)).length = 962 := by
      rw [List.length_append,List.length_append,Row.body_length,b.length]; rfl
    exact Signer.linked_attempt fit Sr.TopE.Select.Fallback.C18.signerTail _ b.tail len rfl 0xcf0
      (by change decodeInstruction (0x4f10006f : BitVec 32) = _; rfl) (by rw [entry]; rfl) entry
  have hH1 : CodeAt b.parts.image 0x4644 FtsSignP.prepH1 := by
    have r := la.2.2.2.2.2.1.checks.h1
    rw [entry] at r
    rwa [show Loop.Short.prepH1 = FtsSignP.prepH1 by decide] at r
  have hH2 : CodeAt b.parts.image 0x1cd0 FtsSignP.prepH2 := by
    have hlen : 45 ≤ b.fOpen.length := by
      have := congrArg List.length b.hprepH2
      simp only [List.length_take, List.length_drop] at this
      have hl2 : FtsSignP.prepH2.length = 11 := rfl
      omega
    have r := CodeAt.sub fo 34 11 hlen
    rwa [b.hprepH2] at r
  have hH5 : CodeAt b.parts.image 0x4138 FtsSignP.prepH5 := by
    have hbody := la.1.body; rw [entry] at hbody
    have r := CodeAt.sub hbody 9 3 (by decide)
    rwa [show (Release.code.drop 9).take 3 = FtsSignP.prepH5 by decide] at r
  have hH6 : CodeAt b.parts.image 0x4190 FtsSignP.prepH6 := by
    have hbeg := la.2.2.1; rw [entry] at hbeg
    have r := CodeAt.sub hbeg 13 3 (by decide)
    rwa [show (Begin.code.drop 13).take 3 = FtsSignP.prepH6 by decide] at r
  have hH7 : CodeAt b.parts.image 0x4788 FtsSignP.prepH7 := by
    have r := CodeAt.sub b.linked_control.1.restoreAt 20 3 (by decide)
    rwa [show (Loop.Resume.restore.drop 20).take 3 = FtsSignP.prepH7 by decide] at r
  have hH8 : CodeAt b.parts.image 0x3c2c FtsSignP.prepH8 := by
    have r := CodeAt.sub la.2.1 178 3 (by rw [Sr.TopE.Select.Fallback.C18.signerTail_length]; omega)
    rwa [show (Sr.TopE.Select.Fallback.C18.signerTail.drop 178).take 3 = FtsSignP.prepH8 by decide] at r
  exact @suffix_run b.parts fit l.controller
    (FtsSignP.owner_run ownMain ownMid2 ownW ownC ownS1 ownS2 ownBLV0 ownBMID1 ownA1 ownA2 ownB1 l.ownB2 hm l.node ex l.chain l.nl4)
    (FtsSignP.prepare_run l.prepare hm l.node
      hH1 hH2 (b.parts.prepH3_at fit) (b.parts.prepH4_at) hH5 hH6 hH7 hH8
      pMLQ pSyn0 pSyn1 pSyn2p1 pSyn2p2 pBody pAdd192 l.bodyD l.lcall pRawLoop) ⟨ftsSetup,l.grid,l.jump,l.walk,l.route,proof.search l.search,
      proof.twins l.twins (CodeAt.sub (b.parts.link fit).lower.search.body 29 20 (by decide)) l.twEnd l.twTr holes.twTest
        twDesc (b.parts.twinsUp_at fit) (b.parts.twinsSetup_at fit) (b.parts.twinsLoop_at fit)
        l.twBonext l.twBg3 l.holeB
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_pad_at (p := b.parts) fit)
        (b.parts.twinsUnpack_at fit),l.retry,b.close_sites proof tail scanRank carry l.reread fo l.route.hole
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_tail_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.convert_tail_at (p := b.parts))
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg6_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg5a_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg5b_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg45_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.dispA_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.dispB_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.packStub_at (p := b.parts) fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Signer.header_at fit)
        ((b.parts.link fit).lower.search.retry.chains)
        ((b.parts.link fit).lower.search.retry.mid)
        (b.batch_at fit).2
        (ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard.Grid.Walk.pathBody_at l.walk)
        ((b.parts.link fit).lower.pathHead),proof.range,
      l.node⟩

theorem simulation (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Signer.Simulation imgs :=
  Signer.simulate_of_suffix b.length b.limit b.moved_fits image (b.suffix proof)

theorem sign_ok (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Top.ProgOkP layout69 imgs .sign :=
  (b.simulation proof image).ok

end Blocks
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
