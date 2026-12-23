-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `Starts` collapsed to 4 stubs (13w) + `startsSub` (45w) + `descFillSub` (16w @ 0x382c) + `prepSyn2p1` (7w @ 0x386c); `bR1` at `0x42bc` (rest 598..), rest 1832 words, runtime 4481, `ubStoreSub_at`/`memcpySub_at`/`descFillSub_at`/`prepSyn2p1_at`/`bMLQuot_at`/`stripFillSub_at`.
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): rest 1921 words, runtime 4570; `bR2` at `0x4b78`, `childPairSub` at `0x4b14`, `packSub` at `0x3e20`, `batchBuildCodeK6` at `0x3ba0`, `ownerBLV0` at `0x3e58`, `hashRedSub` at `0x32e0`, `hitSub` at `0x3318`, `twinsLoop`/`twinsSetup`/`twinsUp` accessors.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): rest 2013 words, runtime 4662.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): rest 2121 words, runtime 4770, `Parts.leftBody_at`/`indexSub_at`/`pubSub_at`/`twinsUnpack_at`/`ownerW_at`/`ownerC_at`/`ownerS1_at`/`ownerS2_at`.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): rest 2205 words, runtime 4854, `Parts.ownerA1_at`/`ownerA2_at`, `TopLoop` budget `62,887,064`.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): rest 2276 words, runtime 4925.
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): rest 2326 words, runtime 4975.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): 15-word drivers + shared front (0x3834) + shared scat (0x3848) + 51-word moved slot (0x3888..0x3954); rest 2420 words, runtime 5069.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): rest 2457 words, runtime 5106.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): rest 2458 words, runtime 5107.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the lower search's words at 0x26d4 are the stub and the trampolines (`SearchAt.stub/tr/tr2`); `put_at` is the walk's put in K18's form (`C18.put_sg`), `tr_at` the put trampoline.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): rest 2679 words, runtime 5351; `unrank_pad_at` (0x1ec0).
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): rest 2695 words, runtime 5370.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): `Fits.rt`, `rt_at`; rest 3082 words, runtime 5757; the stored segment is 1568 bytes at 0xfff9e0
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): `Fits.tl` is `Lz.bT` (5 words), `bT_at`; `lift_guard` lifts `Guard.PreBlocks`; rest 3062 words, runtime 5757.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): `Fits.r3`/`tl`, `bP_at`/`bL_at` (passed to `DpBoot.startup`); rest 3073 words, runtime 5748.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 1712 bytes at 0xfff9e0.
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): rest 3057 words, runtime 5732.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): `bgen_at` from the twins words; rest 3075 words.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): `Fits.r1`/`r2`, `bR1_at`/`bR2_at`; `bgen` is the 5-word end check; rest 3098 words, runtime 5750.
-- Modified 2026-12-19 (Yukon, R-t1: shared twins check): the selector is `codeW` with its exits to the dispatchers; `sel_at`; `driver_of_children` takes the dispatchers and sp ≥ 0xfa0000.
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): `Parts.Fits.bgen` and `bgen_at` (the books generator at 0x6a20, rest word 3093, passed to `DpBoot.startup`); the rest is 3140 words, the runtime 5815; the stored segment is 1872 bytes at 0xfff8b0.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): rest 3093 words, runtime 5768 words.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the lower search's cycle reserve is 104565; rest 3103 words, runtime 5778 words.
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): the runtime and the signer are 46 words shorter.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: `Parts.Fits.disp` (the dispatcher's words in `rest`), `disp_at`, `put_at`, `hop_at`; `lift_lower` lifts `hop`; the searches get `disp_at`; `MsUSpec` asks sp ≥ 0xf91000.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): signer 5 words shorter (total 43138).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): signer 10 words shorter (total 43158).
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): signer 12 words shorter (total 43198).
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): the stored segment is 2432 bytes at 0xfff680; the image has 5867 words (the F-row generator appended).
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the runtime and the signer are 62 words shorter.
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): `packStub_at` (new); the runtime and the signer are 59 words shorter.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): `LinkAt.lower` is `Lower.At _ 0x3560`; `runtime_link` takes the sort from the selector's `Link.sort`.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): `dispA_at`, `dispB_at` (new); the runtime and the signer are 9 words shorter.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): the runtime and the signer are 9 words shorter.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `seg45_at` (new); the runtime and the signer are 72 words shorter.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg5a_at`, `seg5b_at` (new); the runtime and the signer are 24 words shorter.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg6_at` (new), `lift_hi` from 0x260c; the runtime and the signer are 34 words shorter.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): `convert_tail_at` (new); the runtime and the signer are 31 words shorter.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): X1a part: the convert calls of layers 1..3 reach the 4-word heads at 0x1444 + 16 l; `Placed` takes the shared setup (0x1484), digits (0x149c) and return (0x1568); the old `convert_shared` block moved to TreeLeafFieldPrf; PiHiker's shared conversion entry (ConvShare, 2026-12-16) ported from our link W2b.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): `Parts.Inputs` also holds `RouteTabAt` (from `DpBoot.startup`, kept like the stored data: nothing at or above 0xfa0000 changes); the runtime has 6259 words (`rest` 3584), the stored segment 2720 bytes at 0xfff560; `generated` starts at 0xfdf000.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the signer image is 6,451 words (the generators overwrite dead runtime words, nothing is appended); `lift_at` needs the lifted block outside them (`DpBoot.clear`, by `decide`), `lift_hi` for blocks above 0x2550.
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 6,760 words (RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) appended) with the 2,400-byte stored segment at 0xfff6a0.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 6,732 words (the loop of PR 996's generator appended) with the 3,024-byte stored segment at 0xfff430.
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
-- Use the compact read-only data layout. Load the twiddle center at offset 24152. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
-- Modified 2026-12-16 (Yukon, packed data): the signer starts from the packed data segment (5,040 bytes at 0xffec50); sizes, data base and the zero gap below it.
-- Modified 2026-12-16 (Yukon, two unpack passes): the packed data segment is 4,384 bytes at 0xffeee0; sizes, data base and the zero gap from the table base.
import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Starts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w ptr)
open CosetNTT (size D cosets)
open TreeT (StartsAt)
open Link

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev pc (l : Fin 4) := w (![0x3744,0x3750,0x375c,0x3768] l)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then 0x3820#64 else 0x37a8#64

def pVal (l : Fin 4) : Word :=
  ![0x0049a475#64,0x309dce76#64,0x4046a315#64,0x60532932#64] l

def packState (l : Fin 4) (retPC : Word) (j : Nat) : Word :=
  (pVal l <<< 35) ||| (retPC <<< 16) ||| w j

def stub (l : Fin 4) : List (BitVec 32) :=
  ![[0x0049adb7#32,0x475d8d93#32,0x02c0006f#32],
    [0x309dddb7#32,0xe76d8d93#32,0x0200006f#32],
    [0x4046adb7#32,0x315d8d93#32,0x0140006f#32],
    [0x00003f37#32,0x0c0f0f13#32,0x60533db7#32,0x932d8d93#32]] l

def stubs : List (BitVec 32) := stub 0 ++ (stub 1 ++ (stub 2 ++ stub 3))

def pro1 : List (BitVec 32) :=
  [0x01ddd413#32,0x00c41413#32,0x00140413#32,0x00fdd993#32,
   0x1ff9f993#32,0x005ddb93#32,0x3ffbfb93#32,0xca1fd0ef#32]
def pro2 : List (BitVec 32) :=
  [0x00018413#32,0x023d9393#32,0x010f1293#32,0x0053e3b3#32]
def nttCall : List (BitVec 32) :=
  [0x0003a293#32,0x20000513#32,0x00551533#32,0x0283d593#32,0x3ff5f593#32,
   0x03f3f613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0x839fd0ef#32]
def scatPre : List (BitVec 32) :=
  [0x00048337#32,0x406c8e33#32,0x03f3fe93#32,0x03ce8e33#32,0x00050eb7#32,0x01de0e33#32]
def scatLoop : List (BitVec 32) :=
  [0x00033e83#32,0x00833f03#32,0x01033f83#32,0x01de3023#32,0x01ee3423#32,
   0x01fe3823#32,0x01830313#32,0x018e0e13#32,0xff9310e3#32]
def cosetNext : List (BitVec 32) :=
  [0x00138393#32,0x03f3f293#32,0x0233d313#32,0x01f37313#32,0xf86296e3#32]
def epilogue : List (BitVec 32) :=
  [0x02139f13#32,0x031f5f13#32,0x000f0067#32]

def startsSub : List (BitVec 32) :=
  pro1 ++ (pro2 ++ (nttCall ++ (scatPre ++ (scatLoop ++ (cosetNext ++ epilogue)))))

/-- Yukon P6c: relocated `bSyn2` first 6 words + jump to `0x3134` at `0x386c..0x3888`. -/
def prepSyn2p1 : List (BitVec 32) :=
  [0xf40f8813#32,0xfc0f8e93#32,0x0c02b503#32,0x08700313#32,0x03900393#32,0xfe000893#32,0x8b1ff06f#32]

shrincs_block stub0 := symRun {} (stub 0) 0x3744#64 3
shrincs_block stub1 := symRun {} (stub 1) 0x3750#64 3
shrincs_block stub2 := symRun {} (stub 2) 0x375c#64 3
shrincs_block stub3 := symRun {} (stub 3) 0x3768#64 4
shrincs_block pro1Block := symRun {} pro1 0x3778#64 8
shrincs_block pro2Block := symRun {} pro2 0x3798#64 4
shrincs_block nttCallBlock := symRun {} nttCall 0x37a8#64 10
shrincs_block scatPreBlock := symRun {} scatPre 0x37d0#64 6
shrincs_block scatTurnBlock := symRun {} scatLoop 0x37e8#64 9
shrincs_block cosetNextBlock := symRun {} cosetNext 0x380c#64 5
shrincs_block epiBlock := symRun {} (epilogue.take 2) 0x3820#64 2

structure Placed (im : Image) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCodeS
  fixed : CodeAt im 0x1484 TreeField.shortInit
  sharedDigit : CodeAt im 0x149c TreeField.conversionDigitCode
  back : CodeAt im 0x1568 [0x00008067#32]
  stubAt : ∀ l, CodeAt im (pc l) (stub l)
  pro1At : CodeAt im 0x3778 pro1
  pro2At : CodeAt im 0x3798 pro2
  nttAt : CodeAt im 0x37a8 nttCall
  scatPreAt : CodeAt im 0x37d0 scatPre
  scatLoopAt : CodeAt im 0x37e8 scatLoop
  nextAt : CodeAt im 0x380c cosetNext
  epiAt : CodeAt im 0x3820 epilogue

variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat} {retPC : Word}

private theorem packState_eq (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    packState l retPC j = w (((pVal l).toNat % 2^29) * 2^35 + retPC.toNat * 2^16 + j) := by
  have h1 : (retPC <<< 16) ||| w j = w (retPC.toNat * 2^16 + j) := by
    have h := bv_or_shift_eq_add (a := j) (b := retPC.toNat) (k := 16) (by omega) (by decide) (by omega)
    rw [BitVec.or_comm] at h
    simpa only [w, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_comm] using h
  have h2 : (pVal l <<< 35) ||| w (retPC.toNat * 2^16 + j) =
      w (((pVal l).toNat % 2^29) * 2^35 + (retPC.toNat * 2^16 + j)) := by
    have hp : pVal l <<< 35 = BitVec.ofNat 64 ((pVal l).toNat % 2^29) <<< 35 := by
      fin_cases l <;> decide
    rw [hp]
    have h := bv_or_shift_eq_add (a := retPC.toNat * 2^16 + j) (b := (pVal l).toNat % 2^29) (k := 35)
      (by omega) (by decide) (by fin_cases l <;> decide)
    rw [BitVec.or_comm] at h
    simpa only [w, Nat.add_comm] using h
  rw [packState, BitVec.or_assoc, h1, h2, Nat.add_assoc]

private theorem packState_toNat (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    (packState l retPC j).toNat = ((pVal l).toNat % 2^29) * 2^35 + retPC.toNat * 2^16 + j := by
  rw [packState_eq l hret hj, w, bv_ofNat_toNat_of_lt (by fin_cases l <;> simp [pVal] <;> omega)]

private theorem packState_isL1 (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    (512#64 : Word) <<< ((if (packState l retPC j).slt 0#64 = true then 1#64 else 0#64).toNat % 64) = w (size l) := by
  have hslt : (packState l retPC j).slt 0#64 = decide (l.val = 1) := by
    simp only [BitVec.slt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, packState_toNat l hret hj]
    fin_cases l <;> simp [pVal] <;> omega
  rw [hslt]
  fin_cases l <;> rfl

private theorem packState_D (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    ((packState l retPC j >>> 40) &&& 1023#64) = w (D l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, packState_toNat l hret hj,
    show (1023#64 : Word).toNat = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  fin_cases l <;> simp [pVal, D, htCoefs, w] <;> omega

private theorem packState_j (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    (packState l retPC j &&& 63#64) = w j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, packState_toNat l hret hj,
    show (63#64 : Word).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    w, bv_ofNat_toNat_of_lt (by omega)]
  fin_cases l <;> simp [pVal] <;> omega

private theorem packState_cosets (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    ((packState l retPC j >>> 35) &&& 31#64) = w (cosets l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, packState_toNat l hret hj,
    show (31#64 : Word).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  fin_cases l <;> simp [pVal, cosets, htCosets, w] <;> omega

private theorem packState_succ (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j + 1 < 32) :
    packState l retPC j + 1#64 = packState l retPC (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, packState_toNat l hret (by omega), packState_toNat l hret hj,
    show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by fin_cases l <;> simp [pVal] <;> omega)]
  omega

private theorem packState_ret (l : Fin 4) (hret : retPC.toNat < 2^15) (hj : j < 32) :
    ((packState l retPC j <<< 33) >>> 49) = retPC := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, packState_toNat l hret hj,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : (((pVal l).toNat % 2^29 * 2^35 + retPC.toNat * 2^16 + j) * 2^33) % 2^64 =
      retPC.toNat * 2^49 + j * 2^33 := by
    have hsplit : ((pVal l).toNat % 2^29 * 2^35 + retPC.toNat * 2^16 + j) * 2^33 =
        ((pVal l).toNat % 2^29 * 16) * 2^64 + (retPC.toNat * 2^49 + j * 2^33) := by omega
    rw [hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

private theorem transform_start_run_x25 {image : Image} {entry : Word} (hc : CodeAt image entry Ntt.code)
    {l : Fin 4} (X : Nat) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {ro : Nat} (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Ntt.Prep.Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+Ntt.twiddleOffset))
    (src : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s) :
    ∃ t, Steps image s (Ntt.transformSteps l j) (Ntt.transformCycles l j) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved Ntt.transformRegs s t ∧
      t.getReg .x25 = w (ptr (size l)) ∧
      MemEqOutside (Ntt.Prep.frame l) s t ∧
      (∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) (j.val+1) i t) ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        NodeAt t (w (ptr (CosetNTT.place x).2))
          (startOf l (coefsOf (htCoefs l) X) x.1 x.2) := by
  let a := digits CosetNTT.P (D l) X
  obtain ⟨u,su,up,idx,ur,um,fix,cur⟩ := Ntt.Prep.setup hc pc base load len count coset table
  have hj : j.val < 2^64 := j.isLt.trans_le (by fin_cases l <;> decide)
  obtain ⟨v,uv,vp,vr,vm,_,_,done,_⟩ :=
    Ntt.Prep.loop hc hj fix cur (fun i => (src i).same um) up idx _ le_rfl
  rw [if_neg (by omega)] at vp
  have f := fix.keep vr vm
  have eq := Ntt.size_eq l
  let vv : Nat → ZMod TreeField.modulus := fun k => CosetNTT.twist a j
    ⟨k % size l, Nat.mod_lt _ (by rw [eq]; positivity)⟩
  have init : Ntt.Pass.Cells l 0 (Ntt.Pass.values l vv 0) v := by
    intro i hi
    let k := CosetNTT.reverseIndex (TreeField.logLength l) i
    have hk : k < size l := by rw [eq]; exact Ntt.reverseIndex_lt _ _
    have digit := (done k hk).1
    unfold Ntt.Prep.value at digit
    rw [dif_pos hk] at digit
    change Ntt.Pass.At v 0 (CosetNTT.reverseIndex (TreeField.logLength l) k) _ at digit
    rw [Ntt.reverse_index_involutive _ _ (eq ▸ hi)] at digit
    change Ntt.Pass.At v 0 i (CosetNTT.twist a j ⟨k % size l, _⟩)
    simpa only [Nat.mod_eq_of_lt hk] using digit
  obtain ⟨u1,su1,ready,ur1,um1,cu1⟩ :=
    Ntt.Pass.passes hc vp f.len f.work f.table f.loaded.tables f.mask f.recip f.hi f.corr init (TreeField.logLength l) le_rfl
  rw [Ntt.Pass.Ready, if_neg (by omega)] at ready
  obtain ⟨f1,up1⟩ := ready
  have bound : 0x48000 + 24 * size l ≤ MEMORY_BYTES := by
    have := Ntt.Pass.size_bound l
    unfold MEMORY_BYTES; omega
  obtain ⟨t,ut,tp,tr,tm,out⟩ := Ntt.normalize_start_run hc a j u1 up1 f1.base f1.limit
    (by decide) bound f1.mask f1.recip f1.highReg f1.corr (fun i => cu1 i i.isLt)
  have x25eq : t.getReg .x25 = w (ptr (size l)) :=
    (tr .x25 (by decide)).trans f1.limit
  rw [ur1 .x1 (by decide), vr .x1 (by decide), ur .x1 (by decide)] at tp
  have rv : RegsPreserved Ntt.transformRegs s v := ur.trans vr (by decide) (by decide)
  have rdit : RegsPreserved (.x4 :: .x28 :: .x25 :: Ntt.Pass.allRegs) v t :=
    ur1.trans tr (by decide) (by decide)
  have mdit : MemEqOutside (Ntt.Pass.slab l) v t := um1.trans tm
  refine ⟨t,((su.trans uv).trans (su1.trans ut)),tp,rv.trans rdit (by decide) (by decide),x25eq,?_,?_,
    fun x hx => Ntt.startNodeAt X x (out x hx)⟩
  · intro p h
    exact (mdit p (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans ((vm p h).trans (um p))
  · intro i hi
    rw [if_neg (by omega), Nat.add_sub_cancel]
    obtain ⟨dc,ds⟩ := Ntt.Prep.dBound l
    have keep := Ntt.cell_preserved (a := Ntt.Prep.coef i) (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mdit
      (by simp [Ntt.Pass.slab,Ntt.Prep.coef,TreeField.coefBase]; omega)
    simpa only [Ntt.Prep.Digit,Ntt.cellLimbs,w,keep] using (done i (hi.trans_le ds)).2 hi

def stubSteps (l : Fin 4) : Nat := if l.val = 3 then 4 else 3

theorem launch_run (hc : Placed im) (l : Fin 4) (hp : s.pc = pc l) :
    ∃ t, Steps im s (stubSteps l + 8) (stubSteps l + 8) t ∧ t.pc = coefPrfEntry ∧
      t.getReg .x1 = 0x3798#64 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      t.getReg .x23 = w (TreeField.coefficients l) ∧ t.getReg .x27 = pVal l ∧
      t.getReg .x30 = (if l.val = 3 then 0x30c0#64 else s.getReg .x30) ∧
      RegsPreserved [.x1,.x8,.x19,.x23,.x27,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : ∃ u, Steps im s (stubSteps l) (stubSteps l) u ∧ u.pc = 0x3778#64 ∧
      u.getReg .x27 = pVal l ∧ u.getReg .x30 = (if l.val = 3 then 0x30c0#64 else s.getReg .x30) ∧
      RegsPreserved [.x27,.x30] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_sound stub0 (hc.stubAt 0) s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved (clob := [.x27,.x30]) rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub1 (hc.stubAt 1) s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved (clob := [.x27,.x30]) rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub2 (hc.stubAt 2) s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved (clob := [.x27,.x30]) rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound stub3 (hc.stubAt 3) s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved (clob := [.x27,.x30]) rfl s _,SymState.memEq_of_nil rfl s _⟩
  obtain ⟨u,su,up,u27,u30,ur,um⟩ := pre
  have pr := symRun_sound pro1Block hc.pro1At u up trivial
  let t := pro1Block.res.toState u
  have gr : RegsPreserved [.x1,.x8,.x19,.x23] u t := SymState.regsPreserved rfl u _
  have gm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  refine ⟨t,su.trans pr,rfl,rfl,?_,?_,?_,
    (gr .x27 (by decide)).trans u27,(gr .x30 (by decide)).trans u30,
    ur.trans gr (by decide) (by decide),fun a => (gm a).trans (um a)⟩
  · simp only [t,Result.toState_getReg,pro1Block.res,RegFile.get,E.eval,BinOp.eval,u27]
    fin_cases l <;> rfl
  · simp only [t,Result.toState_getReg,pro1Block.res,RegFile.get,E.eval,BinOp.eval,u27]
    fin_cases l <;> rfl
  · simp only [t,Result.toState_getReg,pro1Block.res,RegFile.get,E.eval,BinOp.eval,u27]
    fin_cases l <;> rfl

theorem ntt_call (hc : Placed im) (hp : s.pc = 0x37a8#64)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = packState l retPC j)
    (hret : retPC.toNat < 2^15) (hj : j < 32) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = 0x1004#64 ∧ t.getReg .x1 = 0x37d0#64 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x5,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset) := by
    rw [base,w,w,bv_ofNat_add]
  have run := symRun_sound nttCallBlock hc.nttAt s hp trivial
  let t := nttCallBlock.res.toState s
  refine ⟨t,run,rfl,rfl,?_,?_,?_,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · simp only [t,Result.toState_getReg,nttCallBlock.res,RegFile.get,E.eval,BinOp.eval,idx]
    exact packState_isL1 l hret hj
  · simp only [t,Result.toState_getReg,nttCallBlock.res,RegFile.get,E.eval,BinOp.eval,idx]
    exact packState_D l hret hj
  · simp only [t,Result.toState_getReg,nttCallBlock.res,RegFile.get,E.eval,BinOp.eval,idx]
    exact packState_j l hret hj
  · change s.getReg .x8 + w Ntt.twiddleOffset = _
    exact eq

theorem copy_base (hc : Placed im) (hp : s.pc = 0x37d0#64)
    (idx : s.getReg .x7 = packState l retPC j) (h25 : s.getReg .x25 = w (ptr (size l)))
    (hret : retPC.toNat < 2^15) (hj : j < 32) :
    ∃ t, Steps im s 6 9 t ∧ t.pc = 0x37e8#64 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x25 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have run := symRun_sound scatPreBlock hc.scatPreAt s hp trivial
  let t := scatPreBlock.res.toState s
  have x28eq : t.getReg .x28 = w (dst l j) := by
    simp only [t,Result.toState_getReg,scatPreBlock.res,RegFile.get,E.eval,BinOp.eval,idx,h25,
      packState_j l hret hj]
    have hdiff : w (ptr (size l)) + 18446744073709256704#64 = w (24 * size l) := by fin_cases l <;> rfl
    rw [hdiff]
    change BitVec.ofNat 64 j * BitVec.ofNat 64 (24*size l) + BitVec.ofNat 64 0x50000 = BitVec.ofNat 64 (dst l j)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1; unfold dst
    rw [Nat.add_comm,Nat.mul_comm j,Nat.mul_assoc]
  refine ⟨t,run,rfl,rfl,h25,x28eq,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem next_coset (hc : Placed im) (hp : s.pc = 0x380c#64)
    (idx : s.getReg .x7 = packState l retPC j) (hret : retPC.toNat < 2^15) (hj : j < cosets l) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = packState l retPC (j+1) ∧
      RegsPreserved [.x5,.x6,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = packState l retPC (j+1) := by
    rw [idx]; exact packState_succ l hret (by omega)
  have atEnd : ((s.getReg .x7 + 1#64) &&& 63#64) = (((s.getReg .x7 + 1#64) >>> 35) &&& 31#64) ↔
      j + 1 = cosets l := by
    rw [add, packState_j l hret (by omega), packState_cosets l hret (by omega),
      ← BitVec.toNat_inj, w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have run := symRun_sound cosetNextBlock hc.nextAt s hp trivial
  refine ⟨_,run,?_,add,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  simp only [cosetNextBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  unfold resume
  exact if_congr atEnd rfl rfl

abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]

structure State (l : Fin 4) (retPC : Word) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = packState l retPC j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s

theorem room (hj : j < cosets l) : dst l j + 24*size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega

private theorem next_starts {u v : MachineState} (hj : j < cosets l)
    (old : StartsAt l X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      NodeAt u (w (ptr (CosetNTT.place x).2)) (startOf l (coefsOf (htCoefs l) X) x.1 x.2))
    (f : MemEqOutside [(dst l j,dst l j+24*size l)] u v)
    (copy : ∀ i < size l, Ntt.cell v (w (dst l j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt l X (j+1) v := by
  have limit := room hj
  unfold dst at limit
  have prev : StartsAt l X j u := by
    intro x hx
    have pos : 0 < size l := by fin_cases l <;> decide
    have low : CosetNTT.ix x < size l*j := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp hx
    have h := old x hx
    unfold NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := l) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(size l*j+i))) = _
    rw [show 0x50000 + 24*(size l*j+i) = dst l j+24*i by unfold dst; omega]
    exact copy i hi
  · intro a ha hb
    change a < dst l j at hb
    apply f
    simp only [List.forall_mem_singleton,dst] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega

variable {sp : Word}

private theorem scat_turn (hc : Placed im) (hp : s.pc = 0x37e8#64)
    {a b stop : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) (hstop : a + 24 ≤ stop)
    (hi : stop ≤ MEMORY_BYTES) (hdst : b + 24 ≤ MEMORY_BYTES)
    (h6 : s.getReg .x6 = w a) (h28 : s.getReg .x28 = w b) (h25 : s.getReg .x25 = w stop) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if a + 24 = stop then 0x380c#64 else 0x37e8#64) ∧
      t.getReg .x6 = w (a + 24) ∧ t.getReg .x28 = w (b + 24) ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(b, b + 24)] s t ∧
      Ntt.cell t (w b) = Ntt.cell s (w a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have e6 : s.getReg .x6 + 24#64 = w (a + 24) := by rw [h6]; exact bv_ofNat_add _ 24
  have e28 : s.getReg .x28 + 24#64 = w (b + 24) := by rw [h28]; exact bv_ofNat_add _ 24
  have run := symRun_sound scatTurnBlock hc.scatLoopAt s hp (by
    simp only [Result.obligs,scatTurnBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h6,h28,
      BitVec.add_zero,w,bv_ofNat_add]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply accessValid_of_align8 <;> omega)
  let t := scatTurnBlock.res.toState s
  have mem (p : Word) : t.getMem p =
      if p = w b + 16#64 then s.getMem (w a + 16#64) else
      if p = w b + 8#64 then s.getMem (w a + 8#64) else
      if p = w b then s.getMem (w a) else s.getMem p := by
    simp only [t,Result.toState_getMem,scatTurnBlock.res,memEval,Addr.eval,E.eval,h6,h28,BitVec.add_zero]
    rfl
  refine ⟨t,run,?_,e6,e28,SymState.regsPreserved rfl s _,?_,?_⟩
  · have eq : w (a + 24) = w stop ↔ a + 24 = stop := by
      rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    simp only [t,Result.toState_pc,scatTurnBlock.res,E.eval,BinOp.eval,CmpOp.eval,e6,h25,
      bne_iff_ne,ne_eq,eq,ite_not]
  · intro p hp
    have out := hp _ (List.mem_cons_self ..)
    have ne (k : Nat) (hk : k ≤ 16) : p ≠ w b + w k := by
      intro e; rw [e,w,w,bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)] at out; omega
    rw [mem, if_neg (ne 16 (by decide)), if_neg (ne 8 (by decide)), if_neg (by simpa [w] using ne 0 (by decide))]
  · have ne08 : w b ≠ w b + 8#64 := by intro e; have := congrArg BitVec.toNat e; simp [w,bv_ofNat_add] at this; omega
    have ne016 : w b ≠ w b + 16#64 := by intro e; have := congrArg BitVec.toNat e; simp [w,bv_ofNat_add] at this; omega
    have ne816 : w b + 8#64 ≠ w b + 16#64 := by intro e; have := congrArg BitVec.toNat e; simp [w,bv_ofNat_add] at this; omega
    simp only [Ntt.cell,mem,ne08,ne016,ne816,ite_false,ite_true]

private theorem scat_loop (hc : Placed im) :
    ∀ n {a b : Nat} {s : MachineState}, s.pc = 0x37e8#64 →
      a % 8 = 0 → b % 8 = 0 → a + 24 * (n + 1) ≤ b → b + 24 * (n + 1) ≤ MEMORY_BYTES →
      s.getReg .x6 = w a → s.getReg .x28 = w b → s.getReg .x25 = w (a + 24 * (n + 1)) →
      ∃ t, Steps im s (9 * (n + 1)) (9 * (n + 1)) t ∧ t.pc = 0x380c#64 ∧
        RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(b, b + 24 * (n + 1))] s t ∧
        ∀ i < n + 1, Ntt.cell t (w (b + 24 * i)) = Ntt.cell s (w (a + 24 * i)) := by
  intro n
  induction n with
  | zero =>
    intro a b s hp ha hb hsep hdst h6 h28 h25
    obtain ⟨t,st,pt,_,_,rg,mm,cp⟩ := scat_turn hc hp ha hb (by omega) (by omega) (by omega) h6 h28 h25
    rw [if_pos (by omega)] at pt
    refine ⟨t,st,pt,rg,mm,fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact cp
  | succ n ih =>
    intro a b s hp ha hb hsep hdst h6 h28 h25
    obtain ⟨u,su,pu,u6,u28,rg,mm,cp⟩ := scat_turn hc hp ha hb (by omega) (by omega) (by omega) h6 h28 h25
    rw [if_neg (by omega)] at pu
    have u25 : u.getReg .x25 = w (a + 24 + 24 * (n + 1)) := by
      rw [rg .x25 (by decide), h25]; congr 1; omega
    obtain ⟨t,ut,pt,rg2,mm2,cp2⟩ := ih pu (by omega) (by omega) (by omega) (by omega) u6 u28 u25
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    refine ⟨t,(su.trans ut).of_eq (by omega) (by omega),pt,rg.trans rg2 (by decide) (by decide),?_,?_⟩
    · intro p hp
      have out := hp _ (List.mem_cons_self ..)
      exact (mm2 p (by simp; omega)).trans (mm p (by simp; omega))
    · rintro (_|i) hi
      · have k0 : Ntt.cell t (w b) = Ntt.cell u (w b) := by
          apply Ntt.cell_preserved (by omega) mm2
          simp
        exact k0.trans cp
      · rw [show b + 24 * (i + 1) = b + 24 + 24 * i by omega,
            show a + 24 * (i + 1) = a + 24 + 24 * i by omega, cp2 i (by omega)]
        apply Ntt.cell_preserved (by omega) mm
        simp; omega

theorem scatter (hc : Placed im) (hj : j < cosets l) (hp : s.pc = 0x37e8#64)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x25 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = 0x380c#64 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := scat_loop hc (size l - 1) (a := 0x48000) (b := dst l j) hp
    (by decide) (by unfold dst; omega) (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
    src out (by rw [eq]; exact stop)
  rw [eq] at run
  exact run

theorem coset_run (hc : Placed im) (addr : Keygen.Table ro) (hret : retPC.toNat < 2^15)
    (hj : j < cosets l) (h : State l retPC ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+24)) t ∧
      MemEqOutside frame s t ∧ State l retPC ro X (j+1) sp t := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.base h.idx hret (by omega)
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bx25,bm,inp,cur⟩ := transform_start_run_x25 hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show (0x37d0#64 : Word) &&& ~~~1#64 = 0x37d0#64 by decide] at bp
  have bj : b.getReg .x7 = packState l retPC j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bj bx25 hret (by omega)
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset hc vp
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hret hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have rbound := room hj
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    simp only [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have fr : MemEqOutside frame s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [frame,dst,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      unfold dst at rbound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 10 + Ntt.transformCycles l j + 9 + 9*size l + 5 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply fr
    have := addr.above
    simp [frame]; omega
  · intro i
    apply (inp i).keep
    intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,TreeField.coefBase,dst]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega

def elapsed (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed l n + ((if n = 0 then (![347408,774629,347133,348358] : Fin 4 → Nat) l
      else (![387275,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+24))

theorem cosets_run (hc : Placed im) (addr : Keygen.Table ro) (hret : retPC.toNat < 2^15)
    (init : State l retPC ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l retPC ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hret hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]

theorem reset_run (hc : Placed im) (hp : s.pc = 0x3798#64)
    (reg : s.getReg .x3 = w ro) (h27 : s.getReg .x27 = pVal l) (h30 : s.getReg .x30 = retPC)
    (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (htCoefs l) X)) :
    ∃ t, Steps im s 4 4 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l retPC ro X 0 (s.getReg .x2) t := by
  have run := symRun_sound pro2Block hc.pro2At s hp trivial
  let t := pro2Block.res.toState s
  have mem : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x7eq : t.getReg .x7 = packState l retPC 0 := by
    simp only [t,Result.toState_getReg,pro2Block.res,RegFile.get,E.eval,BinOp.eval,h27,h30,packState,
      show w 0 = 0#64 from rfl, BitVec.or_zero]
    rfl
  refine ⟨t,run,mem,?_,rfl,x7eq,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h

def afterCost (l : Fin 4) := TreeField.conversionCyclesS l + 1 + 4 + elapsed l (cosets l) + 3

theorem convert_cosets (hc : Placed im) (addr : Keygen.Table ro)
    (hp : s.pc = 0x1484#64) (ra : s.getReg .x1 = 0x3798#64) (reg : s.getReg .x3 = w ro)
    (h12 : s.getReg .x12 = w (TreeField.rawBase + 32 * TreeField.prfCalls l))
    (h23 : s.getReg .x23 = w (TreeField.coefficients l))
    (h27 : s.getReg .x27 = pVal l) (h30 : s.getReg .x30 = retPC)
    (hret : retPC.toNat < 2^15) (hal : retPC &&& ~~~1#64 = retPC)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      t.pc = retPC ∧ t.getReg .x2 = s.getReg .x2 ∧
      StartsAt l (S2795.joinAns as) (cosets l) t := by
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := answers.convert_shared l hc.fixed hc.sharedDigit hp h12 h23 len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ra,show (0x3798#64 : Word) &&& ~~~1#64 = 0x3798#64 by decide] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine bm p ?_
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans reg
  have x27 : b.getReg .x27 = pVal l := (br _ (by decide)).trans h27
  have x30 : b.getReg .x30 = retPC := (br _ (by decide)).trans h30
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC 0x3798#64) hc rfl x3 x27 x30 d' coeff
  have stack : (b.setPC 0x3798#64).getReg .x2 = s.getReg .x2 := br .x2 (by decide)
  rw [stack] at init
  obtain ⟨v,n,uv,vm,st⟩ := cosets_run hc addr hret init _ le_rfl
  have cEpi : CodeAt im 0x3820#64 (epilogue.take 2) := by
    simpa only [List.drop_zero] using (show CodeAt im 0x3820#64 _ from CodeAt.sub hc.epiAt 0 2 (by decide))
  have cJalr : CodeAt im 0x3828#64 [0x000f0067#32] := CodeAt.sub hc.epiAt 2 1 (by decide)
  have sepi := symRun_sound epiBlock cEpi v (st.pos.trans (if_pos rfl)) trivial
  let v1 := epiBlock.res.toState v
  have v1_30 : v1.getReg .x30 = retPC := by
    simp only [v1,Result.toState_getReg,epiBlock.res,RegFile.get,E.eval,BinOp.eval,st.idx]
    exact packState_ret l hret (by fin_cases l <;> decide)
  have hfetch : fetch im v1 = some (.base (.JALR .x0 .x30 0#12)) :=
    (CodeAt.fetch_at cJalr 0 0x000f0067#32 rfl v1 rfl).trans rfl
  have sret : Steps im v1 1 1 (v1.setPC retPC) := by
    refine Steps.step hfetch ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12,v1_30]
    exact congrArg v1.setPC hal
  let t := v1.setPC retPC
  have mt : ∀ a, t.getMem a = v.getMem a := fun a => SymState.memEq_of_nil rfl v _ a
  refine ⟨t,_,((((ab.trans back).trans bu).trans uv).trans (sepi.trans sret)).of_eq rfl (by simp only [epiBlock.res,afterCost]),
    fun p h => (mt p).trans ((vm p h).trans ((um p).trans (sub p h))),rfl,st.stack,?_⟩
  intro x hx
  have old := st.starts x hx
  unfold NodeAt at old ⊢
  simp only [mt]
  exact old

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

def cycles (l : Fin 4) := stubSteps l + 8 + (14 + 135*TreeField.prfCalls l) + afterCost l

theorem prices (l : Fin 4) :
    cycles l = (![16192194,55671995,15518859,17317165] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,stubSteps,TreeField.conversionCyclesS]
  fin_cases l <;> decide

def steps (l : Fin 4) := stubSteps l + 8 + (14 + 6*TreeField.prfCalls l) + afterCost l

def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)

theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (htCoefs l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]

theorem starts_run (hc : Placed im) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (h30 : l.val < 3 → s.getReg .x30 = retPC)
    (hret : (if l.val = 3 then 0x30c0#64 else retPC).toNat < 2^15)
    (hal : (if l.val = 3 then 0x30c0#64 else retPC) &&& ~~~1#64 = (if l.val = 3 then 0x30c0#64 else retPC))
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = (if l.val = 3 then 0x30c0#64 else retPC) ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside frame s t ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,x23,x27,x30,ar,am⟩ := launch_run hc l hp
  have a30 : a.getReg .x30 = (if l.val = 3 then 0x30c0#64 else retPC) := by
    rw [x30]; split_ifs with h
    · rfl
    · exact h30 (by have := l.isLt; omega)
  have main := TreeField.prf_runS hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,b12,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,tp,tsp,st⟩ := convert_cosets hc addr bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) b12
    ((br _ (by decide)).trans x23) ((br _ (by decide)).trans x27) ((br _ (by decide)).trans a30)
    hret hal data ans len
  rw [totalEq,costEq,csEq]
  exact ⟨n,afterCost l,t,ordinary_bound bt,bt,tp,
    tsp.trans ((br _ (by decide)).trans (ar _ (by decide))),
    fun p h => (tm p h).trans (f p h),matrix st,rfl,by simp [ExecCost.add,TreeField.prfCost],
    by simp [ExecCost.add,TreeField.prfCost]⟩

theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (hs : CodeAt (convertImage body extra) 0x3744 stubs)
    (hsub : CodeAt (convertImage body extra) 0x3778 startsSub) :
    Placed (convertImage body extra) := by
  obtain ⟨s0,q⟩ := Fold91.split_code hs
  obtain ⟨s1,q⟩ := Fold91.split_code q
  obtain ⟨s2,s3⟩ := Fold91.split_code q
  obtain ⟨p1,q⟩ := Fold91.split_code hsub
  obtain ⟨p2,q⟩ := Fold91.split_code q
  obtain ⟨nc,q⟩ := Fold91.split_code q
  obtain ⟨sp,q⟩ := Fold91.split_code q
  obtain ⟨sl,q⟩ := Fold91.split_code q
  obtain ⟨cn,ep⟩ := Fold91.split_code q
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefConvert_init body extra,coefConvert_digits body extra,coefConvert_ret body extra,
    fun l => ?_,p1,p2,nc,sp,sl,cn,ep⟩
  fin_cases l
  · exact s0
  · exact s1
  · exact s2
  · exact s3

theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 74624+extra.length+1728+32+50032 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append,List.length_replicate,Ntt.data_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
    omega
  simp only [dataBase,len,MEMORY_BYTES]
  exact ⟨⟨by omega,by omega,by unfold MEMORY_BYTES; omega⟩,by omega⟩

theorem ntt_data (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read

open Sr.UO.Retry
open Sr.Packed

theorem top_scatter (hc : Placed im)
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3) := by
  refine (starts_run (l := 3) (retPC := 0x30c0#64) hc addr d hp base 0 tr
    (fun h => absurd h (by decide)) (by decide) (by decide) seed lo hi).conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  refine ⟨pos,stack,?_,?_,?_,?_,?_,blocks.le⟩
  · intro p out
    apply fr
    simp [SFit.treeFrame,frame] at out ⊢
    omega
  · intro i hi c hc
    have cell := st i hi c hc
    change NodeAt t (w (Fold91.Trace.TopLoop.src i+24*c)) _
    rw [show Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i by
      change 0x50000+528*i = 0x50000+24*(i*22); omega]
    exact cell
  · intro i hi
    rw [verifyData_length] at hi
    refine (fr _ ?_).trans (tables i (by rwa [verifyData_length]))
    simp only [frame,RO_FOLD_ODD,bv_ofNat_toNat_of_lt (by omega : 0xff3c90+8*i < 2^64)]
    simp; omega
  · intro i hi
    refine (fr _ ?_).trans (book i hi)
    change 8*i < 864 at hi
    rw [show Lower.addr 3 = 0xff3250 from rfl,bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  · rw [cyc,prices]
    decide

def drivers (moved rest : List (BitVec 32)) :=
  stubs ++ (startsSub ++ (Setup.descFillSub ++ (prepSyn2p1 ++
    (((moved ++ List.replicate 51 19).take 51) ++ rest))))

def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xe09ff06f#32]
abbrev bootJump := 0x2850106f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  rest : List (BitVec 32)
  extra : List Byte
  moved : List (BitVec 32) := []

namespace Parts
variable (p : Parts)

def batchTail := [0x2240006f#32] ++ drivers p.moved (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail)
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra

def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))

def leading := (((p.extra ++ Lower.books) ++ fTables) ++ offerBytes)

def image := DpBoot.program p.runtime p.leading

theorem leading_suffix : p.suffix = p.leading ++ FoldStream.dst ++ DpBoot.tables ++ DpBoot.fixedTail := by
  rw [suffix,leading,DpBoot.original,DpBoot.folds,FoldStream.dst]
  simp only [List.append_assoc]

def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0ec0106f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))

theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl

structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  limit : 140148+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES
  words : p.rest.length = 1798
  empty : p.extra.length = 0
  movedLe : p.moved.length ≤ 51
  /-- Yukon R-h2 + P6a + P6c: `Lz.bR1` at 0x42bc (rest 598..), `Lz.bR2` at 0x4b78 (rest 1157..). -/
  r1 : (p.rest.drop 598).take 30 = Lz.bR1
  r2 : (p.rest.drop 1157).take 14 = Lz.bR2
  /-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): `Lz.bP` is rest words 482.. (0x40ec). -/
  r3 : (p.rest.drop 482).take 10 = Lz.bP
  /-- Yukon R3B (ours): the shared buffer init (with its `ret`) is rest words 1313.. (0x4de8). -/
  r4 : (p.rest.drop 1313).take 20 = ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole
  /-- Yukon P5a (ours): `leftBodyP5` (`0x3f9c`, 22w) and `ownerHoleC` (`0x3a6c`, 29w) in `p.rest`. -/
  r5 : (p.rest.drop 398).take 22 = Sr.TopE.Select.leftBodyP5
  r6 : (p.rest.drop 66).take 29 = Sr.TopE.Select.Fallback.C18.ownerHoleC
  /-- Yukon P6a (ours): `childPairSub` (`0x4b14`), `packSub` (`0x3e20`), hoisted `batchBuildCodeK6` (`0x3ba0`), `ownerBLV0` (`0x3e58`). -/
  r7 : (p.rest.drop 1132).take 25 = Sr.Packed.childPairSub
  r8 : (p.rest.drop 303).take 14 = Sr.Packed.packSub
  r9 : (p.rest.drop 143).take 20 = Sr.TopE.Select.batchBuildCodeK6 ++ [0x00100313#32,0xa6640ee3#32]
  r10 : (p.rest.drop 317).take 9 = Sr.TopE.Select.Fallback.ownerBLV0

theorem length : p.tail.length = 336+p.rest.length := by
  have hm : ((p.moved ++ List.replicate 51 19).take 51).length = 51 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  simp only [tail,Lower.route,Sr.TopE.Select.codeW_length,batchTail,drivers,List.length_append,
    List.length_cons,List.length_nil,hm,show stubs.length = 13 from rfl,
    show startsSub.length = 45 from rfl,show Setup.descFillSub.length = 16 from rfl,
    show prepSyn2p1.length = 7 from rfl,show boot.length = 4 from rfl]
  omega

theorem runtime_size (h : p.Fits) :
    p.runtime.byteSize = 140148+4*p.rest.length+p.extra.length := by
  rw [runtime,Lower.size _ _ _ _ _ _ _ h.space,p.length]
  omega

theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2754⟩ layout69 := by
  apply Lower.valid _ _ _ _ _ _ _ h.space h.small h.align
  rw [p.length]
  have := h.limit
  omega

theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length%16 = 0 := by
  rw [List.length_append,Lower.books_length]
  have := h.small
  have := h.align
  omega

structure LinkAt (im : Image) : Prop where
  lower : Lower.At im 0x3500
  route : CodeAt im 0x3424 p.tail
  picker : CodeAt im 0x3428 (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail)
  children : CodeAt im 0x3740 [0x2240006f#32]
  transform : Placed im
  descFill : CodeAt im 0x382c Setup.descFillSub
  syn2p1 : CodeAt im 0x386c prepSyn2p1
  moved : CodeAt im 0x3888 p.moved
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x3954 boot
  rest : CodeAt im 0x3964 p.rest

theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨lower,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space bound
  obtain ⟨_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.runtime 0x3428 (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail) := sel
  -- Yukon R-t1: the selector's body, sort and exit words also serve the lower search's twins check
  obtain ⟨slink,_,_,next⟩ := Sr.TopE.Select.linkW pick
  have inst : Sr.TopE.Select.Link p.runtime 0x3428 ∧ CodeAt p.runtime (0x3428+792) p.batchTail := ⟨slink,next⟩
  -- Yukon R-a: the search and the twins check use the selector's copy of `CODE_sort` (0x3500)
  have lower' : Lower.At p.runtime 0x3500 :=
    ⟨lower.folds, ⟨⟨lower.search.enter, lower.search.body, inst.1.sort⟩, lower.search.retry,
      lower.search.stub, lower.search.tr, lower.search.tr2⟩, lower.init, lower.call, lower.prepBody,
      lower.cache, lower.args, lower.top, lower.walk, lower.hop, lower.miss⟩
  obtain ⟨children,start⟩ := Fold91.split_code next
  change CodeAt p.runtime 0x3744 (drivers p.moved (boot ++ p.rest)) at start
  obtain ⟨hs,q⟩ := Fold91.split_code start
  change CodeAt p.runtime 0x3778 _ at q
  obtain ⟨hsub,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x382c _ at q
  obtain ⟨hdesc,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x386c _ at q
  obtain ⟨hsyn,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3888 _ at q
  obtain ⟨hmv,last⟩ := Fold91.split_code q
  have hmlen : ((p.moved ++ List.replicate 51 19).take 51).length = 51 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  rw [Fold91.next,hmlen] at last
  change CodeAt p.runtime 0x3954 _ at last
  have hmv' : CodeAt p.runtime 0x3888 p.moved := by
    have sub := CodeAt.sub hmv 0 p.moved.length (by rw [hmlen,Nat.zero_add]; exact h.movedLe)
    have e : (((p.moved ++ List.replicate 51 19).take 51).drop 0).take p.moved.length = p.moved := by
      rw [List.drop_zero,List.take_take,Nat.min_eq_left h.movedLe,List.take_left' rfl]
    change CodeAt _ 0x3888 ((((p.moved ++ List.replicate 51 19).take 51).drop 0).take p.moved.length) at sub
    rwa [e] at sub
  obtain ⟨startBoot,rest⟩ := Fold91.split_code last
  change CodeAt p.runtime 0x3964 _ at rest
  refine ⟨lower',route,pick,children,?_,hdesc,hsyn,hmv',entry,startBoot,rest⟩
  rw [p.image_eq]
  exact placed _ _ (p.data_fit h).1 (p.data_fit h).2 hs hsub

theorem lengths (h : p.Fits) :
    p.runtime.code.length = 4447 ∧ p.runtime.data.length = 129552 ∧
    p.suffix.length = 54928 := by
  have ss : p.suffix.length = 54928 := by
    simp only [suffix,List.length_append,h.empty,Lower.books_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
  have dd : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]
    rfl
  have sz := p.runtime_size h
  have n : p.runtime.data.length = 129552 := by
    rw [dd,List.length_append,List.length_append,Ntt.data_length,List.length_replicate,ss]
  refine ⟨?_,n,ss⟩
  rw [Image.byteSize,n,h.words,h.empty] at sz
  exact (show ∀ k : Nat, 4*k+129552 = 140148+4*1798+0 → k = 4447 by intro k; omega) _ sz

theorem leading_length (h : p.Fits) : p.leading.length = 4896 := by
  simp only [leading,List.length_append,h.empty,Lower.books_length,fTables_length,
    show offerBytes.length = 32 from rfl]

private def panel (offset size : Nat) := (List.range size).map (fun i => offset+i)

private theorem panels :
    List.range 1050 = panel 0 84 ++
      panel 84 116 ++
      panel 200 84 ++
      panel 284 108 ++
      panel 392 64 ++
      panel 456 72 ++
      panel 528 80 ++
      panel 608 4 ++
      panel 612 438 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel0 :
    Setup.book 0 = wordsLE ((panel 0 84).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel1 :
    Setup.book 1 = wordsLE ((panel 84 116).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel2 :
    Setup.book 2 = wordsLE ((panel 200 84).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel3 :
    Setup.book 3 = wordsLE ((panel 284 108).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel4 :
    fTable 4 = wordsLE ((panel 392 64).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel5 :
    fTable 5 = wordsLE ((panel 456 72).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel6 :
    fTable 6 = wordsLE ((panel 528 80).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel7 :
    offerBytes = wordsLE ((panel 608 4).map SigWindow.lookup) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
private theorem panel8 :
    FoldStream.dst = wordsLE ((panel 612 438).map SigWindow.lookup) := by
  rw [FoldStream.dst_eq]
  apply congrArg wordsLE
  decide +kernel

private theorem window_correct :
    ((Lower.books ++ fTables) ++ offerBytes) ++ FoldStream.dst = SigWindow.dst := by
  rw [SigWindow.dst_eq,panels,Lower.books,fTables,panel0,panel1,panel2,panel3,panel4,panel5,panel6,panel7,panel8]
  simp only [List.map_append,wordsLE,List.flatMap_append,List.append_assoc]

theorem leading_decode (h : p.Fits) : p.leading ++ FoldStream.dst = SigWindow.dst := by
  rw [leading,List.length_eq_zero_iff.mp h.empty,List.nil_append]
  exact window_correct

theorem base_addrs (h : p.Fits) :
    dataBase p.runtime = 0xfe05f0 ∧ dataBase p.image = 0xfff9f0 ∧
    p.image.data.length = 1552 := by
  have d : p.image.data.length = 1552 := by
    show (LzSg.dataC ++ LzSg.data).length = 1552
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length]
  refine ⟨?_,?_,d⟩
  · rw [dataBase,(p.lengths h).2.1]; rfl
  · rw [dataBase,d]; rfl

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 12148+4*p.rest.length+p.extra.length := by
  have k : p.image.code.length = 4447 :=
    DpBoot.program_length (p.lengths h).1
  rw [Image.byteSize,k,(p.base_addrs h).2.2,h.words,h.empty]

theorem valid (h : p.Fits) : p.image.Valid ⟨2754⟩ layout69 := by
  refine ⟨by rw [p.byteSize h,h.words,h.empty]; decide,?_,by decide⟩
  intro b mem
  simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rw [(p.base_addrs h).2.1] <;> decide

theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : DpBoot.clear a.toNat block.length = true) : CodeAt p.image a block :=
  DpBoot.code_at h lo

theorem lift_hi {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (hi : 0x260c ≤ a.toNat) : CodeAt p.image a block :=
  p.lift_at h (DpBoot.clear_of_ge _ hi)

theorem unrank_tail_at (h : p.Fits) :
    CodeAt p.image 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0ec0106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]
    exact hb
  have ht := wots_tail (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots + BitVec.ofNat 64 (4 * 53) = 0x1e94#64 := by
    decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
    rw [p.image_eq]
    exact ht
  exact p.lift_at hcode (by decide)

/-- Yukon R-w2+: the 4 words after `hlpEmitVar` (0x1ec0) hold twins words 87..89 and `j 0x2680`. -/
theorem unrank_pad_at (h : p.Fits) :
    CodeAt p.image 0x1ec0 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm : (fallbackMid p.scan p.batch).length = 207 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0ec0106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 335 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]
    exact hb
  have ht := wots_pad (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + WOTS_unrank_wots + BitVec.ofNat 64 (4 * 64) = 0x1ec0#64 := by
    decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1ec0 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
    rw [p.image_eq]
    exact ht
  exact p.lift_at hcode (by decide)

theorem old_front (h : p.Fits) : CodeAt p.runtime mainEntry Sr.UO.offerPre := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have body : CodeAt p.runtime mainEntry p.body :=
    main_code p.body (p.extra ++ Lower.books) hb
  have full := CodeAt.sub body 0 Sr.UO.offerPre.length (by simp [Parts.body,wotsBody])
  rw [List.drop_zero,Parts.body,wotsBody,List.take_left] at full
  exact full

theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime) :
    Sr.UO.Retry.Linked p.image := by
  have o := u.offers.1
  have w := o.unrank
  refine ⟨⟨⟨p.lift_at o.init (by decide),p.lift_at o.offer (by decide),
    p.lift_at o.word (by decide),⟨p.lift_at w.divmod_128_64 (by decide),
      p.lift_at w.unrank_wots (by decide),p.lift_at w.unrank_half (by decide)⟩⟩,
      p.lift_at u.offers.2 (by decide)⟩,p.lift_at u.entry (by decide),
    p.lift_at u.chains (by decide),p.lift_at u.d0 (by decide),p.lift_at u.d8 (by decide),p.lift_at u.mid (by decide),
    p.lift_at u.start (by decide),p.lift_at u.stop (by decide),p.lift_at u.ownB1 (by decide),
    p.lift_at u.again (by decide),p.lift_at u.won (by decide),p.lift_at u.lost (by decide),?_⟩
  have front := p.lift_at (p.old_front h) (by decide)
  have hit : CodeAt p.image Sr.UO.hitPC [0x5480006f#32] := CodeAt.sub front 90 1 (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5480006f#32] := CodeAt.sub front 91 1 (by decide)
  intro s
  exact ⟨fun atHit => Sr.UO.Retry.jump hit 0x548 rfl atHit,
    fun atFail => Sr.UO.Retry.jump fail 0x548 rfl atFail⟩

theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x3500) : Lower.At p.image 0x3500 := by
  have f := u.folds
  have q := u.search
  refine ⟨⟨⟨fun l => p.lift_at (f.fold l) ?_,fun l => p.lift_at (f.ret l) ?_,
    p.lift_at f.bank (by decide),p.lift_at f.hole (by decide)⟩,p.lift_at f.flush (by decide),p.lift_at f.done (by decide)⟩,
    ⟨⟨p.lift_at q.enter (by decide),p.lift_at q.body (by decide),p.lift_at q.sort (by decide)⟩,
      p.lift_retry h q.retry,p.lift_at q.stub (by decide),p.lift_at q.tr (by decide),p.lift_at q.tr2 (by decide)⟩,
    p.lift_at u.init (by decide),p.lift_at u.call (by decide),p.lift_at u.prepBody (by decide),
    p.lift_at u.cache (by decide),p.lift_at u.args (by decide),p.lift_at u.top (by decide),
    p.lift_at u.walk (by decide),p.lift_at u.hop (by decide),p.lift_at u.miss (by decide)⟩
  all_goals fin_cases l <;> decide

theorem lift_transform (u : Placed p.runtime) : Placed p.image := by
  refine ⟨p.lift_at u.core (by decide),p.lift_at u.prf (by decide),
    p.lift_at u.fixed (by decide),p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide),fun l => p.lift_at (u.stubAt l) ?_,
    p.lift_at u.pro1At (by decide),p.lift_at u.pro2At (by decide),
    p.lift_at u.nttAt (by decide),p.lift_at u.scatPreAt (by decide),
    p.lift_at u.scatLoopAt (by decide),p.lift_at u.nextAt (by decide),
    p.lift_at u.epiAt (by decide)⟩
  fin_cases l <;> decide

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower,p.lift_hi u.route (by decide),p.lift_hi u.picker (by decide),
    p.lift_at u.children (by decide),p.lift_transform u.transform,
    p.lift_hi u.descFill (by decide),p.lift_hi u.syn2p1 (by decide),
    p.lift_hi u.moved (by decide),p.lift_at u.entry (by decide),p.lift_at u.beginAt (by decide),
    p.lift_hi u.rest (by decide)⟩

/-- Yukon R-t1: the selector's words that the lower search's twins check runs. -/
theorem sel_at (h : p.Fits) : Sr.UO.Retry.Twins.Sel p.image := by
  obtain ⟨link,ret,fail,_⟩ := Sr.TopE.Select.linkW (p.link h).picker
  exact ⟨link,ret,fail⟩

/-- Yukon S-Lb: the cashed words, the first 306 words of the fold hole (`LowerAt.hole`). -/
theorem cash_at (h : p.Fits) : CodeAt p.image 0x2b40 Survive.Link.cashWords :=
  (p.link h).lower.folds.hole

/-- Yukon R-p1, S-Lb: the walk's sp dispatcher at 0x2b40, the first cashed words. -/
theorem disp_at (h : p.Fits) : CodeAt p.image 0x2b40 Sr.Packed.dispCode := by
  have r := CodeAt.sub (p.cash_at h) 0 3 (by decide)
  rw [show (Survive.Link.cashWords.drop 0).take 3 = Sr.Packed.dispCode by decide] at r
  exact r

/-- Yukon P5a (ours): shared `leftBodyP5` (0x3f9c), `indexSubCode` (0x3fbc), `pubSubCode` (0x36e8),
`twinsUnpack` (0x36a4), and relocated `ownerCode` holes (`ownerW`, `ownerC`, `ownerS1`, `ownerS2`). -/
theorem leftBody_at (h : p.Fits) : CodeAt p.image 0x3f9c Sr.TopE.Select.leftBodyP5 := by
  have r := CodeAt.sub (p.link h).rest 398 22 (by have := h.words; omega)
  rw [h.r5] at r; exact r

theorem indexSub_at (h : p.Fits) : CodeAt p.image 0x3fbc Sr.Packed.indexSubCode :=
  CodeAt.sub (p.leftBody_at h) 8 14 (by decide)

theorem twinsUnpack_at (h : p.Fits) : CodeAt p.image 0x36a4 Sr.TopE.Select.twinsUnpack :=
  (p.sel_at h).link.unpack

theorem pubSub_at (h : p.Fits) : CodeAt p.image 0x36e8 Sr.Packed.pubSubCode := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 176 19 (by change _ ≤ 198; decide)

theorem ownerW_at (h : p.Fits) : CodeAt p.image 0x33a4 Sr.C18.ownerHoleW :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 114 28 (by decide)) (by decide)

theorem ownerC_at (h : p.Fits) : CodeAt p.image 0x3a6c Sr.TopE.Select.Fallback.C18.ownerHoleC := by
  have r := CodeAt.sub (p.link h).rest 66 29 (by have := h.words; omega)
  rw [h.r6] at r; exact r

theorem ownerS1_at (h : p.Fits) : CodeAt p.image 0x34b8 Sr.TopE.Select.ownerHoleS1 :=
  CodeAt.sub (p.sel_at h).link.code 36 15 (by decide)

theorem ownerS2_at (h : p.Fits) : CodeAt p.image 0x3734 Sr.TopE.Select.ownerHoleS2 := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 195 3 (by change _ ≤ 198; decide)

/-- Yukon P6a (ours): shared `childPairSub` (`0x4b14`), `packSub` (`0x3e20`), hoisted `batchBuildCodeK6` (`0x3ba0`),
`ownerBLV0` (`0x3e58`), `hashRedSub` (`0x32e0`), `hitSub` (`0x3318`), and relocated twins blocks. -/
theorem childPairSub_at (h : p.Fits) : CodeAt p.image 0x4b14 Sr.Packed.childPairSub := by
  have r := CodeAt.sub (p.link h).rest 1132 25 (by have := h.words; omega)
  rw [h.r7] at r; exact r

theorem packSub_at (h : p.Fits) : CodeAt p.image 0x3e20 Sr.Packed.packSub := by
  have r := CodeAt.sub (p.link h).rest 303 14 (by have := h.words; omega)
  rw [h.r8] at r; exact r

theorem batchBuild_at (h : p.Fits) :
    CodeAt p.image 0x3ba0 (Sr.TopE.Select.batchBuildCodeK6 ++ [0x00100313#32,0xa6640ee3#32]) := by
  have r := CodeAt.sub (p.link h).rest 143 20 (by have := h.words; omega)
  rw [h.r9] at r; exact r

theorem ownerBLV0_at (h : p.Fits) : CodeAt p.image 0x3e58 Sr.TopE.Select.Fallback.ownerBLV0 := by
  have r := CodeAt.sub (p.link h).rest 317 9 (by have := h.words; omega)
  rw [h.r10] at r; exact r

theorem twinsLoop_at (h : p.Fits) : CodeAt p.image 0x32a0 Sr.C18.twinsLoopP6 :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 49 16 (by decide)) (by decide)

theorem hashRedSub_at (h : p.Fits) : CodeAt p.image 0x32e0 Sr.Packed.hashRedSub :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 65 14 (by decide)) (by decide)

theorem hitSub_at (h : p.Fits) : CodeAt p.image 0x3318 Sr.UO.Retry.hitSub :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 79 14 (by decide)) (by decide)

theorem twinsSetup_at (h : p.Fits) : CodeAt p.image 0x3620 Sr.TopE.Select.twinsSetupP6 := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact Sr.C18.code_at_eq (CodeAt.sub pre 126 9 (by change _ ≤ 198; decide)) (by decide)

theorem twinsUp_at (h : p.Fits) : CodeAt p.image 0x3644 Sr.TopE.Select.twinsUpP6 := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact Sr.C18.code_at_eq (CodeAt.sub pre 135 9 (by change _ ≤ 198; decide)) (by decide)

/-- Yukon R-p1, C18, P5a: the walk's put at 0x3350 (words 93..141 of the walk at 0x31dc, xp = 7). -/
theorem put_at (h : p.Fits) : Sr.Packed.PutG p.image 0x3350 0x3388 7 :=
  Sr.C18.put_sg (p.link h).lower.walk (p.link h).lower.search.stub (p.indexSub_at h) (p.pubSub_at h)
    (p.childPairSub_at h) (p.packSub_at h)

/-- Yukon C18: the grid's way into the put (x1 = 0x3388, `j 0x3350`). -/
theorem tr_at (h : p.Fits) : CodeAt p.image 0x26e0 Sr.C18.sgTr :=
  (p.link h).lower.search.tr

theorem hop_at (h : p.Fits) : CodeAt p.image 0x3414 Sr.Packed.hopCode :=
  (p.link h).lower.hop

/-- Yukon R-b0, R-h2: the books generator's three pieces, from the signer's rest words. -/
theorem bgen_at (h : p.Fits) : CodeAt p.image 0x266c Lz.bEnd := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 24 5 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 24).take 5 = Lz.bEnd by decide] at r
  exact r

/-- Yukon R3B (ours): the shared buffer init, called by the top loop's set-up and the leaf callers. -/
theorem init_at (h : p.Fits) : CodeAt p.image
    ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.initPC ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole := by
  have r := CodeAt.sub (p.link h).rest 1313 20 (by have := h.words; omega)
  rw [h.r4] at r
  exact r

theorem bR1_at (h : p.Fits) : CodeAt p.image 0x42bc Lz.bR1 := by
  have r := CodeAt.sub (p.link h).rest 598 30 (by have := h.words; omega)
  rw [h.r1] at r
  exact r

/-- Yukon P6c: shared `ubStoreSub` (0x13e0), `memcpySub` (0x1410), `descFillSub` (0x382c),
`prepSyn2p1` (0x386c), `stripFillSub` (0x2878), and `bMLQuot` (0x1c04). -/
theorem ubStoreSub_at : CodeAt p.image 0x13e0 Link.ubStoreSub := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.ubStoreSub_code (Link.conversions p.body) (p.extra ++ Lower.books)

theorem memcpySub_at : CodeAt p.image 0x1410 Link.memcpySub := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.memcpySub_code (Link.conversions p.body) (p.extra ++ Lower.books)

theorem prepH4_at : CodeAt p.image 0x1428 Link.prepH4 := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.prepH4_code (Link.conversions p.body) (p.extra ++ Lower.books)

theorem prepH3_at (h : p.Fits) : CodeAt p.image 0x20e4 DpBoot.stubPad :=
  DpBoot.prepH3_at (p.lengths h).1

theorem descFillSub_at (h : p.Fits) : CodeAt p.image 0x382c Setup.descFillSub :=
  (p.link h).descFill

theorem prepSyn2p1_at (h : p.Fits) : CodeAt p.image 0x386c prepSyn2p1 :=
  (p.link h).syn2p1

theorem bMLQuot_at (h : p.Fits) : CodeAt p.image 0x1c04 ShrincsGolfCandidate.S2769.Machine.hlpBMLQuot :=
  DpBoot.bMLQuot_at (p.lengths h).1

theorem bR2_at (h : p.Fits) : CodeAt p.image 0x4b78 Lz.bR2 := by
  have r := CodeAt.sub (p.link h).rest 1157 14 (by have := h.words; omega)
  rw [h.r2] at r
  exact r

/-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): the generator's pieces `bP` (0x40ec) and `bL` (0x28b0). -/
theorem bP_at (h : p.Fits) : CodeAt p.image 0x40ec Lz.bP := by
  have r := CodeAt.sub (p.link h).rest 482 10 (by have := h.words; omega)
  rw [h.r3] at r
  exact r

/-- Yukon S-Wb: the 85 words at 0x27dc (grid block, `Lz.bT`, `Lz.rtCode`, nops), bank words 56.. -/
theorem wb_at (h : p.Fits) : CodeAt p.image 0x27dc ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords :=
  ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wb_at (p.link h).lower.folds.bank

theorem stripFillSub_at (h : p.Fits) :
    CodeAt p.image 0x2878 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.stripFillSub := by
  have r := CodeAt.sub (p.wb_at h) 39 13 (by decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords.drop 39).take 13 =
    ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.stripFillSub by decide] at r
  exact r

theorem ownerA1_at (h : p.Fits) : CodeAt p.image 0x27b8 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1 :=
  ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerA1_at (p.link h).lower.folds.bank

theorem ownerA2_at (h : p.Fits) : CodeAt p.image 0x295c ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2 :=
  ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerA2_at (p.link h).lower.folds.bank

theorem rt_at (h : p.Fits) : CodeAt p.image 0x28c4 Lz.rtCode := by
  have r := CodeAt.sub (p.wb_at h) 58 20 (by decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords.drop 58).take 20 = Lz.rtCode by decide] at r
  exact r

theorem bT_at (h : p.Fits) : CodeAt p.image 0x28b0 Lz.bT := by
  have r := CodeAt.sub (p.wb_at h) 53 5 (by decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.wbWords.drop 53).take 5 = Lz.bT by decide] at r
  exact r

theorem lift_guard (u : Sr.UO.Guard.PreBlocks p.runtime) : Sr.UO.Guard.PreBlocks p.image :=
  ⟨p.lift_at u.loop (by decide),p.lift_at u.merge (by decide),p.lift_at u.setup (by decide)⟩

theorem layout (h : p.Fits) : Keygen.Table (dataBase p.runtime) ∧
    dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := by
  rw [p.image_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2

theorem data_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Ntt.data (dataBase p.runtime) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d, loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
    Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩

open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)

theorem read_initial (above : 0x100000 ≤ dataBase im)
    (sz : dataBase im+im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk,msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  have bound : base+im.data.length = 2^24 := sz
  change 0x100000 ≤ base at above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)),?_,?_⟩
  · simp only [c,b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base+8*j)).toNat := by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8*i)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by
      simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)

shrincs_block bootBlock := symRun {} boot 0x3954#64 4

theorem boot_pad (h : p.Fits) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image) :
    DpBoot.Blank (initialState sub .sign (sk,msg)) := by
  intro i li ui
  let a := dataSt (dataBase p.image) p.image.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w (dataBase p.image)) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨_,base,len⟩ := p.base_addrs h
  rw [init]
  let q := w i
  have eq : q.toNat = i := bv_ofNat_toNat_of_lt (by omega)
  change c.getMem q = _
  refine (load_ne b 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  exact load_ne initialMachine (dataBase p.image) _ _ q rfl
    (by rw [base,len]; decide) (.inl (by rw [base]; omega))

theorem boot_gap (h : p.Fits) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image) :
    ∀ q : Word, 0xff2970 ≤ q.toNat → (q.toNat < 0xfff9f0 ∨ 0x1000000 ≤ q.toNat) →
      (initialState sub .sign (sk,msg)).getMem q = 0#64 := by
  intro q lq hq
  let a := dataSt (dataBase p.image) p.image.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w (dataBase p.image)) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨_,base,len⟩ := p.base_addrs h
  rw [init]
  change c.getMem q = _
  refine (load_ne b 48 32 _ q (len_bytes msg) (by decide) (Or.inr (by omega))).trans ?_
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  exact load_ne initialMachine (dataBase p.image) _ _ q rfl
    (by rw [base,len]; decide)
    (hq.elim (fun lt => .inl (by rw [base]; omega)) (fun ge => .inr (by rw [base,len]; omega)))

theorem boot_tail (h : p.Fits) (hp : s.pc = 0x13dc) :
    ∃ t, Steps p.image s 7 7 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have h1 : CodeAt p.runtime 0x13dc#64 [0x4480006f#32] :=
    ⟨by decide,by decide,by decide,⟨Link.ubStoreSub ++ Link.memcpySub ++
      Link.prepH4 ++ TreeField.prfCodeS ++ conversions p.body,rfl⟩⟩
  have first : Steps p.image s 1 1 (s.setPC mainEntry) :=
    Sr.UO.Retry.jump (p.lift_at h1 (by decide)) 0x448 rfl hp
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (p.lift_at (p.old_front h) (by decide)) 0 1 (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x1a84 rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x3954) rfl trivial
  exact ⟨_,((first.trans next).trans last).trans run,rfl,rfl,rfl,rfl,fun _ => rfl⟩

abbrev preSteps := DpBoot.setupSteps + 7
abbrev preCycles := DpBoot.setupCycles + 7
abbrev generated : Nat × Nat := (0xfdf000,0x1000000)

def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) ∧
  RouteTabAt s

theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2.1 i hi),fun i hi => (fr _ ?_).trans (a.2.2.2 i hi)⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega

variable {sub : Submission} {sk : SecretKey} {msg : Message}

def leafBudget (l : Fin 4) (lf : Nat) (cached : Bool) :=
  (Fold91.Trace.Compact.price l (Fold91.Trace.first l lf) (Fold91.row91 l).size).cycles + 1 + 600 +
    if cached then 0 else
      (htN l - 1) * ((Fold91.total l (Fold91.row91 l).size).cycles + 1 + 1024 +
        if l.val % 2 = 0 then 1112 else 922)

theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then SFit.hit l else SFit.fresh l) := by
  rw [prices,leafBudget,Fold91.Trace.active_charge l hl,Fold91.leaf_charge]
  fin_cases l <;> first | contradiction | cases cached <;> decide

theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (h30 : s.getReg .x30 = retPC) (hret : retPC.toNat < 2^15) (hal : retPC &&& ~~~1#64 = retPC) :
    SimRun p.image s (coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = retPC ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have ne3 : l.val ≠ 3 := by omega
  have run := starts_run (retPC := retPC) (p.link h).transform (p.layout h).1 (p.data_at h inp.1).1 hp
    base tree tr (fun _ => h30) (by rw [if_neg ne3]; exact hret) (by rw [if_neg ne3]; exact hal)
    (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  rw [if_neg ne3] at pos
  refine ⟨pos,stack,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
  · intro q hq
    apply fr
    simp [SFit.treeFrame,Lower.searchFrame,frame] at hq ⊢
    omega
  · rw [cyc]
    exact lower_room hl

theorem convert_driver_at : CodeAt p.image 0x1604 (NttBoot.driver 0xcf1ff06f#32) := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_driver p.body (p.extra ++ Lower.books)

/-- The packer's moved callees at 0x156c (Yukon X3). -/
theorem convert_tail_at : CodeAt p.image 0x156c ShrincsGolfCandidate.S2769.Machine.hlpPackTail := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_tail p.body (p.extra ++ Lower.books)

/-- The packer's `seg6` at 0x2550 (Yukon X4a; packer-tail move: Sikloon-btc, submission f21e2a3d). -/
theorem seg6_at (h : p.Fits) : CodeAt p.image 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6 :=
  DpBoot.seg6_at (p.lengths h).1

/-- The two pieces of the packer's last stage (Yukon X4b; packer-tail move: Sikloon-btc, submission f21e2a3d). -/
theorem seg5a_at (h : p.Fits) : CodeAt p.image 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a :=
  DpBoot.seg5a_at (p.lengths h).1

theorem seg5b_at (h : p.Fits) : CodeAt p.image 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b :=
  DpBoot.seg5b_at (p.lengths h).1

/-- The packer's stage 4 (Yukon X7; packer pieces: iwantaname21, submission 733dc9e1). -/
theorem seg45_at (h : p.Fits) : CodeAt p.image 0x1afc ShrincsGolfCandidate.S2769.Machine.hlpSeg45 :=
  DpBoot.seg45_at (p.lengths h).1

/-- Stage 3's dispatch pieces (Yukon X9; packer pieces: iwantaname21, submission 733dc9e1). -/
theorem dispA_at (h : p.Fits) : CodeAt p.image 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA :=
  DpBoot.dispA_at (p.lengths h).1

theorem dispB_at (h : p.Fits) : CodeAt p.image 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB :=
  DpBoot.dispB_at (p.lengths h).1

/-- The header's tail stub and the packer at 0x19dc (Yukon R-b; idea: iwantaname21, submission b2b61243). -/
theorem packStub_at (h : p.Fits) : CodeAt p.image 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub :=
  DpBoot.packStub_at (p.lengths h).1

theorem scatter_initial (h : p.Fits) (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3) := by
  obtain ⟨old,base,len⟩ := p.base_addrs h
  have bound : dataBase p.image+p.image.data.length = MEMORY_BYTES := by
    rw [base,len]; rfl
  obtain ⟨hp,sp,d,lo,hi,key,message⟩ :=
    read_initial (im:=p.image) (by rw [base]; decide) bound sub sk msg lay code
  rw [base] at sp d
  have hcpy : CodeAt p.image 0x1410 (DpBoot.routeCopyCode ++ [0x00008067#32]) := p.memcpySub_at
  obtain ⟨u,m,y,su,hm,hy,up,ur,ud,uroute,um⟩ :=
    DpBoot.startup (im:=p.runtime) (pre:=p.leading) (p.lengths h).1 embeddedAt hcpy (p.bR1_at h) (p.bP_at h) (p.bR2_at h) (p.bgen_at h) (p.bT_at h) (p.rt_at h) p.convert_driver_at
      (p.leading_length h) (p.leading_decode h) hp sp (p.boot_pad h sub sk msg lay code) d
      (p.boot_gap h sub sk msg lay code)
  rw [← p.leading_suffix] at ud
  obtain ⟨a,ua,ap,ar,stack,x18,am⟩ := p.boot_tail h up
  have mem : MemEqOutside [generated] (initialState sub .sign (sk,msg)) a :=
    fun q hq => (am q).trans (um q hq)
  have low (q : Word) (hq : q.toNat < 0x100000) :
      a.getMem q = (initialState sub .sign (sk,msg)).getMem q :=
    mem q (by simp [generated]; omega)
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [old]
    change DataAt (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) _ _
    rw [List.append_assoc]
    exact fun i ii => (am _).trans (ud i ii)
  obtain ⟨ntt,ro,book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by rw [old]; exact ar.trans ur
  have input : p.Inputs a sk msg := by
    refine ⟨data,?_,?_,fun i ii => (am _).trans (uroute i ii)⟩
    · intro i ii
      exact (low _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii)
    · intro i ii
      exact (low _ (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii)
  exact ⟨a,m+7,y+7,su.trans ua,Nat.add_le_add_right hm _,Nat.add_le_add_right hy _,
    stack,input,mem,top_scatter link.transform (p.layout h).1 ntt ro
    (book 3) ap addr x18 _ ((low _ (by decide)).trans lo) ((low _ (by decide)).trans hi)⟩

private theorem keep_frame {frames : List (Nat × Nat)} {a : MachineState}
    (first : MemEqOutside [generated] s a) (last : MemEqOutside frames a t) :
    MemEqOutside (generated :: frames) s t := by
  intro q hq
  apply (last q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
  apply first
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hq _ (List.mem_cons_self ..)

def cacheSteps := preSteps + (steps 3+(12585569+3))

theorem initial_leaves (h : p.Fits) (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x3130 ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+SFit.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,_,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower (p.init_at h) pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,fr⟩,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

open ShrincsGolfCandidate.S2795.Machine.Specs

theorem driver_of_children (h : p.Fits) (hsp : 0xfa0000 ≤ sp.toNat)
    (children : Sr.TopE.Select.Children p.image 0x3428 sp) : Lower.Driver p.image sp :=
  -- Yukon R-t1 + P5a + P6a: the selector's exit dispatchers sit in `Twins.code`, hoisted `batchBuildCodeK6` at `0x3ba0`
  Sr.TopE.Select.signer (p.link h).picker (p.batchBuild_at h) (p.leftBody_at h) (CodeAt.sub (p.link h).lower.search.body 0 3 (by decide))
    (CodeAt.sub (p.link h).lower.search.body 3 3 (by decide)) hsp children

theorem sparseTree_spec (h : p.Fits) (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3428 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+(12585569+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3424 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower (p.descFillSub_at h) (p.init_at h) (p.disp_at h) (p.indexSub_at h) (p.pubSub_at h) (p.childPairSub_at h) (p.packSub_at h) link.route stack pre (by rw [stack]; exact p.driver_of_children h (by decide) children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hm _) ?_
  rintro t z k ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  rw [stack] at picked
  exact ⟨picked,fit,cache,p.inputs_keep h inp fr,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩

end Parts
end ShrincsGolfCandidate.S2769.Machine.Survive.Starts

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Packed Retry
open Retry.Lower (W)
open ShrincsGolfCandidate.S2795.Machine.Specs

theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F+144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,width,lim,_,last⟩ := d.bounds
  simp [Lower.frame,UB,rootRange,Twins.ranges,Twins.cell,stateAddr]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
