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

abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x3744+60*l.val+off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then pc l 56 else pc l 28

def resetCode : List (BitVec 32) := [0x00018413#32,0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2

def launch (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000437#32,0x00140413#32,0x09300993#32,0xc91fd0ef#32],
    [0x00001437#32,0x00140413#32,0x13b00993#32,0xc55fd0ef#32],
    [0x00002437#32,0x00140413#32,0x08d00993#32,0xc19fd0ef#32],
    [0x00003437#32,0x00140413#32,0x0a600993#32,0xbddfd0ef#32]] l

shrincs_block launch0 := symRun {} (launch 0) 0x00003744#64 4
shrincs_block launch1 := symRun {} (launch 1) 0x00003780#64 4
shrincs_block launch2 := symRun {} (launch 2) 0x000037bc#64 4
shrincs_block launch3 := symRun {} (launch 3) 0x000037f8#64 4

def convert (l : Fin 4) : List (BitVec 32) :=
  ![[0xcf1fd0ef#32],
    [0xcc5fd0ef#32],
    [0xc99fd0ef#32],
    [0xc6dfd0ef#32]] l

shrincs_block convert0 := symRun {} (convert 0) 0x00003754#64 1
shrincs_block convert1 := symRun {} (convert 1) 0x00003790#64 1
shrincs_block convert2 := symRun {} (convert 2) 0x000037cc#64 1
shrincs_block convert3 := symRun {} (convert 3) 0x00003808#64 1

def nttArgs (l : Fin 4) : List (BitVec 32) :=
  ![[0x20000513#32,0x12300593#32,0x0cc000ef#32],
    [0x40000513#32,0x27300593#32,0x090000ef#32],
    [0x20000513#32,0x11800593#32,0x054000ef#32],
    [0x20000513#32,0x14900593#32,0x018000ef#32]] l

shrincs_block nttArgs0 := symRun {} (nttArgs 0) 0x00003760#64 3
shrincs_block nttArgs1 := symRun {} (nttArgs 1) 0x0000379c#64 3
shrincs_block nttArgs2 := symRun {} (nttArgs 2) 0x000037d8#64 3
shrincs_block nttArgs3 := symRun {} (nttArgs 3) 0x00003814#64 3

def front : List (BitVec 32) :=
  [0x00038613#32,0x000066b7#32,0xe5868693#32,0x00d406b3#32,0xfc0fd06f#32]

shrincs_block frontBlock := symRun {} front 0x00003834#64 5

def scatArgs (l : Fin 4) : List (BitVec 32) :=
  ![[0x00003e37#32,0x0d8000ef#32],
    [0x00006e37#32,0x09c000ef#32],
    [0x00003e37#32,0x060000ef#32],
    [0x00003e37#32,0x024000ef#32]] l

shrincs_block scatArgs0 := symRun {} (scatArgs 0) 0x0000376c#64 2
shrincs_block scatArgs1 := symRun {} (scatArgs 1) 0x000037a8#64 2
shrincs_block scatArgs2 := symRun {} (scatArgs 2) 0x000037e4#64 2
shrincs_block scatArgs3 := symRun {} (scatArgs 3) 0x00003820#64 2

def scatHead : List (BitVec 32) :=
  [0x00048337#32,0x01c302b3#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32]

shrincs_block scatHeadBlock := symRun {} scatHead 0x00003848#64 5

def scatInc : List (BitVec 32) := [0x00138393#32]
shrincs_block scatIncBlock := symRun {} scatInc 0x00003880#64 1

def scatTail : List (BitVec 32) := scatInc ++ [0x00008067#32]

def loopBack (l : Fin 4) : List (BitVec 32) :=
  ![[0x01500293#32,0xfe5394e3#32],
    [0x01600293#32,0xfe5394e3#32],
    [0x01500293#32,0xfe5394e3#32],
    [0x01200293#32,0xfe5394e3#32]] l

shrincs_block loopBack0 := symRun {} (loopBack 0) 0x00003774#64 2
shrincs_block loopBack1 := symRun {} (loopBack 1) 0x000037b0#64 2
shrincs_block loopBack2 := symRun {} (loopBack 2) 0x000037ec#64 2
shrincs_block loopBack3 := symRun {} (loopBack 3) 0x00003828#64 2

abbrev finishTop := 0x891ff06f#32

def block (l : Fin 4) :=
  launch l ++ (convert l ++ (resetCode ++ (nttArgs l ++ (scatArgs l ++ loopBack l))))

structure Placed (im : Image) (l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCode
  ret : CodeAt im (coefPrfEntry+92) [0x00008067#32]
  conv : CodeAt im (coefConvertEntry l) (TreeField.shortHead l)
  fixed : CodeAt im 0x1484 TreeField.shortInit
  sharedDigit : CodeAt im 0x149c TreeField.conversionDigitCode
  back : CodeAt im 0x1568 [0x00008067#32]
  start : CodeAt im (pc l) (launch l)
  call : CodeAt im (pc l 16) (convert l)
  reset : CodeAt im (pc l 20) resetCode
  arg : CodeAt im (pc l 28) (nttArgs l)
  frontAt : CodeAt im 0x3834 front
  scatCall : CodeAt im (pc l 40) (scatArgs l)
  scatH : CodeAt im 0x3848 scatHead
  move : CodeAt im 0x385c TreeT.Scatter.code
  scatI : CodeAt im 0x3880 scatInc
  scatRet : CodeAt im 0x3884 [0x00008067#32]
  next : CodeAt im (pc l 48) (loopBack l)

variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}

theorem launch_run (hc : Placed im l) (hp : s.pc = pc l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = pc l 16 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      RegsPreserved [.x1,.x8,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound launch0 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch1 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch2 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch3 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem convert_call (hc : Placed im l) (hp : s.pc = pc l 16) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = coefConvertEntry l ∧ t.getReg .x1 = pc l 20 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound convert0 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert1 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert2 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert3 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem ntt_call (hc : Placed im l) (hp : s.pc = pc l 28)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = pc l 40 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset) := by
    rw [base,w,w,bv_ofNat_add]
  have pre : ∃ u, Steps im s 3 3 u ∧ u.pc = 0x3834 ∧ u.getReg .x1 = pc l 40 ∧
      u.getReg .x10 = w (size l) ∧ u.getReg .x11 = w (D l) ∧
      RegsPreserved [.x1,.x10,.x11] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_sound nttArgs0 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound nttArgs1 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound nttArgs2 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound nttArgs3 hc.arg s hp trivial,rfl,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  obtain ⟨u,su,up,u1,u10,u11,ur,um⟩ := pre
  have fr := symRun_sound frontBlock hc.frontAt u up trivial
  let t := frontBlock.res.toState u
  have gr : RegsPreserved [.x12,.x13] u t := SymState.regsPreserved rfl u _
  have gm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  refine ⟨t,su.trans fr,rfl,(gr .x1 (by decide)).trans u1,
    (gr .x10 (by decide)).trans u10,(gr .x11 (by decide)).trans u11,
    (ur .x7 (by decide)).trans idx,?_,
    ur.trans gr (by decide) (by decide),fun a => (gm a).trans (um a)⟩
  change u.getReg .x8 + w Ntt.twiddleOffset = _
  rw [ur .x8 (by decide)]
  exact eq

theorem copy_base (hc : Placed im l) (hp : s.pc = pc l 40) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 7 10 t ∧ t.pc = 0x385c ∧ t.getReg .x1 = pc l 48 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x1,.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : ∃ u, Steps im s 2 2 u ∧ u.pc = 0x3848 ∧ u.getReg .x1 = pc l 48 ∧
      u.getReg .x28 = w (24*size l) ∧ RegsPreserved [.x1,.x28] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_sound scatArgs0 hc.scatCall s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound scatArgs1 hc.scatCall s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound scatArgs2 hc.scatCall s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    · exact ⟨_,symRun_sound scatArgs3 hc.scatCall s hp trivial,rfl,rfl,rfl,
        SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  obtain ⟨u,su,up,u1,u28,ur,um⟩ := pre
  have sh := symRun_sound scatHeadBlock hc.scatH u up trivial
  let t := scatHeadBlock.res.toState u
  have gr : RegsPreserved [.x5,.x6,.x28,.x29] u t := SymState.regsPreserved rfl u _
  have gm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have x5eq : t.getReg .x5 = w (ptr (size l)) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,u28]
    fin_cases l <;> rfl
  have x28eq : t.getReg .x28 = w (dst l j) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,
      ur .x7 (by decide),idx,u28]
    change BitVec.ofNat 64 j * BitVec.ofNat 64 (24*size l) + BitVec.ofNat 64 0x50000 = BitVec.ofNat 64 (dst l j)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1; unfold dst
    rw [Nat.add_comm,Nat.mul_comm j,Nat.mul_assoc]
  refine ⟨t,su.trans sh,rfl,(gr .x1 (by decide)).trans u1,rfl,x5eq,x28eq,
    ur.trans gr (by decide) (by decide),fun a => (gm a).trans (um a)⟩

theorem next_coset (hc : Placed im l) (hp : s.pc = 0x3880) (ra : s.getReg .x1 = pc l 48)
    (idx : s.getReg .x7 = w j) (hj : j < cosets l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]
  have atEnd : s.getReg .x7 + 1#64 = w (cosets l) ↔ j+1 = cosets l := by
    rw [add,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  have s1 := symRun_sound scatIncBlock hc.scatI s hp trivial
  let u := scatIncBlock.res.toState s
  have ur : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u7 : u.getReg .x7 = w (j+1) := add
  have s2 := Steps.of_ret hc.scatRet 0 rfl u rfl
  rw [ur .x1 (by decide),ra,show pc l 48 &&& ~~~1#64 = pc l 48 by fin_cases l <;> rfl] at s2
  let v := u.setPC (pc l 48)
  have pre : Steps im s 2 2 v := s1.trans s2
  have vr : RegsPreserved [.x7] s v := ur
  have vm : ∀ a, v.getMem a = s.getMem a := um
  have v7 : v.getReg .x7 = w (j+1) := u7
  have atEndV : v.getReg .x7 = w (cosets l) ↔ j+1 = cosets l := by
    rw [v7,← add]; exact atEnd
  fin_cases l
  · refine ⟨_,pre.trans (symRun_sound loopBack0 hc.next v rfl trivial),?_,v7,
      vr.trans (SymState.regsPreserved (clob := [.x5]) rfl v _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (vm a)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [loopBack0.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEndV rfl rfl
  · refine ⟨_,pre.trans (symRun_sound loopBack1 hc.next v rfl trivial),?_,v7,
      vr.trans (SymState.regsPreserved (clob := [.x5]) rfl v _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (vm a)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [loopBack1.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEndV rfl rfl
  · refine ⟨_,pre.trans (symRun_sound loopBack2 hc.next v rfl trivial),?_,v7,
      vr.trans (SymState.regsPreserved (clob := [.x5]) rfl v _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (vm a)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [loopBack2.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEndV rfl rfl
  · refine ⟨_,pre.trans (symRun_sound loopBack3 hc.next v rfl trivial),?_,v7,
      vr.trans (SymState.regsPreserved (clob := [.x5]) rfl v _) (by decide) (by decide),
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (vm a)⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [loopBack3.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEndV rfl rfl

abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]

structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = w j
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

theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = 0x385c)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = 0x3880 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show (0x385c : Word) + 36 = 0x3880 by rfl] at run
  exact run

theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+22)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show pc l 40 &&& ~~~1#64 = pc l 40 by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,ura,src,stop,out,ur,um⟩ := copy_base hc bp bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset hc vp ((vr _ (by decide)).trans ura)
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have bound := room hj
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
      unfold dst at bound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 8 + Ntt.transformCycles l j + 10 + 9*size l + 4 = _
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
      else (![387275,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+22))

theorem cosets_run (hc : Placed im l) (addr : Keygen.Table ro)
    (init : State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]

theorem reset_run (hc : Placed im l) (hp : s.pc = pc l 20)
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (htCoefs l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_reloc resetBlock rfl hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetBlock.res.st) rfl s
    (resetBlock.res.pc.eval s + (pc l 20 - 0x1000#64))
  refine ⟨_,run,mem,?_,rfl,rfl,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h

def afterCost (l : Fin 4) := 1+1+TreeField.conversionCycles l+1+2+elapsed l (cosets l)

theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (hp : s.pc = coefPrfEntry+92) (ra : s.getReg .x1 = pc l 16) (reg : s.getReg .x3 = w ro)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  have r := Steps.of_ret hc.ret 0 rfl s (by simpa using hp)
  rw [ra,show pc l 16 &&& ~~~1#64 = pc l 16 by fin_cases l <;> rfl] at r
  obtain ⟨a,sa,ap,ret,ar,am⟩ := convert_call (s := s.setPC (pc l 16)) hc rfl
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_shared l hc.conv hc.fixed hc.sharedDigit ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show pc l 20 &&& ~~~1#64 = pc l 20 by fin_cases l <;> rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC (pc l 20)) hc rfl x3 d' coeff
  have stack : (b.setPC (pc l 20)).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,((((r.trans sa).trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

def cycles (l : Fin 4) := 4 + (17 + 135*TreeField.prfCalls l) + afterCost l

theorem prices (l : Fin 4) :
    cycles l = (![16192149,55671948,15518814,17317125] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl

def steps (l : Fin 4) := 4 + (17 + 6*TreeField.prfCalls l) + afterCost l

def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)

theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (htCoefs l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]

theorem starts_run (hc : Placed im l) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,ar,am⟩ := launch_run hc hp
  have main := TreeField.prf_run hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets hc addr bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) data ans len
  rw [totalEq,costEq,csEq]
  exact ⟨n,afterCost l,t,ordinary_bound bt,bt,st.pos.trans (if_pos rfl),
    st.stack.trans ((br _ (by decide)).trans (ar _ (by decide))),
    fun p h => (tm p h).trans (f p h),matrix st.starts,rfl,by simp [ExecCost.add,TreeField.prfCost],
    by simp [ExecCost.add,TreeField.prfCost]⟩

theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (h : CodeAt (convertImage body extra) (pc l) (block l))
    (hf : CodeAt (convertImage body extra) 0x3834 front)
    (hsh : CodeAt (convertImage body extra) 0x3848 scatHead)
    (hm : CodeAt (convertImage body extra) 0x385c TreeT.Scatter.code)
    (hst : CodeAt (convertImage body extra) 0x3880 scatTail) :
    Placed (convertImage body extra) l := by
  obtain ⟨start,q⟩ := Fold91.split_code h
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨reset,q⟩ := Fold91.split_code q
  obtain ⟨arg,q⟩ := Fold91.split_code q
  obtain ⟨sc,next⟩ := Fold91.split_code q
  obtain ⟨si,sr⟩ := Fold91.split_code hst
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_code body extra l,
    coefConvert_init body extra,coefConvert_digits body extra,coefConvert_ret body extra,
    start,?_,?_,?_,hf,?_,hsh,hm,si,sr,?_⟩
  · fin_cases l <;> exact call
  · fin_cases l <;> exact reset
  · fin_cases l <;> exact arg
  · fin_cases l <;> exact sc
  · fin_cases l <;> exact next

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

shrincs_block topJump := symRun {} [finishTop] 0x3830#64 1

theorem top_scatter (hc : Placed im 3) (jump : CodeAt im (pc 3 56) [finishTop])
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+1) := by
  refine (starts_run hc addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  have run := symRun_sound topJump jump t pos trivial
  refine ⟨1,1,_,le_rfl,run,rfl,stack,?_,?_,?_,?_,?_,blocks.le⟩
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
  · change c.cycles + 1 + 62887064 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide

def drivers (exit : Fin 3 → BitVec 32) (moved rest : List (BitVec 32)) :=
  block 0 ++ ([exit 0] ++ (block 1 ++ ([exit 1] ++ (block 2 ++ ([exit 2] ++
    (block 3 ++ ([finishTop] ++ (front ++ (scatHead ++ (TreeT.Scatter.code ++
      (scatTail ++ (((moved ++ List.replicate 51 19).take 51) ++ rest))))))))))))

def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xe99ff06f#32]
abbrev bootJump := 0x2850106f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exit : Fin 3 → BitVec 32
  rest : List (BitVec 32)
  extra : List Byte
  moved : List (BitVec 32) := []

namespace Parts
variable (p : Parts)

def batchTail := [0x2240006f#32] ++ drivers p.exit p.moved (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail)
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra

def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))

def leading := (((p.extra ++ Lower.books) ++ fTables) ++ offerBytes)

def image := DpBoot.program p.runtime p.leading

theorem leading_suffix : p.suffix = p.leading ++ FoldStream.dst ++ DpBoot.tables ++ DpBoot.fixedTail := by
  rw [suffix,leading,DpBoot.original,DpBoot.folds,FoldStream.dst]
  simp only [List.append_assoc]

def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))

theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl

structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  limit : 140148+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES
  words : p.rest.length = 2013
  empty : p.extra.length = 0
  movedLe : p.moved.length ≤ 51
  /-- Yukon R-h2: its other pieces are rest words 1961.. (0x5698) and 2033.. (0x57b8). -/
  r1 : (p.rest.drop 1869).take 30 = Lz.bR1
  r2 : (p.rest.drop 1941).take 16 = Lz.bR2
  /-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): `Lz.bP` is rest words 574.. (0x40ec, the signer's
  `orderTail` pad) and `Lz.bL` rest words 3057.. (0x28b0, the image end); Yukon RN: only `Lz.bT` is left there. -/
  r3 : (p.rest.drop 482).take 10 = Lz.bP
  /-- Yukon R3B (ours): the shared buffer init (with its `ret`) is rest words 1313.. (0x4de8). -/
  r4 : (p.rest.drop 1313).take 20 = ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole
  /-- Yukon P5a (ours): `leftBodyP5` (`0x3f9c`, 22w) and `ownerHoleC` (`0x3a6c`, 29w) in `p.rest`. -/
  r5 : (p.rest.drop 398).take 22 = Sr.TopE.Select.leftBodyP5
  r6 : (p.rest.drop 66).take 29 = Sr.TopE.Select.Fallback.C18.ownerHoleC

theorem length : p.tail.length = 336+p.rest.length := by
  have n (l : Fin 4) : (block l).length = 14 := by fin_cases l <;> rfl
  have hm : ((p.moved ++ List.replicate 51 19).take 51).length = 51 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  simp only [tail,Lower.route,Sr.TopE.Select.codeW_length,batchTail,drivers,List.length_append,
    List.length_cons,List.length_nil,n,hm,show front.length = 5 from rfl,
    show scatHead.length = 5 from rfl,show TreeT.Scatter.code.length = 9 from rfl,
    show scatTail.length = 2 from rfl,show boot.length = 4 from rfl]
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
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 56) [p.exit l]
  topExit : CodeAt im (pc 3 56) [finishTop]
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
      lower.search.stub, lower.search.tr, lower.search.tr2⟩, lower.init, lower.call, lower.cache, lower.args, lower.top,
      lower.walk, lower.hop, lower.miss⟩
  obtain ⟨children,start⟩ := Fold91.split_code next
  change CodeAt p.runtime 0x3744 (drivers p.exit p.moved (boot ++ p.rest)) at start
  obtain ⟨b0,q⟩ := Fold91.split_code start
  obtain ⟨e0,q⟩ := Fold91.split_code q
  obtain ⟨b1,q⟩ := Fold91.split_code q
  obtain ⟨e1,q⟩ := Fold91.split_code q
  obtain ⟨b2,q⟩ := Fold91.split_code q
  obtain ⟨e2,q⟩ := Fold91.split_code q
  obtain ⟨b3,q⟩ := Fold91.split_code q
  obtain ⟨e3,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3834 _ at q
  obtain ⟨hf,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3848 _ at q
  obtain ⟨hsh,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x385c _ at q
  obtain ⟨hsm,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3880 _ at q
  obtain ⟨hst,q⟩ := Fold91.split_code q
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
  refine ⟨lower',route,pick,children,fun l => ?_,fun l => ?_,e3,hmv',entry,startBoot,rest⟩
  · rw [p.image_eq]
    apply placed _ _ (p.data_fit h).1 (p.data_fit h).2 _ hf hsh hsm hst
    fin_cases l
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  · fin_cases l
    · exact e0
    · exact e1
    · exact e2

theorem lengths (h : p.Fits) :
    p.runtime.code.length = 4662 ∧ p.runtime.data.length = 129552 ∧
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
  exact (show ∀ k : Nat, 4*k+129552 = 140148+4*2013+0 → k = 4662 by intro k; omega) _ sz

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
    dataBase p.runtime = 0xfe05f0 ∧ dataBase p.image = 0xfff9e0 ∧
    p.image.data.length = 1568 := by
  have d : p.image.data.length = 1568 := by
    show (LzSg.dataC ++ LzSg.data).length = 1568
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length]
  refine ⟨?_,?_,d⟩
  · rw [dataBase,(p.lengths h).2.1]; rfl
  · rw [dataBase,d]; rfl

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 12164+4*p.rest.length+p.extra.length := by
  have k : p.image.code.length = 4662 :=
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
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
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
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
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
    p.lift_at u.start (by decide),p.lift_at u.stop (by decide),p.lift_at u.hit (by decide),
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
    p.lift_at u.init (by decide),p.lift_at u.call (by decide),p.lift_at u.cache (by decide),
    p.lift_at u.args (by decide),p.lift_at u.top (by decide),p.lift_at u.walk (by decide),
    p.lift_at u.hop (by decide),p.lift_at u.miss (by decide)⟩
  all_goals fin_cases l <;> decide

theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l := by
  refine ⟨p.lift_at u.core (by decide),p.lift_at u.prf (by decide),p.lift_at u.ret (by decide),
    p.lift_at u.conv ?_,p.lift_at u.fixed (by decide),p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide),p.lift_at u.start ?_,p.lift_at u.call ?_,
    p.lift_at u.reset ?_,p.lift_at u.arg ?_,p.lift_at u.frontAt (by decide),
    p.lift_at u.scatCall ?_,p.lift_at u.scatH (by decide),p.lift_at u.move (by decide),
    p.lift_at u.scatI (by decide),p.lift_at u.scatRet (by decide),p.lift_at u.next ?_⟩
  all_goals fin_cases l <;> decide

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower,p.lift_hi u.route (by decide),p.lift_hi u.picker (by decide),
    p.lift_at u.children (by decide),fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_hi (u.lowerExit l) ?_,p.lift_at u.topExit (by decide),
    p.lift_hi u.moved (by decide),p.lift_at u.entry (by decide),p.lift_at u.beginAt (by decide),
    p.lift_hi u.rest (by decide)⟩
  fin_cases l <;> decide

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

/-- Yukon R-p1, C18, P5a: the walk's put at 0x3350 (words 93..141 of the walk at 0x31dc, xp = 7). -/
theorem put_at (h : p.Fits) : Sr.Packed.PutG p.image 0x3350 0x3388 7 :=
  Sr.C18.put_sg (p.link h).lower.walk (p.link h).lower.search.stub (p.indexSub_at h) (p.pubSub_at h)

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

theorem bR1_at (h : p.Fits) : CodeAt p.image 0x5698 Lz.bR1 := by
  have r := CodeAt.sub (p.link h).rest 1869 30 (by have := h.words; omega)
  rw [h.r1] at r
  exact r

theorem bR2_at (h : p.Fits) : CodeAt p.image 0x57b8 Lz.bR2 := by
  have r := CodeAt.sub (p.link h).rest 1941 16 (by have := h.words; omega)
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
    ∀ q : Word, 0xff2970 ≤ q.toNat → (q.toNat < 0xfff9e0 ∨ 0x1000000 ≤ q.toNat) →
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
    ∃ t, Steps p.image s 8 8 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have h1 : CodeAt p.runtime 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide,by decide,by decide,⟨TreeField.prfCode ++ (0x00008067#32 :: conversions p.body),rfl⟩⟩
  have h2 : CodeAt p.runtime bodyEntry [0x3e40006f#32] :=
    ⟨by decide,by decide,by decide,⟨(conversions p.body).tail,rfl⟩⟩
  have a := Sr.UO.Retry.jump (p.lift_at h1 (by decide)) 100 rfl hp
  have b := Sr.UO.Retry.jump (s:=s.setPC bodyEntry) (p.lift_at h2 (by decide)) 996 rfl rfl
  have first : Steps p.image s 2 2 (s.setPC mainEntry) := a.trans b
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (p.lift_at (p.old_front h) (by decide)) 0 1 (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x1a84 rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x3954) rfl trivial
  exact ⟨_,((first.trans next).trans last).trans run,rfl,rfl,rfl,rfl,fun _ => rfl⟩

abbrev preSteps := DpBoot.setupSteps + 8
abbrev preCycles := DpBoot.setupCycles + 8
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
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have run := starts_run ((p.link h).transform l) (p.layout h).1 (p.data_at h inp.1).1 hp
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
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
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  obtain ⟨old,base,len⟩ := p.base_addrs h
  have bound : dataBase p.image+p.image.data.length = MEMORY_BYTES := by
    rw [base,len]; rfl
  obtain ⟨hp,sp,d,lo,hi,key,message⟩ :=
    read_initial (im:=p.image) (by rw [base]; decide) bound sub sk msg lay code
  rw [base] at sp d
  obtain ⟨u,m,y,su,hm,hy,up,ur,ud,uroute,um⟩ :=
    DpBoot.startup (im:=p.runtime) (pre:=p.leading) (p.lengths h).1 embeddedAt (p.bR1_at h) (p.bP_at h) (p.bR2_at h) (p.bgen_at h) (p.bT_at h) (p.rt_at h) p.convert_driver_at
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
  exact ⟨a,m+8,y+8,su.trans ua,Nat.add_le_add_right hm _,Nat.add_le_add_right hy _,
    stack,input,mem,top_scatter (link.transform 3) link.topExit (p.layout h).1 ntt ro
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

def cacheSteps := preSteps + (steps 3+1+(12585569+3))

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
  -- Yukon R-t1 + P5a: the selector's exit dispatchers sit in the lower copy's old words (`Twins.code`)
  Sr.TopE.Select.signer (p.link h).picker (p.leftBody_at h) (CodeAt.sub (p.link h).lower.search.body 0 3 (by decide))
    (CodeAt.sub (p.link h).lower.search.body 3 3 (by decide)) hsp children

theorem sparseTree_spec (h : p.Fits) (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3428 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+1+(12585569+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3424 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h embeddedAt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower (p.init_at h) (p.disp_at h) (p.indexSub_at h) (p.pubSub_at h) link.route stack pre (by rw [stack]; exact p.driver_of_children h (by decide) children)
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
