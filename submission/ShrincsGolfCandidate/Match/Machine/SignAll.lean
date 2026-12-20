-- Modified 2026-12-19 (Yukon, signer 2B): signer cycle bound 63,077,839,544 (the walk pair's trace step).
-- Modified 2026-12-19 (Yukon, keygen+signer K1L): keygen 6,980 -> 6,656 bytes (1,606 code words + 232 data bytes); total 40,240 -> 39,916.
-- Modified 2026-12-19 (Yukon, signer M1): signer 24,104 bytes, total 40,881 (leaf chain loop; grid, twins, finish and paths in the freed words: `Blocks.hm`).
-- Modified 2026-12-19 (Yukon, verify VS): total 248 bytes lower (verifier 9,404 -> 9,156).
-- Modified 2026-12-19 (Yukon, verify VT): total 228 bytes lower (verifier 9,632 -> 9,404).
-- Modified 2026-12-19 (Yukon, keygen KD): keygen 7,145 -> 6,980 bytes (1,687 code words + 232 data bytes); total 42,009 -> 41,844.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, signer D): signer 25,232 bytes, total 42,081 (Guard hash calls share the owner's copies).
-- Modified 2026-12-19 (Yukon, verify T2): total 332 bytes lower (verifier 9,964 -> 9,632).
-- Modified 2026-12-19 (Yukon, verify L): verifier 9,964 bytes (352 fewer).
-- Modified 2026-12-19 (Yukon, signer G): signer 25,344 bytes, total 42,877 (generators in dead holes); `guard_blocks` has no 0x2414 fact.
-- Modified 2026-12-19 (Yukon, verify V2): verifier 10,316 bytes (68 fewer).
-- Modified 2026-12-19 (Yukon, verify V1): verifier 10,384 bytes (60 fewer).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-19 (Yukon, signer K): signer 25,556 bytes, total 43,305 (books generated at start-up).
-- Modified 2026-12-18 (Yukon, signer S): signer 26,032 bytes, total 43,781 bytes; the chains block is `Blocks.hw`.
-- Modified 2026-12-18 (Yukon, signer C): signer 26,400 bytes, total 44,149 (F tables generated at start-up).
-- Modified 2026-12-18 (Yukon, signer B): the header is placed at 0x19dc (`hdr` ties it to `DpBoot.hdrWords`, `header_words`); signer 26,556 bytes, total 44,305.
-- Modified 2026-12-18 (Yukon, signer A): signer 26,832 bytes, total 44,581.
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): keygen 7,305 (M7's keygen with RKursatV's five keygen cuts; his header lines of them follow), signer 27,132 (M7: iwantaname21's PR 1027 with stage 4's limb zeroing at 0x15dc), verifier 10,444 (RKursatV's PR 1029, merge M8 line below), total 44,881 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): keygen 7,337 and signer 27,132 (M7: iwantaname21's PR 1027 with stage 4's limb zeroing at 0x15dc), verifier 10,444 (RKursatV's PR 1029; its three header lines follow), total 44,913 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): verifier 10,444 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify tramp): verifier 10,468 bytes (24 fewer).
-- Modified 2026-12-18 (Yukon, verify foldhole): verifier 10,492 bytes (36 fewer).
-- Modified 2026-12-18 (Yukon, merge M5: stage 4's limb zeroing moved into the dead NOP pad at 0x15dc, on iwantaname21's PR 1027 (733dc9e1), with hashsmasher420's gen-in-holes machinery from PR 1017 (dff842df)): signer 27,132 bytes, total 44,977 bytes (keygen 7,337 and verifier 10,508 as in PR 1027).
-- Modified 2026-12-18 (Yukon, verifier and keygen cuts on the packer-tail signer): the signer above with bruce-104's verifier from PR 1025 (17d518c3; 10,508 bytes) and YBHM056's keygen decoder from PR 1024 (4c9c375c) in the fall-through stage (7,337 bytes); total 7,337 + 27,156 + 10,508 = 45,001 bytes.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline start-up and dictionary base fold on PR 1022): keygen 7,365 + sign 27,756 + verify 10,520 = 45,641 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): the signer image is 27,756 bytes, the total 45,665.
-- Modified 2026-12-18 (Yukon, R1: packer route table): the signer image is 28112 bytes, the total 46021.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): signer 28,492 bytes; total 46,401; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): total 46,513 bytes; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P5 = Y5 on PR 1016: verifier fold dictionary nibble code): total 46,713 bytes; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): total 46,897 bytes; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): total 46,937 bytes; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): total 47,001 bytes; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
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

/-! Composition for the scheduled signer. The three program proofs share
one image family. The sign branch needs proofs for each linked helper. -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
open ShrincsGolf OracleComp OracleSpec
set_option maxRecDepth 8000

variable (b : Blocks)

open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)

/-- The two query lists agree in order, including repeated calls on a win
and every rejected offer. This follows before any cost comparison. -/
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

theorem sign_byteSize : (Keygen.images69 b.parts.image .sign).byteSize = 23452 :=
  b.size

theorem sign_cycles (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h
      ((Top.sub69 layout69 (Keygen.images69 b.parts.image)).run .sign input)).cycles ≤ 63077839544 :=
  (b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl).cycles_le h input

theorem admission : (Top.sub69 layout69 (Keygen.images69 b.parts.image)).Admission := by
  refine ⟨show Red.Sizes69.Valid by decide, ?_⟩
  intro pr
  cases pr with
  | keygen => exact Keygen.keygen_valid
  | sign => exact b.parts.valid (Signer.parts_fit b.length b.limit)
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
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run l.controller (FtsSignP.owner_run l.owner)
    (FtsSignP.prepare_run l.prepare) input.pc (b.parts.data_at fit inp.1).2.1 input.digest sd
  refine FtsSignP.passBind call (m₂ := 300161051) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ := enter_run fit l.init l.grid l.jump l.walk
    (retain fit input out) out
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have hc := l.search
  rw [hs] at hc
  have trial := search_run hc (reader fit) l.walk l.route (guard_blocks fit l.owner)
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

/- The remaining four slots have fixed entry PCs. Their size bounds
suffice for placement and admission, independently of the run proofs. -/
variable (twins : {xs : List (BitVec 32) // xs.length ≤ 112})
  (paths : {xs : List (BitVec 32) // xs.length ≤ 89})
  (chains : {xs : List (BitVec 32) // xs.length ≤ 92})
  (header : {xs : List (BitVec 32) // xs.length ≤ 69})
  (hdr : header.val ++ [19,19,19] = ShrincsGolfCandidate.S2769.Machine.DpBoot.hdrWords)
  (cw : chains.val = Sr.UO.Retry.chainsWords)
  (hm : Survive.Signer.pad 53 (Sr.UO.Guard.Grid.code ++ back) ++ (Survive.Signer.pad 112 twins.val ++
    (Loop.Fields.finish ++ (Survive.Signer.pad 89 paths.val ++ List.replicate 17 0x00100073#32))) =
      Survive.Link.holeWords)

def assemble : Blocks :=
  ⟨searchCode, twins.val, rereadCode, fOpenCode, paths.val, chains.val, header.val,
    search_fits, twins.property, reread_fits, fOpen_fits, paths.property, chains.property,
    header.property,hdr,cw,hm,rfl⟩

theorem assemble_proofs
    (sort : ∀ {im : Image}, CodeAt im 0x2c30 twins.val → TwinsSpec im)
    (path : ∀ {im : Image}, CodeAt im 0x2e60 paths.val → PathsSpec im)
    (chain : ∀ {im : Image}, CodeAt im 0x20f8 chains.val → ChainsSpec im)
    (head : ∀ {im : Image}, CodeAt im 0x19dc header.val → HeaderSpec im) :
    (assemble twins paths chains header hdr cw hm).Proofs :=
  ⟨@search_run, @sort, @reread_run, @fOpen_run, @path, @chain, @head,
    @opening_bounds, @fields, @owner_range⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec Loop.Row.Final
set_option maxRecDepth 8000

/-- Each slot is padded to the next entry point by the linker. -/
def signer : Blocks :=
  assemble ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩ header_words chains_words rfl

theorem signer_proofs : signer.Proofs :=
  assemble_proofs ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩ header_words chains_words rfl
    @twins_run @paths_run @chains_run @header_run

def signImage : Image := signer.parts.image
def images69 : Program → Image := Keygen.images69 signImage
def submission69 : Submission := Top.sub69 layout69 images69

theorem images69_keygen : images69 .keygen = Keygen.program Keygen.continuation := rfl
theorem images69_sign : images69 .sign = signImage := rfl
theorem images69_verify : images69 .verify = verifyImage := rfl
theorem keygen_byteSize : (images69 .keygen).byteSize = 6656 := Keygen.keygen_byteSize signImage
theorem sign_byteSize : (images69 .sign).byteSize = 23452 := signer.sign_byteSize
theorem algorithm_bytes :
    (images69 .keygen).byteSize + (images69 .sign).byteSize + (images69 .verify).byteSize =
      39264 :=
  by rw [keygen_byteSize, sign_byteSize, images69_verify, verify_byteSize]

theorem admission69 : submission69.Admission := signer.admission

theorem sign_ok : Signer.Simulation images69 := signer.simulation signer_proofs rfl
theorem sign_all : Top.ProgOkP layout69 images69 .sign := sign_ok.ok

theorem programs_ok : ∀ p, Top.ProgOkP layout69 images69 p := signer.programs_ok signer_proofs

theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ 63077839544 :=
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
