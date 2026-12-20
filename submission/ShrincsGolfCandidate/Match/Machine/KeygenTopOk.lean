-- Modified 2026-12-19 (Yukon, K18 wiring: the boot enters the keygen walk at word 106 (`jal x1`), the search link holds the K18 walk, the fallback gets its walk pieces; idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K18 L3-L5: the keygen batch fallback calls the lazy walk's pieces (30-word block, keygen copies of its proofs, schedule -356 B); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K18 L2: the K18 keygen walk entry `hop_k`, its walk `walk_k` (lhu pop, save through the stub at 0x1ff4, x1 = 0x198c) and `loop_back_of`; idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): `orderTail`'s 10 pad words hold `Lz.bP`.
-- Modified 2026-12-19 (Yukon, K13R: one shared keygen left-entry load/reduce body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, K6R: one shared keygen row-mark body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-t1: shared twins check): `Select.codeW`, `Exit`, `Installed.leave`/`batch` as exits (sp ≥ 0xfa0000), `installW`/`linkW`; the signer's dispatchers `dfailCode`/`d2Code` (`fail_hi`, `ret_hi`, `fail_lo`, `ret_lo`); `lazy_run`/`finish`/`continuation`/`signer` take `0xfa0000 ≤ sp`.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): `Continuation` reserves 10 steps; `handlersB` gives `HandlersB (topBudget-4)`; `child_room` +12.
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: the keygen walk keeps its loop word; `ms_core` gets `body_of`/`loop_back` and sp 0xfed310.
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): the key generator is 1726 words + 370 data bytes, 7274 bytes.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): `Routed` may change x3; `Continuation` reserves 6 route steps (`handlersR`); `child_room` +8.
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): `orderTail` is the header block `hlpHeader` and 10 pad words.
-- Modified 2026-12-18 (Yukon, R-d sort part: the signer's order subroutine calls the selector's CODE_sort; idea: iwantaname21, submission b2b61243; the third copy: Yukon): the signer's `orderCode` calls the selector's `CODE_sort` (`sortSiteS`, `orderTail`); the signer schedule chain (`order_run` .. `schedule_runs`, `signer_runs`) takes the sort as a hypothesis.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): keygen schedule 554 words (glue branches, ascent 23 words, order subroutine after it); keygen 1733 words, 7305 bytes.
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen code from 0x15ac moves -8.
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): keygen 1,741 words, 7,337 bytes.
-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): the key generator is 1744 words, 7349 bytes.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); the restored header lines are those of the replaced PR 1006 version.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Compute the original table at runtime. Charge both relocation jumps, every table
-- record and all front-end costs in the key generation simulation.
-- Modified 2026-12-16 (Yukon, packed data): sizes and data base for the packed key-generator data segment; the installed book and descriptors are compared with the unpacked region by a kernel evaluation.
import ShrincsGolfCandidate.Match.Machine.NttKg
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt


namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

namespace KeygenTopP

theorem top_high {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩

end KeygenTopP

namespace Sr.TopE

def emptyCode : List (BitVec 32) := [0x00000c13#32,0x00000c93#32]
shrincs_block emptyBlock := symRun {} emptyCode 0x1000#64 2

theorem empty_run {im : Image} {fill : Word} {s : MachineState}
    (hc : CodeAt im (fill+576) emptyCode) (hp : s.pc = fill+576) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = fill+584 ∧ t.getReg .x24 = 0 ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25] s t ∧ ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc emptyBlock (by decide) hc s hp trivial,
    (bv_reloc_pc0 (fill+576) 8).trans (BitVec.add_assoc fill 576 8),
    rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

def Picked (stop sp : Word) (t : MachineState) (r : Option (VT × VT)) : Prop :=
  t.pc = stop ∧ t.getReg .x2 = sp ∧ match r with
    | none => t.getReg .x10 = 0#64
    | some p => t.getReg .x10 = 1#64 ∧ VTAt t 0x60000 p.1 2 ∧ VTAt t 0x60000 p.2 3

/-! Yukon K18 wiring (idea: RKursatV, submission 979dcf0d (change 18)): the K18 keygen walk's words, here so the
search link can hold them (KL1's L2 block keeps the proofs). -/
section K18Walk
open Packed

def popMarkedCode : List (BitVec 32) := [0x014ede83#32,0x03d4a023#32]

def kgSaveHead : List (BitVec 32) := [0x00d33023#32, 0x00e33423#32, 0x010c9393#32, 0x6700006f#32]
def kgStub : List (BitVec 32) := [0x007c63b3#32, 0x00733823#32, 0x00008067#32]
def kgHopIn : List (BitVec 32) := [0x2ec0006f#32]
def kgHopUp : List (BitVec 32) := [0xda1ff0ef#32]

/-- The K18 keygen walk: the U2 walk with the `lhu` pop (word 64), the save head and stub jump
(words 102-105) and the entry hop (word 106). -/
def kgWalk := lookCode ++ downCode ++ gateCode ++ kindCode ++ leafCode ++
  selectCode ++ leftCode ++ rightCode ++ ptrCode ++ flipCode ++ popMarkedCode ++
  packetCode ++ askCode ++ ecallCode ++ reduceCode ++
  (countCode ++ kgSaveHead ++ kgHopUp ++ ascendCode ++ readPublishCode) ++ loopCode

theorem kgWalk_length : kgWalk.length = 144 := rfl

shrincs_block kgHopUpB := symRun {} kgHopUp 0x1988#64 1

theorem kg_code_at {im : Image} {a b : Word} {l : List (BitVec 32)} (h : CodeAt im a l) (e : a = b) :
    CodeAt im b l :=
  e ▸ h

/-- K18 L2: the way back from word 143 (`j pc`) for any walk whose word 143 is the loop word. -/
theorem loop_back_of {im : Image} {pc : Word} (c : CodeAt im (pc+572) loopCode) : LoopBack im pc := by
  intro s hp _
  refine ⟨_,1,by decide,symRun_reloc loopBlock rfl c s hp trivial,?_,
    (SymState.regsPreserved rfl s _ : RegsPreserved [] s _).mono (by simp),fun _ => rfl⟩
  change 3524#64 + (pc + 572 - 4096#64) = pc
  exact (bv_reloc_off pc 572 3524 0 rfl).trans (BitVec.add_zero _)

end K18Walk

end Sr.TopE

namespace Survive.Keygen
open Sr.Packed.Setup Sr.TopE
open Fold91 (split_code)
open ShrincsGolfCandidate.S2795.Machine.TreeT (steps_run)

def searchArgs : List (BitVec 32) := [0x00fff1b7#32,0x69018193#32,0x00000613#32]
def searchBody (rest : List (BitVec 32)) :=
  searchArgs ++ (topProgram ++ (kgWalk ++ (emptyCode ++ rest)))
def packedImage (rest : List (BitVec 32)) := bootTree (searchBody rest) (book 3)

variable (rest : List (BitVec 32))

theorem body_length : (searchBody rest).length = 192+rest.length := by
  simp only [searchBody,List.length_append,kgWalk_length,
    show searchArgs.length = 3 from rfl,show topProgram.length = 43 from rfl,
    show emptyCode.length = 2 from rfl]
  omega

theorem packed_size : (packedImage rest).byteSize = 3742+4*rest.length := by
  rw [packedImage,kg_boot_size,body_length]
  omega

theorem kg_book_match : Lz.bytesMatch (book 3 ++ (Lz.kgGap ++ FoldGen.kgDesc)) Lz.kgLzOut 0 = true := by
  decide +kernel

structure SearchLink (im : Image) : Prop where
  args : CodeAt im 0x1728 searchArgs
  setup : CodeAt im 0x1734 topProgram
  walk : CodeAt im 0x17e0 kgWalk
  empty : CodeAt im 0x1a20 emptyCode
  next : CodeAt im 0x1a28 rest

theorem search_link (fit : 192+rest.length ≤ MAX_PROGRAM_BYTES) : SearchLink rest (packedImage rest) := by
  have body : CodeAt (packedImage rest) 0x1728 (searchBody rest) :=
    KgLoad.code_at (pre:=book 3)
      (tree_link (searchBody rest) (book 3) (by rwa [body_length])).2.2.2 (by decide)
  obtain ⟨a,b⟩ := split_code body
  obtain ⟨c,d⟩ := split_code b
  obtain ⟨e,f⟩ := split_code d
  obtain ⟨g,i⟩ := split_code f
  exact ⟨a,c,e,g,i⟩

shrincs_block searchArgsBlock := symRun {} searchArgs 0x1728#64 3

theorem search_args {im : Image} {t : MachineState} {ys : List (List Node)}
    (hc : CodeAt im 0x1728 searchArgs) (pc : t.pc = 0x1728) (h : Ends t ys)
    (data : DataAt (book 3) 0xfff690 t) :
    ∃ u, Steps im t 3 3 u ∧ u.pc = 0x1734 ∧ u.getReg .x2 = t.getReg .x2 ∧
      u.getReg .x3 = 0xfff690 ∧ u.getReg .x12 = 0 ∧ DataAt (book 3) 0xfff690 u ∧
      Sr.Packed.StagedEnds d3.top u ys := by
  refine ⟨_,symRun_sound searchArgsBlock hc t pc trivial,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact data
  · exact fun i hi => (h.2 i hi).1
  · exact fun i hi => (h.2 i hi).2

/-- Yukon K18 wiring: the walk's word 106 at 0x1988 (`jal x1,0x1728`, x1 = 0x198c), then the search arguments. -/
theorem search_args_k {im : Image} {t : MachineState} {ys : List (List Node)}
    (h1 : CodeAt im 0x1988 kgHopUp) (hc : CodeAt im 0x1728 searchArgs) (pc : t.pc = 0x1988) (h : Ends t ys)
    (data : DataAt (book 3) 0xfff690 t) :
    ∃ u, Steps im t 4 4 u ∧ u.pc = 0x1734 ∧ u.getReg .x2 = t.getReg .x2 ∧ u.getReg .x1 = 0x198c ∧
      u.getReg .x3 = 0xfff690 ∧ u.getReg .x12 = 0 ∧ DataAt (book 3) 0xfff690 u ∧
      Sr.Packed.StagedEnds d3.top u ys := by
  have r1 := symRun_sound kgHopUpB h1 t pc trivial
  refine ⟨_,r1.trans (symRun_sound searchArgsBlock hc _ rfl trivial),rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact data
  · exact fun i hi => (h.2 i hi).1
  · exact fun i hi => (h.2 i hi).2

def Exits (stop : Word) : Prop :=
  Sr.Packed.WalkW (packedImage rest) 0x17e0 0x198c 2 ∧
  ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
    htShape 3 = .join m n l r → u.getReg .x2 = BitVec.ofNat 64 0xfed310 →
    Handlers (packedImage rest) 0x17e0 u 0 ys m n l r (Picked stop (u.getReg .x2))

theorem search_of_exits {sub : Submission} {t : MachineState}
    {ys : List (List Node)} {stop : Word}
    (_hk : sub.layout.secretKey = 0) (_code : sub.image .keygen = packedImage rest)
    (link : SearchLink rest (packedImage rest)) (exits : Exits rest stop)
    (hp : t.pc = 0x1988) (sp : t.getReg .x2 = BitVec.ofNat 64 0xfed310)
    (bookAt : DataAt (Sr.Packed.Setup.book 3) 0xfff690 t) (rows : Ends t ys) :
    SimRun (packedImage rest) t (searchP (htCtx 3 0 ys) (htShape 3) (htHeight 3))
      (4+SFit.lists 3) fun v z c => Picked stop (t.getReg .x2) v z ∧
        (∀ p, z = some p → FitPair (htShape 3) p) ∧ c.blocks ≤ 111744 ∧ c.cycles ≤ 4+SFit.lists 3 := by
  obtain ⟨u,run,pu,su,ra,reg,word,data,staged⟩ :=
    search_args_k (kg_code_at (CodeAt.sub link.walk 106 1 (by decide)) (by decide)) link.args hp rows bookAt
  have root : ∃ m n l r, htShape 3 = .join m n l r :=
    ⟨mMod 3 1,mTop 3,ShrincsGolfCandidate.S2769.shape 3 312 8 1 0,ShrincsGolfCandidate.S2769.shape 3 312 8 1 1,rfl⟩
  obtain ⟨m,n,l,r,shape⟩ := root
  have core := ms_coreW (tree := 0) (a := 0xfff690) link.setup exits.1
    (loop_back_of (kg_code_at (CodeAt.sub link.walk 143 1 (by decide)) (by decide))) pu (by rw [su,sp]; decide) ra
    (by decide) (by decide) (by rw [top_bounds.2.2.2]; decide) reg data word staged shape
    (exits.2 u ys _ _ _ _ shape (su.trans sp))
  have sim := top_sim room3.1 shape core
  refine steps_run run (sim.conseq le_rfl ?_) le_rfl
  rintro v z c ⟨picked,fit,blocks,cyc⟩ _
  rw [su] at picked
  exact ⟨picked,fit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add_left cyc 4⟩

abbrev treeSteps := (KgLoad.steps+leafSteps)+(4+SFit.lists 3)
abbrev treeCycles := 130*leafBlocks+(KgLoad.cycles+leafOwn)+(4+SFit.lists 3)

theorem htTree_spec {stop : Word} (sub : Submission) (sk : SecretKey)
    (hk : sub.layout.secretKey = 0) (code : sub.image .keygen = packedImage rest)
    (ht : rest.length = 754) (fit : 192+rest.length ≤ MAX_PROGRAM_BYTES) (exits : Exits rest stop) :
    SimRun (packedImage rest) (initialState sub .keygen sk)
      (htTreeS searchP (S2795.skSeedOf sk) 3 0) treeSteps fun v out c =>
        Picked stop (BitVec.ofNat 64 0xfed310) v out.top ∧
        (∀ p, out.top = some p → FitPair (htShape 3) p) ∧
        c.blocks ≤ leafBlocks+111744 ∧ c.cycles ≤ treeCycles := by
  have prefixRun := kg_boot_leaves (searchBody rest) (book 3) sub sk hk code
    top_bounds.2.2.2 (by rw [body_length,ht]) kg_book_match
  unfold htTreeS treeSteps
  refine SimRun.bind_flat prefixRun ?_
  rintro t lv c ⟨hp,sp,_,bookAt,rows,cyc,blocks⟩ _
  have sim := (search_of_exits rest hk code (search_link rest fit) exits hp sp bookAt rows).map
    (fun p => (⟨p⟩ : TreeOut))
  rw [map_eq_bind_pure_comp] at sim
  refine sim.conseq le_rfl ?_
  rintro v out k ⟨p,⟨picked,ok,hb,hc⟩,rfl⟩ _
  rw [sp] at picked
  refine ⟨picked,ok,Nat.add_le_add blocks hb,Nat.add_le_add ?_ hc⟩
  exact cyc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 130 blocks) _)

theorem tree_room : treeSteps+2048 < CYCLE_LIMIT ∧ treeCycles+2048 < CYCLE_LIMIT := by decide

open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def choose : List (BitVec 32) := [0x000602b7#32,0x00051e63#32]
def clearPair := (CODE_kg_start.drop 10).take 6
def mergeArgs := (CODE_kg_start.drop 16).take 10 ++ [0x168000ef#32]
def writeKey := 0x00063283#32 :: (CODE_kg_start.drop 28)
def resultCode := choose ++ (clearPair ++ (mergeArgs ++ (CODE_pk_chain ++
  (writeKey ++ CODE_hash_merge_m))))
def ending := 0x2040006f#32 :: (resultCode ++ rest)
def program := packedImage (ending rest)

theorem ending_length : (ending rest).length = 129+rest.length := by
  rw [ending,List.length_cons,List.length_append,show resultCode.length = 128 from rfl]
  omega

theorem program_size : (program rest).byteSize = 4258+4*rest.length := by
  rw [program,packed_size,ending_length]
  omega

theorem program_fits : (program rest).byteSize < MAX_PROGRAM_BYTES ↔ rest.length < 261080 := by
  rw [program_size,MAX_PROGRAM_BYTES]
  omega

theorem program_fold_code : CodeAt (program rest) 0x1604 Fold91.leafCode6 := by
  have n : (startCode ++ foldSetup ++ foldHeader).length = 138 := rfl
  have read := keygen_fold_code (startCode ++ foldSetup ++ foldHeader)
    (foldNext ++ (kgMid ++ searchBody (ending rest))) (book 3) (by rw [n]; decide)
  rw [n] at read
  exact KgLoad.code_at (pre:=book 3) read (by decide)

theorem program_fold_table {t : MachineState}
    (h : DataAt (book 3 ++ paddedFoldTable (Fold91.row91 3)) 0xfff690 t) :
    DataAt (paddedFoldTable (Fold91.row91 3)) 0xfff9f0 t := by
  have len := top_bounds.2.2.2
  intro i hi
  have e := h (108+i) (by rw [List.length_append,len]; omega)
  rw [show 8*(108+i)=(book 3).length+8*i by rw [len]; omega,← Nat.add_assoc,
    List.drop_length_add_append,len] at e
  exact e

structure ResultAt (im : Image) : Prop where
  gate : CodeAt im 0x1a2c choose
  zero : CodeAt im 0x1a34 clearPair
  args : CodeAt im 0x1a4c mergeArgs
  chain : CodeAt im 0x1a78 CODE_pk_chain
  stores : CodeAt im 0x1bc0 writeKey
  merge : CodeAt im 0x1bdc CODE_hash_merge_m

theorem result_link (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES) :
    CodeAt (program rest) 0x1a28 [0x2040006f#32] ∧ ResultAt (program rest) ∧
    CodeAt (program rest) 0x1c2c rest := by
  have hc := (search_link (ending rest) (by rw [ending_length]; omega)).next
  change CodeAt (program rest) 0x1a28 ([0x2040006f#32] ++ (resultCode ++ rest)) at hc
  obtain ⟨jump,body⟩ := split_code hc
  obtain ⟨result,after⟩ := split_code body
  obtain ⟨gate,c⟩ := split_code result
  obtain ⟨zero,d⟩ := split_code c
  obtain ⟨args,e⟩ := split_code d
  obtain ⟨chain,f⟩ := split_code e
  obtain ⟨stores,merge⟩ := split_code f
  exact ⟨jump,⟨gate,zero,args,chain,stores,merge⟩,after⟩

shrincs_block chooseBlock := symRun {} choose 0x1a2c#64 2
shrincs_block clearBlock := symRun ⟨true⟩ clearPair 0x1a34#64 6
shrincs_block mergeBlock := symRun {} mergeArgs 0x1a4c#64 11
shrincs_block storeBlock := symRun ⟨true⟩ (writeKey.take 6) 0x1bc0#64 6

variable {im : Image} {sp : Word}

theorem choose_run (link : ResultAt im) (t : MachineState) (top : Option (VT × VT))
    (h : Picked 0x1a2c sp t top) :
    ∃ u n, n ≤ 8 ∧ Steps im t n n u ∧ u.pc = 0x1a4c ∧ u.getReg .x5 = 0x60000#64 ∧
      NodeAt u 0x60040#64 ((top.map nodesOf).getD (0,0)).1 ∧
      NodeAt u 0x60060#64 ((top.map nodesOf).getD (0,0)).2 := by
  have run := symRun_sound chooseBlock link.gate t h.1 trivial
  have flag := h.2.2
  cases top with
  | none =>
    have pc : (chooseBlock.res.toState t).pc = 0x1a34 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [flag]; rfl
    have reg : (chooseBlock.res.toState t).getReg .x5 = 0x60000#64 := rfl
    have zero := symRun_sound clearBlock link.zero _ pc (by
      simp only [Result.obligs,clearBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg]; decide)
    refine ⟨_,8,le_rfl,run.trans zero,rfl,reg,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp only [Result.toState,SymState.toState_getMem,clearBlock.res,memEval,Addr.eval,E.eval] <;> rfl
  | some p =>
    have pc : (chooseBlock.res.toState t).pc = 0x1a4c := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [flag.1]; rfl
    have node (x : VT) (i : Nat) (hx : VTAt t 0x60000 x i) :
        NodeAt t (0x60000 + BitVec.ofNat 64 (32*i)) x.val := by cases x <;> exact hx.1
    exact ⟨_,2,by decide,run,pc,rfl,node _ _ flag.2.1,node _ _ flag.2.2⟩

def Finished (im : Image) (t : MachineState) (pk : PublicKey) :=
  fetch im t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
    readBuffer t 32 16 = pk

theorem write_run (link : ResultAt im) (s : MachineState) (pk : PublicKey)
    (hp : s.pc = 0x1bc0) (h12 : s.getReg .x12 = ADDR_HOUT) (hk : PackedAt s pk) :
    ∃ t, Steps im s 6 6 t ∧ Finished im t pk := by
  have code : CodeAt im 0x1bc0 (writeKey.take 6) := CodeAt.sub link.stores 0 6 (by decide)
  have run := symRun_sound storeBlock code s hp (by
    simp only [Result.obligs,storeBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h12]; decide)
  refine ⟨_,run,(CodeAt.fetch_at link.stores 6 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl,rfl,KeygenTopP.read_pk _ _ ?_ ?_⟩ <;>
    simp [Result.toState,storeBlock.res,SymState.toState_getMem,memEval,Addr.eval,E.eval,
      BinOp.eval,h12,ADDR_HOUT] <;> first | exact hk.1 | exact hk.2

theorem result_run (link : ResultAt im) (t : MachineState) (top : Option (VT × VT))
    (h : Picked 0x1a2c sp t top) (fit : ∀ p, top = some p → FitPair (htShape 3) p) :
    SimRun im t (pkChainM ((top.map nodesOf).getD (0,0))) 140
      fun u pk c => Finished im u pk ∧ c.cycles ≤ 1024 := by
  obtain ⟨t',n,hn,st,pc,x5,n0,n1⟩ := choose_run link t top h
  have hh : nodeHiBit ((top.map nodesOf).getD (0,0)).1 = 0 ∧
      nodeHiBit ((top.map nodesOf).getD (0,0)).2 = 0 := by
    cases top with
    | none => exact ⟨rfl,rfl⟩
    | some p => exact KeygenTopP.top_high (fit p rfl)
  generalize (top.map nodesOf).getD (0,0) = p at n0 n1 hh ⊢
  have args := symRun_sound mergeBlock link.args t' pc (by
    simp only [Result.obligs,mergeBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x5]; decide)
  have rd (o : Word) : t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x60000#64 + o) := by rw [x5]
  set v := mergeBlock.res.toState t'
  have merge := hashMergeN_input link.merge v rfl KIND_H_HT 3 0 0 8 0 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    ((rd _).trans n0.1) ((rd _).trans n0.2.1) ((rd _).trans n0.2.2)
    ((rd _).trans n1.1) ((rd _).trans n1.2.1) ((rd _).trans n1.2.2)
  unfold pkChainM
  refine steps_run (m := 120) (st.trans args)
    (SimRun.bind_flat merge (m₂ := 100) (ideal₂ := fun a0 => do
      let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
      let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
      pure (pkRootOf p a2)) ?_) (by simp only [mergeBlock.res]; omega)
  rintro w ans c ⟨w1,w2,w3,w4,w5,_,_,wh,rfl⟩ _
  have ho : HoutAt w ans := by
    intro i hi
    interval_cases i
    exacts [w2,w3,w4,w5]
  have hr := Pk.run link.chain w p ans (w1.trans (by rw [show v.getReg .x1 = 0x1a78#64 from rfl]; decide)) wh hh.1 hh.2 ho
  refine (SimRun.then_exists_steps (k := 6) hr (Q := _) ?_).conseq (by decide)
    (fun _ _ _ a _ => a)
  rintro y pk c2 ⟨py,y12,hy,_,cy⟩ _
  obtain ⟨z,stz,hz⟩ := write_run link y pk py y12 hy
  refine ⟨z,6,6,le_rfl,stz,hz,?_⟩
  simp only [Cost,ExecCost.add,ORACLE_QUERY_RISCV_CYCLES,mergeBlock.res] at cy ⊢
  omega

theorem program_run (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = program rest) (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES)
    (ht : rest.length = 625) (exits : Exits (ending rest) 0x1a2c) :
    SimRun (program rest) (initialState sub .keygen sk) (keygenIdealS searchP sk)
      (treeSteps+140) fun t pk c => Finished (program rest) t pk ∧ c.cycles ≤ treeCycles+1024 := by
  have tree := htTree_spec (ending rest) sub sk hk code (by rw [ending_length,ht]) (by rw [ending_length]; omega) exits
  unfold keygenIdealS
  refine SimRun.bind_flat tree ?_
  rintro t out c ⟨h,ok,_,cy⟩ _
  refine (result_run (result_link rest fit).2.1 t out.top h ok).conseq le_rfl ?_
  rintro v pk k ⟨done,ck⟩ _
  exact ⟨done,Nat.add_le_add cy ck⟩

open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2795.Machine

theorem program_sim_bounded (imgs : Program → Image) (sk : SecretKey)
    (code : imgs .keygen = program rest) (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES)
    (ht : rest.length = 625) (exits : Exits (ending rest) 0x1a2c) :
    ExecSim (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
      e.compressions = blks ∧ e.cycles ≤ treeCycles+1025)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
      (keygenIdealS searchP sk) := by
  rw [code]
  have hs := tree_room.1
  refine (program_run rest (sub69 layout69 imgs) sk rfl code fit ht exits).halt
    (lt_of_le_of_lt (Nat.add_le_add_left (by decide : 140 ≤ 2048) _) hs) ?_
  rintro t pk c ⟨⟨fetch,exit,ret,output⟩,cy⟩ _
  refine ⟨fetch,exit,?_,output,rfl,?_⟩
  · rw [ret]; rfl
  · exact Nat.add_le_add_right cy 1

theorem program_sim (imgs : Program → Image) (sk : SecretKey)
    (code : imgs .keygen = program rest) (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES)
    (ht : rest.length = 625) (exits : Exits (ending rest) 0x1a2c) :
    ExecSim (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
      (keygenIdealS searchP sk) := by
  refine (program_sim_bounded rest imgs sk code fit ht exits).conseq ?_
  rintro e pk n _ ⟨exit,output,blocks,cy⟩
  exact ⟨exit,output,blocks,lt_of_le_of_lt (cy.trans
    (Nat.add_le_add_left (by decide : 1025 ≤ 2048) _)) tree_room.2⟩

theorem progOk_of_exits (imgs : Program → Image)
    (code : imgs .keygen = program rest) (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES)
    (ht : rest.length = 625) (exits : Exits (ending rest) 0x1a2c) : ProgOkP layout69 imgs .keygen := by
  intro h sk
  let sub := sub69 layout69 imgs
  have sim := program_sim rest imgs sk code fit ht exits
  have ho := eval_run_output sub .keygen sk h
  have hb := eval_run_compressions sub .keygen sk h
  have hy := eval_run_cycles sub .keygen sk h
  have ha := hashCalls_run sub .keygen sk h
  obtain ⟨h1,h2,h3,h4⟩ := sim.eval h
  refine ⟨?_,(hb.trans h3).trans (Base.compBlocks_map h _ _).symm,
    (ha.trans (sim.hashCalls_eq h)).trans (Base.hashCalls_map h _ _).symm,hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]
  exact congrArg some h2

end Survive.Keygen

namespace Sr.TopE
open Packed.Setup

structure Route (im : Image) (fill start : Word) : Prop where
  clear : CodeAt im (fill+576) emptyCode
  jump : ∃ w off, CodeAt im (fill+584) [w] ∧
    decodeInstruction w = some (.base (.JAL .x0 off)) ∧ fill+584+signExtend21 off = start

structure Routed (start : Word) (u a : MachineState) (h : HalfP) : Prop where
  pc : a.pc = start
  /-- Yukon R-e (idea: RKursatV, submission 9f8877ef): the signer's accepted exit dispatcher changes x3. -/
  regs : RegsPreserved [.x3,.x24,.x25] u a
  mem : ∀ p, a.getMem p = u.getMem p
  indices : match h.q with
    | [] => a.getReg .x24 = 0 ∧ a.getReg .x25 = 0
    | p::_ => a.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ a.getReg .x25 = BitVec.ofNat 64 (p.2+1)

variable {im : Image} {fill start : Word} {s v u : MachineState} {tree m n : Nat}
  {ys : List (List Node)} {l r : Tr} {h : HalfP}

theorem Route.run (link : Route im fill start) (ready : Top.LazyReady fill d3 ys m n l r v u h) :
    ∃ a k, Steps im u k k a ∧ k ≤ 3 ∧ Routed start u a h := by
  obtain ⟨w,off,code,dec,target⟩ := link.jump
  have jump (t : MachineState) (pc : t.pc = fill+584) : Steps im t 1 1 (t.setPC start) := by
    have read := (CodeAt.fetch_at code 0 w rfl t (by simpa using pc)).trans dec
    have go : ordinaryStep t (.base (.JAL .x0 off)) = some (t.setPC start) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
      exact congrArg t.setPC target
    exact Steps.step read go (Steps.refl _)
  have exit := ready.exit
  cases eq : h.q with
  | nil =>
    rw [eq] at exit
    obtain ⟨t,run,pc,x,y,regs,mem⟩ := empty_run link.clear exit
    refine ⟨_,3,run.trans (jump t pc),le_rfl,⟨rfl,fun r hr => regs r (fun h => hr (List.mem_cons_of_mem _ h)),mem,?_⟩⟩
    rw [eq]
    exact ⟨x,y⟩
  | cons p q =>
    rw [eq] at exit
    refine ⟨_,1,jump u exit.1,by decide,⟨rfl,RegsPreserved.refl _ u,fun _ => rfl,?_⟩⟩
    rw [eq]
    exact exit.2

structure Continuation (im : Image) (fill start : Word) (s : MachineState) (tree : Nat)
    (ys : List (List Node)) (m n : Nat) (l r : Tr) (done : MachineState → Option (VT × VT) → Prop) : Prop where
  accept : ∀ v u a h p q, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → h.q = p::q → (h.l.twins || h.r.twins) = false →
    ∃ t j k, Steps im a j k t ∧ 10+k+192*(tot h.l+tot h.r) ≤ topBudget ∧
      done t (some (h.l.pick p.1,h.r.pick p.2))
  batch : ∀ v u a h, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
    Amt im a (Top.fallback (htCtx 3 tree ys) m l r h) (topBudget-192*(tot h.l+tot h.r)-10)
      fun t z _ calls => done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt

/-- Yukon R-e: any route of at most 6 steps to `start` (the keygen's `Route`, or the signer's dispatchers). -/
theorem Continuation.handlersR {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done)
    (route : ∀ {v u : MachineState} {h : HalfP}, Entered s v tree ys →
      Top.LazyReady fill d3 ys m n l r v u h → ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ Routed start u a h)
    (shape : htShape 3 = .join m n l r) : Handlers im fill s tree ys m n l r done := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    obtain ⟨t,j,b,last,price,pick⟩ := c.accept v u a h p q entered ready atStart eq ok
    exact ⟨t,k+j,k+b,run.trans last,by omega,pick⟩
  · intro v u h entered ready why
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    have hl := Sr.Top.tot_hard ready.evenL
    have hr := Sr.Top.tot_hard ready.evenR
    have ht : l.hardAt+r.hardAt = 111744 := by
      have := room3.1
      rw [shape] at this
      exact this
    refine (Amt.steps (k1 := 6) run small small (c.batch v u a h entered ready atStart why)).mono
      (by unfold topBudget; omega) (fun _ _ _ _ _ res => res)

/-- Yukon R-s: the same with 4 fewer steps of budget (the signer's top path routes through a 4-step jump). -/
theorem Continuation.handlersB {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done)
    (route : ∀ {v u : MachineState} {h : HalfP}, Entered s v tree ys →
      Top.LazyReady fill d3 ys m n l r v u h → ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ Routed start u a h)
    (shape : htShape 3 = .join m n l r) : HandlersB (topBudget-4) im fill s tree ys m n l r done := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    obtain ⟨t,j,b,last,price,pick⟩ := c.accept v u a h p q entered ready atStart eq ok
    exact ⟨t,k+j,k+b,run.trans last,by omega,pick⟩
  · intro v u h entered ready why
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    have hl := Sr.Top.tot_hard ready.evenL
    have hr := Sr.Top.tot_hard ready.evenR
    have ht : l.hardAt+r.hardAt = 111744 := by
      have := room3.1
      rw [shape] at this
      exact this
    refine (Amt.steps (k1 := 6) run small small (c.batch v u a h entered ready atStart why)).mono
      (by unfold topBudget; omega) (fun _ _ _ _ _ res => res)

theorem Continuation.handlers {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done) (link : Route im fill start)
    (shape : htShape 3 = .join m n l r) : Handlers im fill s tree ys m n l r done :=
  c.handlersR (fun _ ready => by
    obtain ⟨a,k,run,small,r⟩ := link.run ready
    exact ⟨a,k,run,by omega,r⟩) shape

end Sr.TopE

namespace Survive.Keygen
open Sr.TopE

def Driver (rest : List (BitVec 32)) : Prop :=
  ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
    htShape 3 = .join m n l r → u.getReg .x2 = BitVec.ofNat 64 0xfed310 →
    Continuation (program rest) 0x17e0 0x1c2c u 0 ys m n l r (Picked 0x1a2c (u.getReg .x2))

theorem Driver.exits {rest : List (BitVec 32)} (driver : Driver rest)
    (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES) (walk : Sr.Packed.WalkW (program rest) 0x17e0 0x198c 2) : Exits (ending rest) 0x1a2c := by
  have link : Route (program rest) 0x17e0 0x1c2c :=
    ⟨(search_link (ending rest) (by rw [ending_length]; omega)).empty,
      0x2040006f#32,516#21,(result_link rest fit).1,rfl,rfl⟩
  exact ⟨walk,fun u ys m n l r shape sp => (driver u ys m n l r shape sp).handlers link shape⟩

theorem progOk_of_driver (rest : List (BitVec 32)) (imgs : Program → Image)
    (code : imgs .keygen = program rest) (fit : 321+rest.length ≤ MAX_PROGRAM_BYTES)
    (ht : rest.length = 625) (driver : Driver rest) (walk : Sr.Packed.WalkW (program rest) 0x17e0 0x198c 2) :
    Top.ProgOkP layout69 imgs .keygen :=
  progOk_of_exits rest imgs code fit ht (driver.exits fit walk)

end Survive.Keygen

namespace Sr.TopE.Select
open Packed UO UO.Retry.Twins
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)

structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000

def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j

variable {d : WalkPlan} {s t u : MachineState} {i j : Nat}
def ranges (d : WalkPlan) :=
  [(0x60040,cell (2*d.width)),(0x700000,d.limit),(0xeda000,0xf0a000)]

def Slot (s t : MachineState) (i : Nat) := Eqr s t (cell i) (cell i+32)
structure Frame (d : WalkPlan) (i : Nat) (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (ranges d) s t
  heap : ∀ j, j < 2048 → ¬ Sub i j → Slot s t j
theorem Frame.same (sp : t.getReg .x2 = s.getReg .x2) (m : ∀ p, t.getMem p = s.getMem p) :
    Frame d i s t := ⟨sp,fun p _ => m p,fun _ _ _ _ _ _ => m _⟩

theorem Frame.trans (a : Frame d i s t) (b : Frame d i t u) : Frame d i s u :=
  ⟨b.sp.trans a.sp,a.mem.trans b.mem,
    fun j h g p l r => (b.heap j h g p l r).trans (a.heap j h g p l r)⟩

theorem Frame.up {e : Nat} (a : Frame d (2*i+e) s t) (he : e < 2) : Frame d i s t :=
  ⟨a.sp,a.mem,fun j h g => a.heap j h fun x => g (x.upZ he)⟩

theorem Frame.addRefs (a : Frame d i s t) (il : 1 ≤ i) (ih : i < d.width)
    (sp : u.getReg .x2 = t.getReg .x2)
    (m : MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] t u) :
    Frame d i s u := by
  have bounds := d.bounds
  apply a.trans

  refine ⟨sp,Top.out_sub m ?_,?_⟩
  · intro r hr
    refine ⟨(0x60040,cell (2*d.width)),by simp [ranges],?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> unfold cell <;> dsimp <;> omega
  · intro j hj g p l r
    have nl : j ≠ 2*i := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2*i+1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i+1)).upZ (e := 1) (by decide))
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
theorem Frame.of_row (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (sp : t.getReg .x2 = s.getReg .x2)
    (m : MemEqOutside [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),
      (0xeda000,0xf0a000)] s t) : Frame d i s t := by
  have bounds := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  refine ⟨sp,Top.out_sub m ?_,?_⟩
  · simp only [ranges,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,false_and,exists_false,or_false,cell]
    omega
  · intro j hj g p l r
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
theorem Slot.index (a : Slot s t i) (h : Index s i j) : Index t i j :=
  (a _ (by omega) (by omega)).trans h

theorem Written.move {x : Node} (w : Written s i j x) (a : Slot s t i) : Written t i j x := by
  obtain ⟨⟨l,r,h⟩,ix⟩ := w
  simp only [Written,NodeAt,W,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16] at *
  exact ⟨⟨(a _ le_rfl (by omega)).trans l,(a _ (by omega) (by omega)).trans r,
    (a _ (by omega) (by omega)).trans h⟩,(a _ (by omega) (by omega)).trans ix⟩

def Placed (s : MachineState) : VT → Nat → Prop
  | .low x n _, i => i < 2048 ∧ Written s i n x
  | .up x l r _, i => i < 2048 ∧ (∃ j, Written s i j x) ∧ Placed s l (2*i) ∧ Placed s r (2*i+1)

theorem Placed.move {x : VT} (a : Placed s x i)
    (m : ∀ j, j < 2048 → Sub i j → Slot s t j) : Placed t x i := by
  induction x generalizing i with
  | low => exact ⟨a.1,a.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b,⟨j,w⟩,l,r⟩ := a
    exact ⟨b,⟨j,w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k h g => m k h (g.upZ (e := 0) (by decide)),
      hr r fun k h g => m k h (g.upZ (e := 1) (by decide))⟩

theorem Placed.output {x : VT} (a : Placed s x i) : VTAt s 0x60000 x i := by
  have base (i : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32*i) = W (cell i) := ad8 _ _
  induction x generalizing i with
  | low =>
    rw [VTAt,base,show (0x60000 : Word) + BitVec.ofNat 64 (32*i+24) = W (cell i+24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact a.2
  | up _ _ _ _ hl hr =>
    rw [VTAt,base]
    exact ⟨a.2.1.choose_spec.1,hl a.2.2.1,hr a.2.2.2⟩

def edits (d : WalkPlan) (i : Nat) :=
  [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)]

def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

theorem node_bound {layer : Fin 4} {tr : Tr} {k x : Nat} (loc : Located layer tr i k x) :
    nodes tr + 1 ≤ 2^(k+1) := by
  induction tr generalizing i k x with
  | tip =>
    rw [nodes,pow_succ]
    have := Nat.two_pow_pos k
    omega
  | join m n l r hl hr =>
    obtain ⟨pos,_,a,b⟩ := loc.join
    have l' := hl a
    have r' := hr b
    rw [Nat.sub_add_cancel pos] at l' r'
    rw [nodes,pow_succ]
    omega

def body : List (BitVec 32) := [
  0x0c0c0a63#32,0x00100d13#32,0x00040937#32,0x000609b7#32,0x0589bc23#32,0x0799bc23#32,
  0x00200413#32,0x00641493#32,0x012484b3#32,0x00541a13#32,0x013a0a33#32,0x0084ea83#32,
  0x020d0063#32,0x0184ec83#32,0x000a8693#32,0x00eda537#32,0x00ef25b7#32,0x00000893#32,
  0x090000ef#32,0x08089463#32,0x018a3303#32,0xfff30313#32,0x00131393#32,0x006383b3#32,
  0x00339393#32,0x015383b3#32,0x0003b683#32,0x0083b703#32,0x0103e783#32,0x0107d813#32,
  0x03079793#32,0x0307d793#32,0x00da3023#32,0x00ea3423#32,0x000a3823#32,0x006a3c23#32,
  0x00080e63#32,0x00141413#32,0x00541393#32,0x013383b3#32,0x00f3bc23#32,0x0303bc23#32,
  0xf75ff06f#32,0x00100293#32,0x00540e63#32,0x00147313#32,0x00031663#32,0x00140413#32,
  0xf5dff06f#32,0x00145413#32,0xfe5ff06f#32,0x00100513#32]

structure Link (im : Image) (base : Word) : Prop where
  code : CodeAt im base body
  sort : CodeAt im (base+216) CODE_sort

shrincs_block bgate := symRun ⟨true⟩ ((body.drop 0).take 1) 0x1000#64 1
shrincs_block bmode := symRun ⟨true⟩ ((body.drop 1).take 1) 0x1000#64 1
shrincs_block binit := symRun ⟨true⟩ ((body.drop 2).take 5) 0x1000#64 5
shrincs_block bvisit := symRun ⟨true⟩ ((body.drop 7).take 4) 0x1000#64 4
shrincs_block bbase := symRun ⟨true⟩ ((body.drop 11).take 2) 0x1000#64 2
shrincs_block bargs := symRun ⟨true⟩ ((body.drop 13).take 5) 0x1000#64 5
shrincs_block btest := symRun ⟨true⟩ ((body.drop 19).take 1) 0x1000#64 1
shrincs_block bindex := symRun ⟨true⟩ ((body.drop 20).take 6) 0x1000#64 6
shrincs_block bvalue := symRun ⟨true⟩ ((body.drop 26).take 6) 0x1000#64 6
shrincs_block bwrite := symRun ⟨true⟩ ((body.drop 32).take 5) 0x1000#64 5
shrincs_block bdescend := symRun ⟨true⟩ ((body.drop 37).take 3) 0x1000#64 3
shrincs_block brefs := symRun ⟨true⟩ ((body.drop 40).take 3) 0x1000#64 3
shrincs_block bdone := symRun ⟨true⟩ ((body.drop 43).take 2) 0x1000#64 2
shrincs_block bparity := symRun ⟨true⟩ ((body.drop 45).take 2) 0x1000#64 2
shrincs_block bright := symRun ⟨true⟩ ((body.drop 47).take 2) 0x1000#64 2
shrincs_block bup := symRun ⟨true⟩ ((body.drop 49).take 2) 0x1000#64 2
shrincs_block bsuccess := symRun ⟨true⟩ ((body.drop 51).take 1) 0x1000#64 1

variable {im : Image} {base : Word} {s t u : MachineState} {i j eb n : Nat}

theorem visit (hc : Link im base) (pc : s.pc = base+28) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base+44 ∧ RegsPreserved [.x9,.x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  refine ⟨_,symRun_reloc bvisit rfl (CodeAt.sub hc.code 7 4 (by decide)) s pc trivial,bv_reloc_off base 28 4112 44 rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,bvisit.res,RegFile.get,E.eval,BinOp.eval,a.id,a.table,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,stateAddr,cell,Nat.shiftLeft_eq]
    omega

theorem index (hc : Link im base) (pc : s.pc = base+80) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+104 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = W j ∧ t.getReg .x7 = W (eb+24*j) := by
  have run := symRun_reloc bindex rfl (CodeAt.sub hc.code 20 6 (by decide)) s pc (by
    simp only [Result.obligs,bindex.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p,W,bv_ofNat_add (cell i) 24]
    exact ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  have read : s.getMem (s.getReg .x20+24#64) = W (j+1) := by rw [p,W,bv_ofNat_add (cell i) 24]; exact sel
  refine ⟨_,run,bv_reloc_off base 80 4120 104 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · change s.getMem (s.getReg .x20+24#64) + 18446744073709551615#64 = _
    rw [read]; exact ofN_dec
  · simp only [SymState.toState_getReg,bindex.res,RegFile.get,E.eval,BinOp.eval,read,W,ofN_dec,b]
    change (W j <<< 1 + W (j+1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1),ofN_dec,t24,BitVec.add_comm,bv_ofNat_add]

theorem value (hc : Link im base) (pc : s.pc = base+104)
    (ptr : s.getReg .x7 = W (eb+24*j)) (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+128 ∧ RegsPreserved [.x13,.x14,.x15,.x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = nodeLo0 e.v ∧ t.getReg .x14 = nodeLo1 e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run := symRun_reloc bvalue rfl (CodeAt.sub hc.code 26 6 (by decide)) s pc (by
    simp only [Result.obligs,bvalue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,W,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  obtain ⟨⟨lo,hi,_⟩,bits,bl,br⟩ := rec'
  unfold lw at bits
  refine ⟨_,run,bv_reloc_off base 104 4120 128 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,ptr,W,
      bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16]
  · exact lo
  · exact hi
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractWord32,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega

theorem write (hc : Link im base) (pc : s.pc = base+128) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (ix : s.getReg .x6 = W j) {v : Node}
    (l : s.getReg .x13 = nodeLo0 v) (r : s.getReg .x14 = nodeLo1 v) (z : nodeHiBit v = 0) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if s.getReg .x16 = 0 then base+172 else base+148) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j v := by
  have run := symRun_reloc bwrite rfl (CodeAt.sub hc.code 32 5 (by decide)) s pc (by
    simp only [Result.obligs,bwrite.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := bwrite.res.st.toState s (bwrite.res.pc.eval s + ((base+128)-4096#64))
  have mem (q : Word) : t.getMem q =
      if q = W (cell i+24) then W j else if q = W (cell i+16) then 0
      else if q = W (cell i+8) then nodeLo1 v else if q = W (cell i) then nodeLo0 v
      else s.getMem q := by
    simp only [t,SymState.toState_getMem,bwrite.res,memEval,Addr.eval,E.eval,
      p,ix,l,r,W,BitVec.add_zero,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16,bv_ofNat_add (cell i) 24]
    rfl
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 24) (hy : y ≤ 24) :
      W (cell i+x) ≠ W (cell i+y) := by
    intro eq
    rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
    unfold cell at eq
    omega
  refine ⟨t,run,?_,fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),?_,⟨?_,?_,?_⟩,by rw [mem,if_pos rfl]⟩
  · simp only [t,SymState.toState_pc,bwrite.res,E.eval,CmpOp.eval,beq_iff_eq]
    change (if s.getReg .x16 = 0 then 4140#64 else 4116#64) + _ = _
    by_cases h : s.getReg .x16 = 0
    · rw [if_pos h,if_pos h]; exact bv_reloc_off base 128 4140 172 rfl
    · rw [if_neg h,if_neg h]; exact bv_reloc_off base 128 4116 148 rfl
  · intro q h
    have hh : q.toNat < cell i ∨ cell i+32 ≤ q.toNat := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 24) : q ≠ W (cell i+x) := by
      intro eq
      rw [eq,W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hh
      omega
    rw [mem,if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (show q ≠ W (cell i) from miss 0 (by decide))]
  · have ne0 (x : Nat) (hx : x ≠ 0) (hy : x ≤ 24) : W (cell i) ≠ W (cell i+x) := ne 0 x (Ne.symm hx) (by decide) hy
    rw [mem,if_neg (ne0 24 (by decide) (by decide)),
      if_neg (ne0 16 (by decide) (by decide)),if_neg (ne0 8 (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+8#64 = W (cell i+8) from ad8 _ _,mem,
      if_neg (ne 8 24 (by decide) (by decide) (by decide)),if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+16#64 = W (cell i+16) from ad8 _ _,mem,
      if_neg (ne 16 24 (by decide) (by decide) (by decide)),if_pos rfl,z]; rfl

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem descend (hc : Link im base) (pc : s.pc = base+148) (a : At s i) (hi : i < 1024)
    {l r : Nat} (x : s.getReg .x15 = W (l+1)) (y : s.getReg .x16 = W (r+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+28 ∧ At t (2*i) ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] s t ∧
      Index t (2*i) l ∧ Index t (2*i+1) r := by
  have pre := symRun_reloc bdescend rfl (CodeAt.sub hc.code 37 3 (by decide)) s pc trivial
  let u := bdescend.res.st.toState s (bdescend.res.pc.eval s + ((base+148)-4096#64))
  have addr : u.getReg .x7 = W (cell (2*i)) := by
    change (s.getReg .x8 <<< 1) <<< 5 + s.getReg .x19 = _
    rw [a.id,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,cell,Nat.shiftLeft_eq]; omega
  have run := symRun_reloc brefs rfl (CodeAt.sub hc.code 40 3 (by decide)) u (bv_reloc_off base 148 4108 160 rfl) (by
    simp only [Result.obligs,brefs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := brefs.res.st.toState u (brefs.res.pc.eval u + ((base+160)-4096#64))
  have mem (q : Word) : t.getMem q =
      if q = W (cell (2*i+1)+24) then W (r+1)
      else if q = W (cell (2*i)+24) then W (l+1) else s.getMem q := by
    have eq : cell (2*i+1)+24 = cell (2*i)+56 := by unfold cell; omega
    simp only [t,SymState.toState_getMem,brefs.res,memEval,Addr.eval,E.eval,
      addr,W,bv_ofNat_add (cell (2*i)) 24,bv_ofNat_add (cell (2*i)) 56,eq]
    unfold W at x y
    rw [← x,← y]; rfl
  refine ⟨t,pre.trans run,bv_reloc_off base 160 3964 28 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,?_,?_,?_⟩
  · change s.getReg .x8 <<< 1 = _
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftLeft_eq]; omega
  · intro p hp
    have miss (k : Nat) (hk : k = 2*i ∨ k = 2*i+1) : p ≠ W (cell k+24) := by
      have far : p.toNat < cell k+24 ∨ cell k+32 ≤ p.toNat :=
        hp (cell k+24,cell k+32) (by rcases hk with rfl|rfl <;> simp)
      rintro rfl
      rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at far
      omega
    rw [mem,if_neg (miss _ (Or.inr rfl)),if_neg (miss _ (Or.inl rfl))]
  · rw [Index,mem,if_neg,if_pos rfl]
    intro eq; simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,cell] at eq
    omega
  · rw [Index,mem,if_pos rfl]

theorem back (hc : Link im base) (pc : s.pc = base+172) {b : Nat} (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 1024) (a : At s (2*i+b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then base+28 else base+172) ∧
      At t (if b = 0 then 2*i+1 else i) ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc bdone rfl (CodeAt.sub hc.code 43 2 (by decide)) s pc trivial
  let u := bdone.res.st.toState s (bdone.res.pc.eval s + ((base+172)-4096#64))
  have ne : W (2*i+b) ≠ 1#64 := by
    intro eq; rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat] at eq; change _ = 1 at eq; omega
  have pu : u.pc = base+180 := by
    simp [u,SymState.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id,ne]
    exact bv_reloc_off base 172 4104 180 rfl
  have q := symRun_reloc bparity rfl (CodeAt.sub hc.code 45 2 (by decide)) u pu trivial
  let v := bparity.res.st.toState u (bparity.res.pc.eval u + ((base+180)-4096#64))
  have low : u.getReg .x8 &&& 1#64 = W b := by
    change s.getReg .x8 &&& 1#64 = W b
    rw [a.id,show 1#64 = BitVec.ofNat 64 (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have pv : v.pc = if b = 0 then base+188 else base+196 := by
    simp only [v,SymState.toState_pc,bparity.res,E.eval,CmpOp.eval,BinOp.eval,low]
    interval_cases b
    · exact bv_reloc_off base 180 4104 188 rfl
    · exact bv_reloc_off base 180 4112 196 rfl
  interval_cases b
  · refine ⟨_,(p.trans q).trans (symRun_reloc bright rfl (CodeAt.sub hc.code 47 2 (by decide)) v pv trivial),
      bv_reloc_off base 188 3936 28 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,fun _ => rfl⟩
    change s.getReg .x8 + 1#64 = W (2*i+1)
    rw [a.id]; exact ad8 _ _
  · refine ⟨_,(p.trans q).trans (symRun_reloc bup rfl (CodeAt.sub hc.code 49 2 (by decide)) v pv trivial),
      bv_reloc_off base 196 4072 172 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,fun _ => rfl⟩
    change s.getReg .x8 >>> 1 = W i
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega

theorem load (hc : Link im base) (pc : s.pc = base+44)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (addr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if s.getReg .x26 = 0 then base+80 else base+52) ∧
      RegsPreserved [.x21] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb := by
  have run := symRun_reloc bbase rfl (CodeAt.sub hc.code 11 2 (by decide)) s pc (by
    simp only [Result.obligs,bbase.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,?_,SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  · rw [SymState.toState_pc]
    change (if s.getReg .x26 == 0#64 then 4132#64 else 4104#64) + _ = _
    by_cases h : s.getReg .x26 = 0
    · simpa [h] using bv_reloc_off base 44 4132 80 rfl
    · simpa [show s.getReg .x26 ≠ 0#64 from h] using bv_reloc_off base 44 4104 52 rfl
  · simp only [SymState.toState_getReg,bbase.res,RegFile.get,E.eval,BinOp.eval,row,W,bv_ofNat_add (stateAddr i) 8]
    rw [← addr,W]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]

theorem call (hc : Link im base) (pc : s.pc = base+52)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (cnt : countAt s (stateAddr i) = n) (addr : s.getReg .x21 = W eb) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+216 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = base+76 ∧
      t.getReg .x25 = W n ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  have run := symRun_reloc bargs rfl (CodeAt.sub hc.code 13 5 (by decide)) s pc (by
    simp only [Result.obligs,bargs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := bargs.res.st.toState s (bargs.res.pc.eval s + ((base+52)-4096#64))
  have pv : v.pc = base+72 := bv_reloc_off base 52 4116 72 rfl
  have go := Steps.of_jal_ra (off := 144) ((CodeAt.fetch_at hc.code 18 0x090000ef#32 rfl v pv).trans rfl)
  refine ⟨_,run.trans go,?_,?_,fun _ => rfl,?_,?_,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 144 = _
    rw [pv,BitVec.add_assoc]; rfl
  · have g : RegsPreserved [.x10,.x11,.x13,.x17,.x25] s v := SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp at hr)).trans (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.code.2.1
    rw [BitVec.toNat_add,show (72+4#64).toNat = 76 from rfl]; omega
  · change v.getReg .x25 = _
    simp only [v,SymState.toState_getReg,bargs.res,RegFile.get,E.eval,BinOp.eval,row,W,bv_ofNat_add (stateAddr i) 24]
    rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact addr

theorem test (hc : Link im base) (pc : s.pc = base+76) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x17 = 0 then base+80 else base+212) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc btest rfl (CodeAt.sub hc.code 19 1 (by decide)) s pc trivial,?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x17 != 0#64 then 4232#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x17 = 0
  · simpa [h] using bv_reloc_off base 76 4100 80 rfl
  · simpa [show s.getReg .x17 ≠ 0#64 from h] using bv_reloc_off base 76 4232 212 rfl

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}

def Marked (s : MachineState) (eb : Nat) (es : List PEnt) :=
  EntsAt s eb es ∧ ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0

theorem Marked.move (a : Marked s eb es) (m : Eqr s t eb (eb+24*es.length)) :
    Marked t eb es :=
  ⟨a.1.congr m,fun j hj h => (fld_congr m hj).trans (a.2 j hj h)⟩

structure Keep (d : WalkPlan) (active : Bool) (s t : MachineState) : Prop where
  rows : Eqr s t 0x40000 0x60000
  lists : ∀ i, 2 ≤ i → i < 2*d.width → ∀ es : List PEnt, es.length ≤ d.capacity i →
    countAt s (stateAddr i) = es.length → Marked s (d.entry i) es →
      Marked t (d.entry i) es ∧ ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j
  copy : active = false → Eqr s t 0x700000 d.limit
  stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t

theorem Keep.count (a : Keep d active s t) (ih : i < 2*d.width) :
    countAt t (stateAddr i) = countAt s (stateAddr i) := by
  have b := d.bounds
  unfold countAt
  rw [a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]

theorem Keep.trans (a : Keep d active s t) (b : Keep d active t u) : Keep d active s u :=
  ⟨fun p l h => (b.rows p l h).trans (a.rows p l h),
    fun i il ih es r c m =>
      let x := a.lists i il ih es r c m
      let y := b.lists i il ih es r ((a.count ih).trans c) x.1
      ⟨y.1,fun j hj => (y.2 j hj).trans (x.2 j hj)⟩,
    fun f p l h => (b.copy f p l h).trans (a.copy f p l h),a.stable.trans b.stable⟩

theorem Keep.same (m : ∀ p, t.getMem p = s.getMem p) : Keep d active s t :=
  ⟨fun _ _ _ => m _,fun _ _ _ _ _ _ h =>
    ⟨h.move (fun _ _ _ => m _),fun _ _ => by unfold fld lw; rw [m]⟩,fun _ _ _ _ => m _,fun p _ => m p⟩

theorem Keep.heap (v : d.Valid) (m : MemEqOutside [(0x60000,0x70000)] s t) :
    Keep d active s t := by
  have b := d.bounds
  refine ⟨Eqr.of_out m (by decide) (by simp),?_,fun _ =>
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp),fun p hp => m p fun x hx => hp x (by simp at hx; simp [hx])⟩
  intro i il ih es room cnt data
  have lo := (v.1 i il ih).2.1
  have hi := WalkPlan.entry_room v il ih
  have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
  have q : Eqr s t (d.entry i) (d.entry i+24*es.length) :=
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp; omega)
  exact ⟨data.move q,fun _ hj => fld_congr q hj⟩

theorem Keep.sorted (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width) (limit : d.capacity i ≤ 10260)
    (room : es.length ≤ d.capacity i) (cnt : countAt s (stateAddr i) = es.length)
    (a : EntsAt s (d.entry i) es) (b : Marked t (d.entry i) es)
    (links : ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j)
    (mem : MemEqOutside [(0xeda000,0xeda000+8*es.length),(0xef2000,0xef2000+8*es.length),
      (d.entry i,d.entry i+24*es.length)] s t) : Keep d true s t := by
  have bounds := d.bounds
  have low := (v.1 i il ih).2.1
  have stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t := by
    have := WalkPlan.entry_room v il ih
    have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have size : es.length ≤ 10260 := room.trans limit
    intro p hp
    apply mem
    simp at hp ⊢
    omega
  refine ⟨Eqr.of_out mem (by decide) (by simp; omega),?_,by simp,stable⟩
  intro k kl kh xs size read data
  by_cases eq : i = k
  · subst k
    have len := read.symm.trans cnt
    refine ⟨?_,fun j hj => links j (by omega)⟩
    constructor
    · intro j hj
      have h := a j (by omega)
      have g := b.1 j (by omega)
      have f := data.1 j hj
      exact ⟨⟨g.1.1.trans (h.1.1.symm.trans f.1.1),
        g.1.2.1.trans (h.1.2.1.symm.trans f.1.2.1),f.1.2.2⟩,
        g.2.1.trans (h.2.1.symm.trans f.2.1),f.2.2⟩
    · intro j hj no
      have hj' : j < es.length := by omega
      apply b.2 j hj'
      rw [← Top.dup_iff a hj',← len,Top.dup_iff data.1 hj]
      exact no
  · have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have high := WalkPlan.entry_room v kl kh
    suffices q : Eqr s t (d.entry k) (d.entry k+24*xs.length) from
      ⟨data.move q,fun _ hj => fld_congr q hj⟩
    refine Eqr.of_out mem (by unfold MEMORY_BYTES; omega) ?_
    simp
    rcases lt_or_gt_of_ne eq with e|e
    · have := WalkPlan.slab_before v il e kh; omega
    · have := WalkPlan.slab_before v kl e ih; omega

structure ListAt (d : WalkPlan) (active : Bool) (s : MachineState) (i : Nat)
    (es : List PEnt) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d.entry i
  high : d.entry i+24*es.length ≤ d.limit
  data : EntsAt s (d.entry i) es
  sort : active = true → es.length ≤ d.capacity i ∧ countAt s (stateAddr i) = es.length ∧
    ∀ j < es.length, ¬ Twin es j → fld 48 s (d.entry i) j = 0

theorem ListAt.move (h : ListAt d active s i es) (v : d.Valid) (il : 2 ≤ i)
    (ih : i < 2*d.width) (f : Keep d active s t) : ListAt d active t i es := by
  have b := d.bounds
  have p := f.rows (stateAddr i+8) (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  refine ⟨by rw [W,p]; exact h.ptr,h.high,?_,?_⟩
  · cases active
    · have lo := (v.1 i il ih).2.1
      exact h.data.congr (fun _ l u => f.copy rfl _ (by omega) (lt_of_lt_of_le u h.high))
    · obtain ⟨r,c,m⟩ := h.sort rfl
      exact (f.lists i il ih es r c ⟨h.data,m⟩).1.1
  · intro eq
    obtain ⟨r,c,m⟩ := h.sort eq
    exact ⟨r,(f.count ih).trans c,(f.lists i il ih es r c ⟨h.data,m⟩).1.2⟩

def mode (active : Bool) : Word := if active then 1 else 0
def charge (active : Bool) (n : Nat) := if active then SFit.sortCost n else 0
def bad (active : Bool) (es : List PEnt) := active && !decide (es.map PEnt.v).Nodup

theorem sort (hc : Link im base) (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d true s i es)
    (pc : s.pc = base+52) (row : s.getReg .x9 = W (stateAddr i)) (eb : s.getReg .x21 = W (d.entry i)) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i) ∧ Steps im s k k t ∧
      t.pc = (if bad true es then base+212 else base+80) ∧
      RegsPreserved (.x1 :: .x25 :: leafClob) s t ∧ Keep d true s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  classical
  have bounds := d.bounds
  obtain ⟨cap,cnt,marks⟩ := a.sort rfl
  obtain ⟨w,rw',pw,gw,mw,ra,len,ta,tc,addr,flag⟩ := call hc pc row (by omega) cnt eb
  have data := a.move v il ih (Keep.same mw)
  obtain ⟨x,n,bill,rx,hit,changed,px,gx,mx⟩ := sort_spec hc.sort
    (geometry v il ih cap (by omega)) pw len ta tc addr flag
  have dup : (∃ j < es.length, Dup (keyAt w (d.entry i)) es.length j) ↔ ∃ j < es.length, Twin es j :=
    ⟨fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mp h⟩,
      fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mpr h⟩⟩
  have fields (j : Nat) (hj : j < es.length) : Top.LwM es j
      (w.getMem (W (d.entry i + 24*j + 16))) (x.getMem (W (d.entry i + 24*j + 16))) := by
    unfold Top.LwM W
    rw [(changed j hj).2.2]
    split
    · exact Or.inr ⟨rfl,(Top.dup_iff data.data hj).mp (by assumption)⟩
    · exact Or.inl BitVec.or_zero
  have marked : Marked x (d.entry i) es := by
    constructor
    · intro j hj
      obtain ⟨lo,hi,_⟩ := changed j hj
      have low : lw x (d.entry i) j % 2^32 = lw w (d.entry i) j % 2^32 := (fields j hj).f32.2
      simpa only [EntAt,Val,lo,hi,low] using data.data j hj
    · intro j hj no
      have same := (fields j hj).resolve_right (fun h => no h.2)
      unfold fld lw
      rw [show x.getMem (BitVec.ofNat 64 (d.entry i + 24*j + 16)) = _ from same]
      exact (data.sort rfl).2.2 j hj no
  obtain ⟨y,ry,py,gy,my⟩ := test hc (px.trans ra)
  have cost := sort_cost cap
  refine ⟨y,_,by omega,(rw'.trans rx).trans ry,?_,?_,?_,?_⟩
  · rw [hit] at py
    by_cases h : ∃ j < es.length, Twin es j
    · obtain ⟨j,hj,twin⟩ := h
      have nd : ¬ (es.map PEnt.v).Nodup := fun g => (Top.nodup_iff es).mp g j hj twin
      simpa [bad,nd,if_pos (dup.mpr ⟨j,hj,twin⟩)] using py
    · have nd := (Top.nodup_iff es).mpr fun j hj tw => h ⟨j,hj,tw⟩
      simpa [bad,if_neg (dup.not.mpr h),nd] using py
  · intro r hr
    have g : RegsPreserved (.x1 :: .x25 :: leafClob) s x := gw.trans gx (by decide) (by decide)
    exact (gy r).trans (g r hr)
  · have f := Keep.sorted v il ih room cap (data.sort rfl).2.1 data.data
      marked (fun j hj => (fields j hj).f32.1) mx
    exact ((Keep.same mw).trans f).trans (Keep.same my)
  · intro p out
    refine (my p).trans ((mx p ?_).trans (mw p))
    simp at out ⊢
    omega

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}
theorem gate (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d active s i es)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) :
    ∃ t k, k ≤ charge active (d.capacity i)+6 ∧ Steps im s k k t ∧
      t.pc = (if bad active es then base+212 else base+80) ∧
      At t i ∧ t.getReg .x26 = mode active ∧ t.getReg .x20 = W (cell i) ∧ t.getReg .x21 = W (d.entry i) ∧
      t.getReg .x2 = s.getReg .x2 ∧ Keep d active s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  have b := d.bounds
  obtain ⟨v,rv,pv,gv,mv,addr,slot⟩ := visit hc pc atRow
  obtain ⟨w,rw',pw,gw,mw,ptr⟩ := load hc pv addr (by omega) (eb := d.entry i) (by rw [mv]; exact a.ptr)
  have g : RegsPreserved [.x9,.x20,.x21] s w := gv.trans gw (by decide) (by decide)
  have m (p : Word) := (mw p).trans (mv p)
  have atW : At w i := ⟨(g _ (by decide)).trans atRow.id,(g _ (by decide)).trans atRow.table,
    (g _ (by decide)).trans atRow.heap⟩
  have f := (g _ (by decide : Reg.x26 ∉ [Reg.x9,.x20,.x21])).trans flag
  have x20 := (gw _ (by decide)).trans slot
  rw [gv _ (by decide),flag] at pw
  cases active
  · exact ⟨w,6,le_rfl,rv.trans rw',by simpa [mode,bad] using pw,atW,f,x20,ptr,
      g _ (by decide),Keep.same m,fun p _ => m p⟩
  · obtain ⟨t,k,bill,run,pt,gt,keep,mem⟩ := sort hc h il ih room (a.move h il ih (Keep.same m))
      (by simpa [mode] using pw) ((gw _ (by decide)).trans addr) ptr
    exact ⟨t,_,by unfold charge; simp; omega,(rv.trans rw').trans run,pt,
      ⟨(gt _ (by decide)).trans atW.id,(gt _ (by decide)).trans atW.table,(gt _ (by decide)).trans atW.heap⟩,
      (gt _ (by decide)).trans f,(gt _ (by decide)).trans x20,(gt _ (by decide)).trans ptr,
      (gt _ (by decide)).trans (g _ (by decide)),(Keep.same m).trans keep,fun p hp => (mem p hp).trans (m p)⟩

def RowEnd (base : Word) (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then base+172 else base+148)

theorem row (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) {tip : Bool}
    (a : ListAt d active s i (es.mapIdx (record tip))) (sel : j < es.length)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) (ix : Index s i j) :
    ∃ t k, k ≤ charge active (d.capacity i)+23 ∧ Steps im s k k t ∧
      Frame d i s t ∧ Keep d active s t ∧ t.getReg .x26 = mode active ∧
      (if bad active es then t.pc = base+212 else RowEnd base t i j (record tip j (es.getD j default))) := by
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  obtain ⟨y,k,bill,run,py,ay,fy,p20,p21,sp,f,m⟩ := gate hc h il ih room a pc atRow flag
  have same : (es.mapIdx (record tip)).map PEnt.v = es.map PEnt.v := by
    apply List.ext_getElem <;> simp [record]
  rw [bad,same] at py
  change y.pc = (if bad active es then base+212 else base+80) at py
  have spend : MemEqOutside (edits d i) s y :=
    fun p hp => m p fun r hr => hp r (List.mem_cons_of_mem _ hr)
  split
  next dup =>
    exact ⟨y,_,by omega,run,Frame.of_row h il ih sp spend,f,fy,by rw [if_pos dup] at py; exact py⟩
  next uniq =>
    rw [if_neg uniq] at py
    have data := a.move h il ih f
    have ent : EntAt y (d.entry i) j (record tip j (es.getD j default)) := by
      have e := data.data j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have idx : Index y i j := by
      unfold Index
      rw [m]
      · exact ix
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    obtain ⟨z1,r1,p1,g1,m1,x6,x7⟩ := index hc py (by omega) p20 p21 idx
    have ent' := ent.congr (n := es.length) (t := z1) (fun _ _ _ => m1 _) sel
    obtain ⟨z2,r2,p2,g2,m2,l,r,li,ri⟩ := value hc p1 x7 (h.1 i il ih).1
      (by have hi := a.high; rw [List.length_mapIdx] at hi; unfold MEMORY_BYTES; omega) ent'
    obtain ⟨t,r3,p3,g3,m3,done⟩ := write hc p2 (by omega)
      ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20)) ((g2 _ (by decide)).trans x6) l r ent.1.2.2
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19 ∨ q = .x26) :
        t.getReg q = y.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl|rfl <;>
        exact (g3 _).trans ((g2 _ (by decide)).trans (g1 _ (by decide)))
    have fh : Keep d active z2 t := Keep.heap h (Top.out_sub m3 (by
      simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false,cell]; omega))
    refine ⟨t,_,by omega,((run.trans r1).trans r2).trans r3,
      Frame.of_row h il ih ((keep _ (.inl rfl)).trans sp) ?_,
      ((f.trans (Keep.same m1)).trans (Keep.same m2)).trans fh,(keep _ (by simp)).trans fy,
      done,⟨(keep _ (by simp)).trans ay.id,(keep _ (by simp)).trans ay.table,(keep _ (by simp)).trans ay.heap⟩,
      (g3 _).trans li,(g3 _).trans ri,?_⟩
    · exact fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
        ((m2 p).trans ((m1 p).trans (spend p hp)))
    · rw [ri] at p3
      have lt := ent.2.2.2
      have iff0 : W (record tip j (es.getD j default)).ri = 0 ↔
          (record tip j (es.getD j default)).ri = 0 := by
        rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
      simpa only [iff0] using p3

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}

def budget (active : Bool) (tr : Tr) :=
  (if active then SFit.sortTree false tr else 0) + 48*nodes tr

def Walk (im : Image) (base : Word) (d : WalkPlan) (active : Bool) (orig : MachineState)
    (tr : Tr) (i : Nat) (st : PSt) (j : Nat) :=
  ∀ s, s.pc = base+28 → At s i → Index s i j → s.getReg .x26 = mode active → Keep d active orig s →
    ∃ t k, k ≤ budget active tr ∧ Steps im s k k t ∧ Frame d i s t ∧ Keep d active s t ∧
      t.getReg .x26 = mode active ∧ (if active && st.twins then t.pc = base+212 else
        t.pc = base+172 ∧ At t i ∧ Placed t (st.pick j) i)

theorem pair (hc : Link im base) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Walk im base d active orig tl (2*i) l x) (R : Walk im base d active orig tr (2*i+1) r y)
    (pc : s.pc = base+28) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (flag : s.getReg .x26 = mode active) (keep : Keep d active orig s) :
    ∃ t k, k ≤ budget active tl + budget active tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧
      Keep d active s t ∧ t.getReg .x26 = mode active ∧ Slot s t i ∧
      (if active && (l.twins || r.twins) then t.pc = base+212 else
        t.pc = base+172 ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,kn,fv,out⟩ := L s pc a ix flag keep
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  rw [Bool.and_or_distrib_left]
  cases eq : active && l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,xu,mu⟩ := back hc out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have ku := kn.trans (Keep.same mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    obtain ⟨w,m,bm,rm,fm,km,fw,res⟩ := R u pu au sy (xu.trans fv) (keep.trans ku)
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : active && r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,xt,mt⟩ := back hc res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        (ku.trans km).trans (Keep.same mt),xt.trans fw,fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,ku.trans km,fw,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simp only [Bool.true_or,if_true]
    exact ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),kn,fv,sn,out⟩

def Source (d : WalkPlan) (active : Bool) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip n, i, .tip es => i < 2*d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record true))
  | .join _ n tl tr, i, .join es l r _ _ =>
    i < d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record false)) ∧
      Source d active s tl (2*i) l ∧ Source d active s tr (2*i+1) r
  | _,_,_ => False

theorem check (hc : Link im base) (h : d.Valid) {tr : Tr} {st : PSt}
    (data : Source d active orig tr i st)
    (wf : Wf tr st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Walk im base d active orig tr i st j := by
  have b := d.bounds
  induction tr generalizing i j st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s pc atRow ix flag keep
      obtain ⟨ih,cap,src⟩ := data
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.cap)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,kt,ft,?_⟩
      · cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] at bill ⊢ <;> omega
      rw [PSt.twins]; unfold bad at res
      split at res <;> rename_i cond
      · rw [if_pos cond]; exact res
      · rw [if_neg cond,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s pc atRow ix flag keep
      obtain ⟨hi,cap,src,sl,sr⟩ := data
      have ih : i < 2*d.width := by omega
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.1)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      have cost : budget active (.join m n l r) =
          charge active n + budget active l + budget active r + 48 := by
        cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] <;> omega
      rw [cost]
      have cond : (active && (PSt.join es u v step qs).twins) =
          (bad active es || active && (u.twins || v.twins)) := by
        simp only [PSt.twins,bad,Bool.or_assoc,Bool.and_or_distrib_left]
      rw [cond]
      cases dup : bad active es
      · rw [dup,if_neg (by decide)] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := (wf.1 e (getD_mem sel)).2
        obtain ⟨w,pre,pw,aw,sp,xw,mem,xl,xr⟩ := descend hc (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        have fw := frame.addRefs (by omega) hi sp mem
        have kw : Keep d active s w := kt.trans (Keep.heap h (Top.out_sub mem (by
          simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
            implies_true,and_true,false_and,exists_false,or_false,cell]; omega)))
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl sl wf.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr sr wf.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',bound,go,f,kz,fz,slot,out⟩ := pair hc (i := i) (by omega) hi lc rc pw aw xl xr
          (xw.trans ft) (keep.trans kw)
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,kw.trans kz,fz,?_⟩
        rw [Bool.false_or]
        split at out <;> rename_i branch
        · rw [if_pos branch]; exact out
        · rw [if_neg branch,PSt.pick]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move slot⟩,out.2.2⟩
      · rw [dup,if_pos rfl] at res
        simp only [Bool.true_or,if_true]
        exact ⟨t,q,by omega,run,frame,kt,ft,res⟩

open Packed.Setup (d3)
variable {stop : Word} {m : Nat} {l r : Tr} {ys : List (List Node)}

def rootTail : List (BitVec 32) :=
  [0x0140006f#32,0x00060c13#32,0x00038c93#32,0x00000d13#32,
    0xcf5ff06f#32,0x00000513#32,0xdb5ff06f#32]

def code (ret : BitVec 32) (tail : List (BitVec 32)) :=
  (body ++ ([ret,0x24c0006f#32] ++ (CODE_sort ++ (batchMatchCode ++ rootTail)))) ++ tail

theorem code_length (ret : BitVec 32) (tail : List (BitVec 32)) :
    (code ret tail).length = 200 + tail.length := List.length_append

def Return (base stop : Word) (w : BitVec 32) :=
  ∃ off, decodeInstruction w = some (.base (.JAL .x0 off)) ∧ base+208+signExtend21 off = stop

/-- Yukon R-t1: the selector with both exit words as parameters (the signer's jump to its sp dispatchers). -/
def codeW (ret bat : BitVec 32) (tail : List (BitVec 32)) :=
  (body ++ ([ret,bat] ++ (CODE_sort ++ (batchMatchCode ++ rootTail)))) ++ tail

theorem codeW_length (ret bat : BitVec 32) (tail : List (BitVec 32)) :
    (codeW ret bat tail).length = 200 + tail.length := List.length_append

/-- Yukon R-t1: an exit word reaches `q` (keygen: one jump; signer: jump and sp dispatcher), for sp ≥ 0xfa0000. -/
def Exit (im : Image) (p q : Word) : Prop :=
  ∀ s : MachineState, s.pc = p → 0xfa0000 ≤ (s.getReg .x2).toNat →
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = q ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a

structure Installed (im : Image) (base stop : Word) : Prop extends Link im base where
  leave : Exit im (base+208) stop
  batch : Exit im (base+212) (base+800)
  root : CodeAt im (base+504) batchMatchCode
  last : CodeAt im (base+772) rootTail

theorem installW {r b : BitVec 32} {tail : List (BitVec 32)}
    (hc : CodeAt im base (codeW r b tail))
    (leave : CodeAt im (base+208) [r] → Exit im (base+208) stop)
    (batch : CodeAt im (base+212) [b] → Exit im (base+212) (base+800)) :
    Installed im base stop ∧ CodeAt im (base+800) tail := by
  obtain ⟨prefixCode,rest⟩ := Survive.Fold91.split_code hc
  have main := CodeAt.sub prefixCode 0 52 (by change _ ≤ 200; decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at main
  exact ⟨⟨⟨main,CodeAt.sub prefixCode 54 72 (by change _ ≤ 200; decide)⟩,leave (CodeAt.sub prefixCode 52 1 (by change _ ≤ 200; decide)),
    batch (CodeAt.sub prefixCode 53 1 (by change _ ≤ 200; decide)),CodeAt.sub prefixCode 126 67 (by change _ ≤ 200; decide),
    CodeAt.sub prefixCode 193 7 (by change _ ≤ 200; decide)⟩,rest⟩

theorem linkW {r b : BitVec 32} {tail : List (BitVec 32)} (hc : CodeAt im base (codeW r b tail)) :
    Link im base ∧ CodeAt im (base+208) [r] ∧ CodeAt im (base+212) [b] ∧ CodeAt im (base+800) tail := by
  obtain ⟨prefixCode,rest⟩ := Survive.Fold91.split_code hc
  have main := CodeAt.sub prefixCode 0 52 (by change _ ≤ 200; decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at main
  exact ⟨⟨main,CodeAt.sub prefixCode 54 72 (by change _ ≤ 200; decide)⟩,
    CodeAt.sub prefixCode 52 1 (by change _ ≤ 200; decide),CodeAt.sub prefixCode 53 1 (by change _ ≤ 200; decide),rest⟩

theorem exit_of_jump {w : BitVec 32} (c : CodeAt im (base+208) [w]) (ret : Return base stop w) :
    Exit im (base+208) stop := by
  intro s pc _
  obtain ⟨off,dec,target⟩ := ret
  have read := (CodeAt.fetch_at c 0 w rfl s (by simpa using pc)).trans dec
  have go : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC stop) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    exact congrArg s.setPC target
  exact ⟨_,1,by decide,Steps.step read go (Steps.refl _),rfl,fun _ _ => rfl,fun _ => rfl⟩

shrincs_block bbatch := symRun {} [0x24c0006f#32] 0x1000#64 1
shrincs_block bmiss := symRun {} (rootTail.take 1) 0x1000#64 1
shrincs_block bhit := symRun {} ((rootTail.drop 1).take 4) 0x1000#64 4
shrincs_block bfail := symRun {} ((rootTail.drop 5).take 2) 0x1000#64 2

theorem batch_of_jump (c : CodeAt im (base+212) [0x24c0006f#32]) : Exit im (base+212) (base+800) :=
  fun s pc _ => ⟨_,1,by decide,symRun_reloc bbatch rfl c s pc trivial,bv_reloc_off base 212 4684 800 rfl,
    fun r _ => SymState.regsPreserved (clob := []) rfl s _ r (by simp),fun _ => rfl⟩

theorem install {w : BitVec 32} {tail : List (BitVec 32)}
    (hc : CodeAt im base (code w tail)) (ret : Return base stop w) :
    Installed im base stop ∧ CodeAt im (base+800) tail :=
  installW hc (fun c => exit_of_jump c ret) batch_of_jump

theorem leave (hc : Installed im base stop) (pc : s.pc = base+208) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = stop ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  hc.leave s pc hi

theorem enter_batch (hc : Installed im base stop) (pc : s.pc = base+212) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = base+800 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨t,n,le,run,pt,g,m⟩ := hc.batch s pc hi
  exact ⟨t,n,le,run,pt,g _ (by simp),m⟩

theorem miss (hc : Installed im base stop) (pc : s.pc = base+504+268) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 7 ∧ Steps im s n n t ∧ Picked stop (s.getReg .x2) t none ∧ ∀ p, t.getMem p = s.getMem p := by
  have go := symRun_reloc bmiss rfl (CodeAt.sub hc.last 0 1 (by decide)) s
    (by rw [BitVec.add_assoc] at pc; simpa using pc) trivial
  let v := bmiss.res.st.toState s (bmiss.res.pc.eval s + ((base+772+0#64)-4096#64))
  have pv : v.pc = base+772+20 := bv_reloc_pc0 (base+772+0#64) 20 |>.trans (by rw [BitVec.add_zero])
  have no := symRun_reloc bfail rfl (CodeAt.sub hc.last 5 2 (by decide)) v pv trivial
  let w := bfail.res.st.toState v (bfail.res.pc.eval v + ((base+772+20)-4096#64))
  have pw : w.pc = base+208 := by
    unfold w
    rw [SymState.toState_pc,BitVec.add_assoc base]
    exact bv_reloc_off base 792 3512 208 rfl
  obtain ⟨t,n,le,run,pt,g,m⟩ := leave hc pw (show 0xfa0000 ≤ (w.getReg .x2).toNat from hi)
  exact ⟨t,3+n,by omega,(go.trans no).trans run,⟨pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl⟩,
    fun a => (m a).trans rfl⟩

theorem hit (hc : Installed im base stop) (pc : s.pc = base+504+272) {x y : Nat}
    (xl : s.getReg .x12 = W (x+1)) (yr : (s.getReg .x7).toNat = y+1) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base+8 ∧ t.getReg .x24 = W (x+1) ∧ t.getReg .x25 = W (y+1) ∧
      t.getReg .x26 = mode false ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p : s.pc = base+772+4 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc base 772]; rfl
  refine ⟨_,symRun_reloc bhit rfl (CodeAt.sub hc.last 1 4 (by decide)) s p trivial,?_,?_,?_,rfl,rfl,fun _ => rfl⟩
  · rw [SymState.toState_pc,BitVec.add_assoc base]
    exact bv_reloc_off base 776 3328 8 rfl
  · exact xl
  · change s.getReg .x7 = _
    rw [← yr]; simp [W]

theorem start (hc : Link im base) (pc : s.pc = base) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ p, t.getMem p = s.getMem p) ∧
      (if s.getReg .x24 = 0 then t.pc = base+212 else
        t.pc = base+8 ∧ t.getReg .x26 = mode true ∧ t.getReg .x24 = s.getReg .x24 ∧
        t.getReg .x25 = s.getReg .x25) := by
  have read := CodeAt.sub hc.code 0 1 (by decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at read
  have go := symRun_reloc bgate rfl read s pc trivial
  let v := bgate.res.st.toState s (bgate.res.pc.eval s + (base-4096#64))
  have pv : v.pc = if s.getReg .x24 = 0 then base+212 else base+4 := by
    change (if s.getReg .x24 == 0#64 then 4308#64 else 4100#64) + _ = _
    by_cases h : s.getReg .x24 = 0
    · simpa [h] using bv_reloc_pc0 base 212
    · simpa [show s.getReg .x24 ≠ 0#64 from h] using bv_reloc_pc0 base 4
  by_cases h : s.getReg .x24 = 0
  · rw [if_pos h] at pv
    exact ⟨v,1,by decide,go,rfl,fun _ => rfl,by rw [if_pos h]; exact pv⟩
  · rw [if_neg h] at pv
    have set := symRun_reloc bmode rfl (CodeAt.sub hc.code 1 1 (by decide)) v pv trivial
    exact ⟨_,2,le_rfl,go.trans set,rfl,fun _ => rfl,by rw [if_neg h]; exact
      ⟨bv_reloc_off base 4 4100 8 rfl,rfl,rfl,rfl⟩⟩

theorem init (hc : Link im base) (pc : s.pc = base+8) {x y : Nat}
    (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = base+28 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      MemEqOutside [(0x60040,0x60080)] s t := by
  have run := symRun_reloc binit rfl (CodeAt.sub hc.code 2 5 (by decide)) s pc (by
    simp only [Result.obligs,binit.res,Oblig.all])
  refine ⟨_,run,bv_reloc_off base 8 4116 28 rfl,⟨rfl,rfl,rfl⟩,xl,yr,rfl,rfl,?_⟩
  intro p hp
  have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
  have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
  have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
  simp only [SymState.toState_getMem,binit.res,memEval,Addr.eval,E.eval]
  change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
  rw [if_neg b,if_neg a]

theorem success (hc : Installed im base stop) (pc : s.pc = base+172) (a : At s 1)
    (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 7 ∧ Steps im s n n t ∧ t.pc = stop ∧ t.getReg .x10 = 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc bdone rfl (CodeAt.sub hc.code 43 2 (by decide)) s pc trivial
  let v := bdone.res.st.toState s (bdone.res.pc.eval s + ((base+172)-4096#64))
  have pv : v.pc = base+204 := by
    simp only [v,SymState.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id]
    exact bv_reloc_off base 172 4128 204 rfl
  have q := symRun_reloc bsuccess rfl (CodeAt.sub hc.code 51 1 (by decide)) v pv trivial
  let x := bsuccess.res.st.toState v (bsuccess.res.pc.eval v + ((base+204)-4096#64))
  have px : x.pc = base+208 := bv_reloc_off base 204 4100 208 rfl
  obtain ⟨t,n,le,run,pt,g,m⟩ := leave hc px (show 0xfa0000 ≤ (x.getReg .x2).toNat from hi)
  exact ⟨t,3+n,by omega,(p.trans q).trans run,pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl,
    fun a => (m a).trans rfl⟩

theorem rooms (shape : htShape 3 = .join m n l r) :
    Room l ∧ Room r ∧ nodes l + nodes r ≤ 1022 := by
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have b := node_bound loc
  rw [nodes] at b
  have eq : Tr.join (mMod 3 1) (mTop 3)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r := shape
  obtain ⟨_,_,ll,rr⟩ := Tr.join.inj eq
  refine ⟨?_,?_,by omega⟩
  · rw [← ll]; exact shape_room (z := 3) (by decide) _ _ _ (by decide)
  · rw [← rr]; exact shape_room (z := 3) (by decide) _ _ _ (by decide)

def fee (active : Bool) (l r : Tr) :=
  (if active then SFit.sortTree false l + SFit.sortTree false r else 0) + 50000

theorem select (hc : Installed im base stop) {a b : PSt} {x y : Nat}
    (shape : htShape 3 = .join m n l r) (wl : Wf l a) (wr : Wf r b)
    (sl : Source d3.top active orig l 2 a) (sr : Source d3.top active orig r 3 b)
    (ix : x < a.es.length) (iy : y < b.es.length)
    (pc : s.pc = base+8) (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1))
    (flag : s.getReg .x26 = mode active) (keep : Keep d3.top active orig s)
    (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t k, k ≤ fee active l r ∧ Steps im s k k t ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside (ranges d3.top) s t ∧
      (if active && (a.twins || b.twins) then t.pc = base+800 ∧ Keep d3.top active orig t
       else Picked stop (s.getReg .x2) t (some (a.pick x,b.pick y))) := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨rl,rr,size⟩ := rooms shape
  obtain ⟨v,pre,pv,av,xv,yv,sp,fv,mv⟩ := init hc.toLink pc xl yr
  have kv : Keep d3.top active s v := Keep.heap valid (Top.out_sub mv (by simp))
  have left := check hc.toLink valid sl wl rl (by decide) ix
  have right := check hc.toLink valid sr wr rr (by decide) iy
  obtain ⟨w,n',cost,run,fr,kw,_,_,out⟩ := pair hc.toLink (i := 1) le_rfl (by decide) left right
    pv av xv yv (fv.trans flag) (keep.trans kv)
  have charge' : n'+12 ≤ fee active l r := by
    cases active <;> simp [budget,fee] at cost ⊢ <;> omega
  have mem : MemEqOutside (ranges d3.top) s w :=
    (Top.out_sub (r₂ := ranges d3.top) mv (by simp [ranges,cell]; decide)).trans fr.mem
  have hw : 0xfa0000 ≤ (w.getReg .x2).toNat := by rw [fr.sp,sp]; exact hi
  split at out <;> rename_i cond
  · obtain ⟨t,n0,le0,go,pt,st,mt⟩ := enter_batch hc out hw
    refine ⟨t,_,by omega,(pre.trans run).trans go,st.trans (fr.sp.trans sp),
      fun p hp => (mt p).trans (mem p hp),?_⟩
    rw [if_pos cond]
    exact ⟨pt,((keep.trans kv).trans kw).trans (Keep.same mt)⟩
  · obtain ⟨t,n0,le0,go,pt,flag',st,mt⟩ := success hc out.1 out.2.1 hw
    have stack := st.trans (fr.sp.trans sp)
    refine ⟨t,_,by omega,(pre.trans run).trans go,stack,fun p hp => (mt p).trans (mem p hp),?_⟩
    rw [if_neg cond]
    exact ⟨pt,stack,flag',Placed.output (out.2.2.1.move fun _ _ _ _ _ _ => mt _),
      Placed.output (out.2.2.2.move fun _ _ _ _ _ _ => mt _)⟩

theorem Keep.inputs (keep : Keep d active s t) : RowFrame d s t := by
  have b := d.bounds
  constructor
  · intro j hj off ho _
    exact keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  · intro z lo hi
    apply keep.stable
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp
    omega

theorem Keep.links (keep : Keep d active s t) {tr : Tr} {st : PSt} {k x : Nat}
    (rows : Rows d s ys tr i k x) (data : Packed.TreeAt d s tr i st)
    (ev : Even tr st) (il : 2 ≤ i) :
    ∀ j < st.es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j := by
  have list {es : List PEnt} {tip : Bool} (hi : i < 2*d.width)
      (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) :
      ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j := by
    have read := keep.lists i il hi (es.mapIdx (record tip)) (by simpa using cap)
      (by simpa using cnt) ⟨saved.1,fun j hj _ => saved.2 j hj⟩
    simpa using read.2
  cases tr <;> cases st
  · exact list rows.2.1 data.1 data.2 (rows.2.2.1.symm ▸ ev)
  · exact data.elim
  · exact data.elim
  · exact list (by have := rows.2.1; omega) data.1 data.2.1 (rows.2.2.1.symm ▸ ev.1)

theorem Keep.queues (keep : Keep d active s t) (v : d.Valid)
    {k side : Nat} (kl : 1 ≤ k) (kh : k < d.width) (hs : side < 2)
    (q : Queues s (d.bucket k) (d.modulus k) side (d.entry i) es es.length)
    (links : ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j) :
    Queues t (d.bucket k) (d.modulus k) side (d.entry i) es es.length := by
  have b := d.bounds
  have ⟨lo,hi⟩ := WalkPlan.bucket_room v kl kh
  have align := (v.2 k kl kh).1
  have low := (v.1 2 le_rfl (by omega)).2.1
  have room := WalkPlan.entry_room v (i := 2) le_rfl (by omega)
  intro x hx
  have read (z : Nat) (hz : z ≤ 2) :
      t.getHalfword (W (Packed.slot (d.bucket k) x side+z)) = s.getHalfword (W (Packed.slot (d.bucket k) x side+z)) := by
    rw [MachineState.getHalfword,keep.stable]
    · rfl
    unfold W Packed.slot
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    simp
    omega
  exact ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (q x hx).1,
    (congrArg BitVec.toNat (read 2 (by decide))).trans (q x hx).2.1,
    Chain.congr (fun j hj => links j (List.mem_range.mp (List.mem_filter.mp hj).1)) (q x hx).2.2⟩

theorem Keep.cursor (keep : Keep d active s t) {st : Nat} {q : List (Nat × Nat)}
    {a b : PSt} (hi : i < d.width) (cq : Cursor d s i st q)
    (pairs : ∀ p ∈ q, p.1 < a.es.length ∧ p.2 < b.es.length)
    (left : ∀ j < a.es.length, fld 32 t (d.entry (2*i)) j = fld 32 s (d.entry (2*i)) j)
    (right : ∀ j < b.es.length, fld 32 t (d.entry (2*i+1)) j = fld 32 s (d.entry (2*i+1)) j) :
    Cursor d t i st q := by
  have bounds := d.bounds
  obtain ⟨sel,xs,hd,ch,eq⟩ := cq
  refine ⟨by rw [keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),sel],
    xs,by rw [keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),hd],
    Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at pairs
  have h := pairs _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at h
    exact left j h.1
  · rw [e]
    rw [if_pos (by omega)] at h
    exact right j h.2

def Restored (d : WalkPlan) (t : MachineState) : Tr → Nat → PSt → Prop
  | .tip _, i, .tip es =>
    countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record true))
  | .join m _ tl tr, i, .join es a b st q =>
    countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record false)) ∧
    Cursor d t i st q ∧ Packed.Children d t i m a b ∧
    Restored d t tl (2*i) a ∧ Restored d t tr (2*i+1) b
  | _,_,_ => False

theorem Keep.resume (keep : Keep d active s t) (v : d.Valid)
    {tr : Tr} {st : PSt} {k x : Nat} (rows : Rows d s ys tr i k x)
    (data : Packed.TreeAt d s tr i st) (ev : Even tr st) (wf : Wf tr st) (il : 2 ≤ i) :
    Restored d t tr i st := by
  have list {i : Nat} {es : List PEnt} {tip : Bool} (lo : 2 ≤ i) (hi : i < 2*d.width)
      (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) :
      countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record tip)) :=
    ⟨(keep.count hi).trans cnt,(keep.lists i lo hi _ (by simpa using cap)
      (by simpa using cnt) ⟨saved.1,fun j hj _ => saved.2 j hj⟩).1⟩
  induction tr generalizing i st k x with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es => exact list il rows.2.1 data.1 data.2 (rows.2.2.1.symm ▸ ev)
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es a b step q =>
      obtain ⟨lo,hi,cap,md,_,_,_,rl,rr⟩ := rows
      obtain ⟨cnt,saved,cur,qq,left,right⟩ := data
      have al := keep.links rl left ev.2.2.2.1 (by omega)
      have ar := keep.links rr right ev.2.2.2.2 (by omega)
      obtain ⟨count,marked⟩ := list il (by omega) cnt saved (cap.symm ▸ ev.1)
      subst m
      exact ⟨count,marked,keep.cursor hi cur wf.2.1 al ar,
        ⟨keep.queues v lo hi (by decide) qq.1 al,keep.queues v lo hi (by decide) qq.2 ar⟩,
        hl rl left ev.2.2.2.1 wf.2.2.1 (by omega),hr rr right ev.2.2.2.2 wf.2.2.2 (by omega)⟩

variable {v a : MachineState} {fill : Word} {h : HalfP} {sp : Word}

theorem lazy_source {tr : Tr} {st : PSt} {k x : Nat} (valid : d.Valid)
    (hd : d.Descriptors orig ys) (rows : Rows d orig ys tr i k x)
    (data : Packed.TreeAt d orig tr i st) (ev : Even tr st) (il : 2 ≤ i) :
    Source d true orig tr i st := by
  have b := d.bounds
  have list {i : Nat} (lo : 2 ≤ i) (hi : i < 2*d.width) {tip : Bool} {es : List PEnt}
      (cnt : countAt orig (stateAddr i) = es.length) (saved : Saved orig (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) : ListAt d true orig i (es.mapIdx (record tip)) := by
    have := WalkPlan.entry_room valid lo hi
    have := (WalkPlan.bucket_room valid (i := 1) le_rfl (by omega)).2
    exact ⟨(hd.2 i lo hi).2,by rw [List.length_mapIdx]; omega,saved.1,
      fun _ => ⟨by simpa using cap,by simpa using cnt,fun j hj _ => saved.2 j hj⟩⟩
  induction tr generalizing i st k x with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es =>
      obtain ⟨_,hi,cap,_⟩ := rows
      exact ⟨hi,cap,list il hi data.1 data.2 (cap.symm ▸ ev)⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      obtain ⟨_,hi,cap,_,_,_,_,sl,sr⟩ := rows
      exact ⟨hi,cap,list il (by omega) data.1 data.2.1 (cap.symm ▸ ev.1),
        hl sl data.2.2.2.2.1 ev.2.2.2.1 (by omega),hr sr data.2.2.2.2.2 ev.2.2.2.2 (by omega)⟩

def writes := [(0x1000,0x1060),(0x40000,0x100000),(0x700000,0xfa0000)]

theorem widen (h : MemEqOutside (ranges d) s t) : MemEqOutside writes s t := by
  have b := d.bounds
  intro p out
  apply h
  simp [ranges,cell,writes] at out ⊢
  omega

theorem before (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : Routed base u a h) : MemEqOutside writes s a ∧ a.getReg .x2 = s.getReg .x2 := by
  refine ⟨?_,(route.regs _ (by decide)).trans (ready.stack.trans entered.sp)⟩
  intro p out
  have old := entered.mem.trans ready.mem
  exact (route.mem p).trans (old p (by simp [writes,Setup.ranges] at out ⊢; omega))

def allowance (tr : Tr) (st : PSt) :=
  960*tr.hardAt + (SFit.sortTree true tr - SFit.sortTree false tr) + 3650000 - 192*tot st

theorem child_room (shape : htShape 3 = .join m n l r)
    (el : Even l h.l) (er : Even r h.r) :
    allowance l h.l + allowance r h.r + Top.rootCost l r + 50004 +
      fee true l r + 12 + 192*(tot h.l + tot h.r) ≤ topBudget := by
  have le (t : Tr) : SFit.sortTree false t ≤ SFit.sortTree true t := by
    induction t <;> simp only [SFit.sortTree,SFit.sortNode,Bool.false_eq_true,if_false,if_true] <;> omega
  have eq := Wk.sum_tab (k := 3) (by decide)
  change (130+512+14*32)*(htShape 3).hard + SFit.sortBelow true (htShape 3) + 8000000 +
    2000000 = 190510096 at eq
  have hard := room3.1
  rw [shape,SFit.sortBelow] at eq
  rw [shape] at hard
  change l.hardAt+r.hardAt = 111744 at hard
  rw [show (Tr.join m n l r).hard = 111744 from hard] at eq
  have := Top.tot_hard el
  have := Top.tot_hard er
  have := le l
  have := le r
  have := (rooms shape).1.cap
  have := (rooms shape).2.1.cap
  simp only [allowance,Top.rootCost,fee,if_true,topBudget]
  omega

theorem fee_room (shape : htShape 3 = .join m n l r)
    (el : Even l h.l) (er : Even r h.r) :
    12 + fee true l r + 192*(tot h.l + tot h.r) ≤ topBudget := by
  have := child_room shape el er
  omega

structure Restart (base sp : Word) (s u t : MachineState) : Prop where
  pc : t.pc = base+800
  stack : t.getReg .x2 = sp
  mem : MemEqOutside writes s t
  data : Keep d3.top true u t

def result (base stop sp : Word) (s u t : MachineState) (h : HalfP) : Prop :=
  match h.q with
  | [] => Restart base sp s u t
  | p::_ =>
    if h.l.twins || h.r.twins then Restart base sp s u t else
      Picked stop sp t (some (h.l.pick p.1,h.r.pick p.2)) ∧ MemEqOutside writes s t

theorem lazy_run (hc : Installed im base stop) (hsp : 0xfa0000 ≤ sp.toNat) (shape : htShape 3 = .join m n l r)
    (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : Routed base u a h) (stack : s.getReg .x2 = sp) :
    ∃ t k, Steps im a k k t ∧ k ≤ fee true l r + 2 ∧ result base stop sp s u t h := by
  obtain ⟨prior,sa⟩ := before entered ready route
  obtain ⟨w,j,small,go,sw,mw,pw⟩ := start hc.toLink route.pc
  have kept : Keep d3.top true u w := Keep.same (fun p => (mw p).trans (route.mem p))
  have spw := sw.trans (sa.trans stack)
  have old : MemEqOutside writes s w := fun p hp => (mw p).trans (prior p hp)
  have idx := route.indices
  unfold result
  cases eq : h.q with
  | nil =>
    rw [eq] at idx
    rw [if_pos idx.1] at pw
    obtain ⟨t,n0,le0,run,pt,st,mt⟩ := enter_batch hc pw (by rw [spw]; exact hsp)
    exact ⟨t,_,go.trans run,by simp [fee]; omega,pt,st.trans spw,
      fun p hp => (mt p).trans (old p hp),kept.trans (Keep.same mt)⟩
  | cons p q =>
    rw [eq] at idx
    have valid : d3.top.Valid := Setup.plan_valid 3 0
    have rows : Rows d3.top u ys (.join m n l r) 1 9 0 := shape ▸ ready.rows.1
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
    have sl := lazy_source valid ready.rows rl ready.tree.2.2.2.2.1 ready.evenL (by decide)
    have sr := lazy_source valid ready.rows rr ready.tree.2.2.2.2.2 ready.evenR (by decide)
    obtain ⟨x,y⟩ := ready.pairs p (by rw [eq]; exact List.mem_cons_self)
    have cap := (Z.Even.capZ ready.evenL).trans (rooms shape).1.cap
    have ne : a.getReg .x24 ≠ 0 := by
      rw [idx.1,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
    rw [if_neg ne] at pw
    obtain ⟨pt,flag,xl,yr⟩ := pw
    obtain ⟨t,k,bill,run,st,mem,out⟩ := select hc shape ready.goodL ready.goodR sl sr x y
      pt (xl.trans idx.1) (yr.trans idx.2) flag kept (by rw [spw]; exact hsp)
    refine ⟨t,_,go.trans run,by omega,?_⟩
    have final := old.trans (widen mem)
    simp only [Bool.true_and] at out
    simp only
    split at out <;> rename_i cond
    · rw [if_pos cond]; exact ⟨out.1,st.trans spw,final,out.2⟩
    · rw [if_neg cond]
      rw [spw] at out
      exact ⟨out,final⟩

theorem Restart.read (restart : Restart base sp s u t) (shape : htShape 3 = .join m n l r)
    (ready : Top.LazyReady fill d3 ys m n l r v u h) :
    d3.top.Descriptors t ys ∧ Restored d3.top t l 2 h.l ∧ Restored d3.top t r 3 h.r := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have rows : Rows d3.top u ys (.join m n l r) 1 9 0 := shape ▸ ready.rows.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  exact ⟨restart.data.inputs.descriptors ready.rows,
    restart.data.resume valid rl ready.tree.2.2.2.2.1 ready.evenL ready.goodL (by decide),
    restart.data.resume valid rr ready.tree.2.2.2.2.2 ready.evenR ready.goodR (by decide)⟩

def Batch (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip n, i, .tip es => i < 2*d3.top.width ∧ d3.top.capacity i = n ∧
    4 ≤ i ∧ d3.entry i + 24*es.length ≤ d3.bucket 1 ∧
    ListAt d3.top false s i (es.mapIdx (record true))
  | .join _ n tl tr, i, .join es l r _ _ =>
    i < d3.top.width ∧ d3.top.capacity i = n ∧ d3.entry i + 24*es.length ≤ d3.bucket 1 ∧
    ListAt d3.top false s i (es.mapIdx (record false)) ∧ Batch s tl (2*i) l ∧ Batch s tr (2*i+1) r
  | _,_,_ => False

structure PairData (sp : Word) (s u : MachineState) (l r : Tr) (a b : PSt) : Prop where
  stack : u.getReg .x2 = sp
  mem : MemEqOutside writes s u
  left : Batch u l 2 a
  right : Batch u r 3 b
  next : d3.entry 3+24*b.es.length ≤ d3.entry 4

variable {A B : PSt} {L R : List Nat} {start : Nat}

theorem after_root {tr : Tr} {st : PSt} (data : Batch u tr i st)
    (il : 2 ≤ i) (next : d3.entry 3+24*B.es.length ≤ d3.entry 4)
    (out : Top.RootExit (base+504) d3 m A B L R u v)
    (root : i < 4 → EntsAt v (d3.entry i) (st.es.mapIdx (record false))) :
    Source d3.top false v tr i st := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have rows : Eqr u v 0x40000 0x60000 := Eqr.of_out out.2.1 (by decide)
    (by simp; exact ⟨Or.inl (by decide),Or.inl (by decide)⟩)
  have update {es : List PEnt} {i : Nat} {tip : Bool} (hi : i < 2*d3.top.width)
      (end' : d3.entry i+24*es.length ≤ d3.bucket 1)
      (read : ListAt d3.top false u i (es.mapIdx (record tip)))
      (head : i < 4 → EntsAt v (d3.entry i) (es.mapIdx (record tip))) :
      ListAt d3.top false v i (es.mapIdx (record tip)) := by
    have := d3.top.bounds
    refine ⟨?_,read.high,?_,by simp⟩
    · rw [W,rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
      exact read.ptr
    by_cases small : i < 4
    · exact head small
    have ge : d3.entry 4 ≤ d3.entry i := by
      rcases eq_or_lt_of_le (Nat.le_of_not_gt small) with rfl | lt
      · exact le_rfl
      exact (Nat.le_add_right ..).trans (WalkPlan.slab_before valid (by decide) lt hi)
    refine read.data.congr (Eqr.of_out out.2.1 ?_ ?_)
    · rw [List.length_mapIdx]
      exact end'.trans (by decide)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_mapIdx]
      rintro _ (rfl|rfl)
      · exact Or.inr (next.trans ge)
      · exact Or.inl end'
  induction tr generalizing i st with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := data
      exact ⟨hi,cap,update hi end' read (by omega)⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es x y _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := data
      exact ⟨hi,cap,update (by omega) end' read root,
        hl left (by omega) (by omega),hr right (by omega) (by omega)⟩

theorem finish (hc : Installed im base stop) (hsp : 0xfa0000 ≤ sp.toNat) (shape : htShape 3 = .join m n l r)
    (data : PairData sp s u l r A B) (wl : Wf l A) (wr : Wf r B)
    (vl : ∀ j ∈ L, j < A.es.length) (vr : ∀ j ∈ R, j < B.es.length)
    (args : Top.RootInputAt (base+504) d3 m start A B L R u)
    (out : Top.RootExit (base+504) d3 m A B L R u v) :
    ∃ t n k, Steps im v n k t ∧ k ≤ 50004 ∧
      Picked stop sp t ((pairsP m A B L R).head?.map fun p => (A.pick p.1,B.pick p.2)) ∧
      MemEqOutside writes s t := by
  have stack := (out.1 .x2 (by decide)).trans data.stack
  have mem : MemEqOutside writes s v := by
    apply data.mem.trans
    have eq : Tr.join (mMod 3 1) (mTop 3)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r := shape
    have me : m = 524288 := (Tr.join.inj eq).1.symm
    have lo : 0x700000 ≤ d3.entry 3 := by decide
    have := Setup.top_bounds.1
    have := args.rightEnd
    intro p hp
    apply out.2.1
    simp [writes] at hp ⊢
    omega
  have ex := out.2.2.2
  cases eq : (pairsP m A B L R).head? with
  | none =>
    rw [eq] at ex
    obtain ⟨t,n0,le0,run,pick,last⟩ := miss hc (s := v) ex (by rw [stack]; exact hsp)
    rw [stack] at pick
    exact ⟨t,_,_,run,by omega,pick,fun p hp => (last p).trans (mem p hp)⟩
  | some p =>
    rw [eq] at ex
    obtain ⟨x,y⟩ := pairs_mem (List.mem_of_head? eq)
    obtain ⟨left,right⟩ := Top.RootExit.data args out
    have sl := after_root data.left (by decide) data.next out (fun _ => left)
    have sr := after_root data.right (by decide) data.next out (fun _ => right)
    obtain ⟨w,run,pc,xl,yr,flag,sw,mw⟩ := hit hc (s := v) (x := p.1) (y := p.2) ex.1 ex.2.1 ex.2.2
    obtain ⟨t,k,bill,go,_,mt,pick⟩ := select hc shape wl wr sl sr (vl _ x) (vr _ y)
      pc xl yr flag (Keep.same mw) (by rw [sw,stack]; exact hsp)
    simp only [Bool.false_and,Bool.false_eq_true,if_false,sw,stack] at pick
    simp only [fee,Bool.false_eq_true,if_false] at bill
    exact ⟨t,_,_,run.trans go,by omega,pick,fun q hq =>
      ((widen mt q hq).trans (mw q)).trans (mem q hq)⟩

theorem Marked.payload (h : Marked s eb es) (g : Payload s t eb es.length) : Marked t eb es := by
  constructor
  · intro j hj
    obtain ⟨a,b,c,_⟩ := g j hj
    simp only [EntAt,Val,a,b,c]
    exact h.1 j hj
  · exact fun j hj no => (g j hj).2.2.2 (h.2 j hj no)

theorem Marked.extend {tip : Bool} {e : PEnt}
    (h : Marked s eb (es.mapIdx (record tip))) (g : Payload s t eb es.length)
    (ent : EntAt t eb es.length (record tip es.length e)) (z : fld 48 t eb es.length = 0) :
    Marked t eb ((es++[e]).mapIdx (record tip)) := by
  have he := h.payload (by simpa using g)
  rw [List.mapIdx_append]
  simp only [List.mapIdx_cons,List.mapIdx_nil,Nat.zero_add]
  constructor
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
      exact he.1 j hlt
    · have ej : j = es.length := by omega
      subst j
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ent
  · intro j hj no
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      exact he.2 j hlt (fun twin => no (Twin.append hlt twin))
    · rwa [show j = es.length by omega]

shrincs_block popMarked := symRun {} popMarkedCode 0x1000#64 2

variable {pc : Word}
theorem pop_marked_run (hc : CodeAt im pc popMarkedCode) (s : MachineState) (hp : s.pc = pc)
    (a other side j : Nat) (ha : a%8 = 0) (az : a+64 ≤ 0x60000)
    (oa : other%8 = 0) (ol : 0x700000 ≤ other)
    (ds : List PEnt) (oz : other+24*ds.length ≤ MEMORY_BYTES)
    (p : Nat × Nat) (q : List (Nat × Nat))
    (pending : Pending s a side j other (p::q))
    (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (idx : Nat) (ix : idx = if side = 0 then p.2 else p.1) (lt : idx < ds.length)
    (ptr : s.getReg .x29 = BitVec.ofNat 64 (other+24*idx)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨sel,xs,_,links,eq⟩ := pending
  cases xs with
  | nil => simp [partners] at eq
  | cons i xs =>
    simp only [partners,List.map_cons,List.cons.injEq] at eq
    have xi : idx = i := by rw [ix,eq.1]; split <;> rfl
    subst i
    have link :
        ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32).toNat =
          hd1 xs := by
      rw [← links.1]
      simp [extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]
      omega
    have step := symRun_reloc popMarked rfl hc s hp (by
      simp only [Result.obligs,popMarked.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,base]
      simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    let t := popMarked.res.st.toState s (popMarked.res.pc.eval s + (pc - 4096#64))
    have mem (r : Word) : t.getMem r =
        if r = BitVec.ofNat 64 (a+32) then
          replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0
            ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32)
        else s.getMem r := by
      simp only [t,SymState.toState_getMem,popMarked.res,memEval,Addr.eval,E.eval,BinOp.eval,
        StoreKind.merge,base,ptr,bv_ofNat_add a 32,bv_ofNat_add (other+24*idx) 16]
      simp [UnOp.eval,LoadKind.fromWord]
    have same (r : Nat) (hz : r < MEMORY_BYTES) (ne : r ≠ a+32) :
        t.getMem (BitVec.ofNat 64 r) = s.getMem (BitVec.ofNat 64 r) := by
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      exact ne
    refine ⟨t,step,bv_reloc_pc0 pc 8,SymState.regsPreserved rfl s _,?_,
      by rw [same _ (by omega) (by omega),sel],xs,?_,Chain.congr ?_ links.2,eq.2⟩
    · intro r hr
      have hh : r.toNat < a+32 ∨ a+40 ≤ r.toNat := hr _ (List.mem_cons_self ..)
      rw [mem,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    · rw [mem,if_pos rfl]
      have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [extractWord32,replaceWord32,hi]
      rw [h,link]
    · intro i hi
      have bound := Z.chain_lt links i hi
      unfold fld lw
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega

/-! Yukon K18 L2 (idea: RKursatV, submission 979dcf0d (change 18)): the K18 keygen walk entry.
The boot's 0x169c becomes `jal x0,0x1988`; the walk's word 106 (0x1988) `jal x1,0x1728` sets x1 = 0x198c
(its word 107) and enters the search arguments. Word 105 (0x1984) jumps to the stub at 0x1ff4
(`or x7,x24,x7; sd x7,16(x6); jalr x0,0(x1)`), so a walk put returns to word 107 while x1 = 0x198c:
the walk is a `WalkW` with `xp = 2`, `ra = 0x198c`. Word 64 (0x18e0) is the `lhu` pop. -/

shrincs_block kgSaveHeadB := symRun { noAlias := true } kgSaveHead 0x1978#64 4
shrincs_block kgStubB := symRun { noAlias := true } kgStub 0x1ff4#64 3
shrincs_block kgHopInB := symRun {} kgHopIn 0x169c#64 1

theorem code_at_eq {a b : Word} {l : List (BitVec 32)} (h : CodeAt im a l) (e : a = b) : CodeAt im b l :=
  e ▸ h

/-- K18 L2: 0x169c → 0x1988 → 0x1728 in two steps; x1 = 0x198c, nothing else changes. -/
theorem hop_k (h1 : CodeAt im 0x169c kgHopIn) (h2 : CodeAt im 0x1988 kgHopUp) (s : MachineState)
    (hp : s.pc = 0x169c) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x1728 ∧ t.getReg .x1 = 0x198c ∧ RegsPreserved [.x1] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_sound kgHopInB h1 s hp trivial
  have r2 := symRun_sound kgHopUpB h2 (kgHopInB.res.toState s) rfl trivial
  refine ⟨_,r1.trans r2,rfl,rfl,?_,?_⟩
  · have g1 : RegsPreserved [] s (kgHopInB.res.toState s) := SymState.regsPreserved rfl s _
    have g2 : RegsPreserved [.x1] (kgHopInB.res.toState s) (kgHopUpB.res.toState (kgHopInB.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    exact fun r hr => (g2 r hr).trans (g1 r (by simp))
  · exact fun a => ((SymState.memEq_of_nil rfl _ _) a).trans (SymState.memEq_of_nil rfl s _ a)

/-- K18 L2 (probe `save_stub_run`): the save's head at 0x1978 and the stub at 0x1ff4 return to x1. -/
theorem save_stub_run (h1 : CodeAt im 0x1978 kgSaveHead) (h2 : CodeAt im 0x1ff4 kgStub)
    (s : MachineState) (hp : s.pc = 0x1978) (ret : Word) (hx1 : s.getReg .x1 = ret) (even : ret &&& ~~~1#64 = ret)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = ret ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step1 := symRun_sound kgSaveHeadB h1 s hp (by
    simp only [Result.obligs,kgSaveHeadB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let u := kgSaveHeadB.res.st.toState s (kgSaveHeadB.res.pc.eval s)
  have pu : u.pc = 0x1ff4 := rfl
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (eb+24*j) := ptr
  have step2 := symRun_sound kgStubB h2 u pu (by
    simp only [Result.obligs,kgStubB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u6]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := kgStubB.res.st.toState u (kgStubB.res.pc.eval u)
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [t,u,SymState.toState_getMem,SymState.toState_getReg,kgStubB.res,kgSaveHeadB.res,memEval,
      Addr.eval,E.eval,BinOp.eval,ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    simp only [RegFile.get,E.eval,BinOp.eval,ptr,BitVec.add_zero,bv_ofNat_add (eb+24*j) 16]
    rw [show (16#64).toNat % 64 = 16 from rfl,pack]
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  have g1 : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have g2 : RegsPreserved [.x7] u t := SymState.regsPreserved rfl u _
  have g : RegsPreserved [.x7] s t := g1.trans g2 (by decide) (fun _ h => h)
  refine ⟨t,step1.trans step2,?_,g,?_,⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = ret
    rw [show u.getReg .x1 = s.getReg .x1 from g1 .x1 (by decide),hx1,even]
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

/-- K18 L2: the keygen save is a `SaveG` with two more steps and x1 = 0x198c. -/
theorem save_k (h1 : CodeAt im 0x1978 kgSaveHead) (h2 : CodeAt im 0x1ff4 kgStub) :
    SaveG im 0x1978 0x198c 2 := by
  intro s hp hx1 eb j ea ez e ptr lo hi top l r hl hr
  obtain ⟨t,st,pt,rest⟩ := save_stub_run h1 h2 s hp 0x198c hx1 (by decide) eb j ea ez e ptr lo hi top l r hl hr
  exact ⟨t,st,pt.trans (by decide),rest⟩

/-- K18 L2: the `lhu` pop is a `PopW` (it needs no entry bounds). -/
theorem pop_k (hc : CodeAt im pc popMarkedCode) : PopW im pc :=
  fun s hp a other side j ha az oa ol ds oz p q _ pending base idx ix lt ptr =>
    pop_marked_run hc s hp a other side j ha az oa ol ds oz p q pending base idx ix lt ptr

/-- K18 L2: the keygen walk at 0x17e0 with the stub at 0x1ff4 is a `WalkW` (xp 2, x1 = 0x198c). -/
theorem walk_k (hc : CodeAt im 0x17e0 kgWalk) (stub : CodeAt im 0x1ff4 kgStub) :
    WalkW im 0x17e0 0x198c 2 :=
  ⟨⟨code_at_eq (CodeAt.sub hc 0 2 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 2 5 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 7 3 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 40 4 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 44 3 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 47 2 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 49 14 (by decide)) (by decide),
     code_at_eq (CodeAt.sub hc 63 1 (by decide)) (by decide),
     pop_k (code_at_eq (CodeAt.sub hc 64 2 (by decide)) (by decide))⟩,
    code_at_eq (CodeAt.sub hc 10 2 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 12 28 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 66 14 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 80 4 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 84 1 (by decide)) (by decide),
    code_at_eq (CodeAt.sub hc 85 8 (by decide)) (by decide),
    put_runG (code_at_eq (CodeAt.sub hc 93 9 (by decide)) (by decide))
      ((show (0x17e0 : Word)+372+36 = 0x1978 by decide) ▸
        save_k (code_at_eq (CodeAt.sub hc 102 4 (by decide)) (by decide)) stub)
      (code_at_eq (CodeAt.sub hc 107 4 (by decide)) (by decide))
      (code_at_eq (CodeAt.sub hc 111 32 (by decide)) (by decide)),
    by decide⟩

theorem loop_back_k (hc : CodeAt im 0x17e0 kgWalk) : LoopBack im 0x17e0 :=
  loop_back_of (code_at_eq (CodeAt.sub hc 143 1 (by decide)) (by decide))

def Children (im : Image) (base sp : Word) : Prop :=
  ∀ {s v u w : MachineState} {ys : List (List Node)} {m n : Nat} {l r : Tr} {fill : Word} {h : HalfP},
    htShape 3 = .join m n l r → Setup.Entered s v 0 ys → Top.LazyReady fill d3 ys m n l r v u h →
    (h.q = [] ∨ (h.l.twins || h.r.twins) = true) → Restart base sp s u w →
    ∃ (wl wr start : Nat) (left : MachineState → Top.Child → Prop),
      wl+wr+Top.rootCost l r+50004 + fee true l r + 12 + 192*(tot h.l+tot h.r) ≤ topBudget ∧
      (Amt im w (batchP (htCtx 3 0 ys) l 8 0 h.l) wl fun t a _ calls =>
        left t a ∧ calls + tot h.l ≤ l.hardAt) ∧
      ∀ t a, left t a → Wf l a.1 → (∀ j ∈ a.2.2, j < a.1.es.length) → a.2.2.length ≤ l.cap →
        Amt im t (batchP (htCtx 3 0 ys) r 8 1 h.r) wr fun z b _ calls =>
          PairData sp s z l r a.1 b.1 ∧
          Top.RootInputAt (base+504) d3 m start a.1 b.1 a.2.2 b.2.2 z ∧
          calls + tot h.r ≤ r.hardAt

def Runs (im : Image) (base entry sp : Word) : Prop :=
  ∀ {w : MachineState} {ys : List (List Node)} {m n : Nat} {l r : Tr} {a b : PSt},
    htShape 3 = .join m n l r → w.pc = entry → w.getReg .x2 = sp →
    d3.top.Descriptors w ys → Even l a → Even r b → Wf l a → Wf r b → Pd l a → Pd r b →
    Restored d3.top w l 2 a → Restored d3.top w r 3 b →
    ∃ (start : Nat) (left : MachineState → Top.Child → Prop),
      (Amt im w (batchP (htCtx 3 0 ys) l 8 0 a) (allowance l a - 1) fun t A _ calls =>
        left t A ∧ calls + tot a ≤ l.hardAt) ∧
      ∀ t A, left t A → Wf l A.1 → (∀ j ∈ A.2.2, j < A.1.es.length) → A.2.2.length ≤ l.cap →
        Amt im t (batchP (htCtx 3 0 ys) r 8 1 b) (allowance r b) fun z B _ calls =>
          PairData sp w z l r A.1 B.1 ∧
          Top.RootInputAt (base+504) d3 m start A.1 B.1 A.2.2 B.2.2 z ∧
          calls + tot b ≤ r.hardAt

theorem Runs.children {entry : Word} (runs : Runs im base entry sp)
    (jump : ∀ w : MachineState, w.pc = base+800 →
      ∃ k, Steps im w k k (w.setPC entry) ∧ k ≤ 1) : Children im base sp := by
  intro s v u w ys m n l r fill h shape _ ready _ restart
  obtain ⟨k,go,small⟩ := jump w restart.pc
  have moved : Restart (entry-800) sp s u (w.setPC entry) :=
    ⟨by rw [BitVec.sub_add_cancel]; rfl,restart.stack,restart.mem,
      restart.data.trans (Keep.same (fun _ => rfl))⟩
  obtain ⟨desc,rl,rr⟩ := moved.read shape ready
  obtain ⟨start,left,first,second⟩ := runs (ys := ys) (w := w.setPC entry) shape rfl restart.stack
    desc ready.evenL ready.evenR ready.goodL ready.goodR ready.pdL ready.pdR rl rr
  refine ⟨allowance l h.l,allowance r h.r,start,left,
    child_room shape ready.evenL ready.evenR,?_,?_⟩
  · have := Top.tot_hard ready.evenL
    exact (Amt.steps (k1 := 1) go small small first).mono (by unfold allowance; omega)
      (fun _ _ _ _ _ res => res)
  · intro t A ls wf valid size
    refine (second t A ls wf valid size).mono le_rfl ?_
    rintro z B _ _ _ ⟨saved,args,bill⟩
    exact ⟨⟨saved.stack,moved.mem.trans saved.mem,saved.left,saved.right,saved.next⟩,args,bill⟩

theorem signer_children (jump : CodeAt im 0x37a8 [0x2240006f#32])
    (runs : Runs im 0x3488 0x39cc sp) : Children im 0x3488 sp := by
  apply runs.children
  intro w pc
  change w.pc = 0x37a8 at pc
  have read : ShrincsGolf.Riscv.fetch im w = some (.base (.JAL .x0 548#21)) :=
    (CodeAt.fetch_at jump 0 _ rfl w (by simpa using pc)).trans rfl
  have go : ordinaryStep w (.base (.JAL .x0 548#21)) = some (w.setPC 0x39cc) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    rfl
  exact ⟨1,Steps.step read go (Steps.refl _),le_rfl⟩

theorem direct_children (runs : Runs im base (base+800) sp) : Children im base sp := by
  apply runs.children
  intro w pc
  rw [← pc]
  exact ⟨0,Steps.refl _,by decide⟩

theorem continuation (hc : Installed im base stop) (hsp : 0xfa0000 ≤ sp.toNat) (children : Children im base sp)
    (shape : htShape 3 = .join m n l r) (stack : s.getReg .x2 = sp) :
    Continuation im fill base s 0 ys m n l r
      (fun t z => Picked stop sp t z ∧ MemEqOutside writes s t) := by
  constructor
  · intro v u a h p q entered ready route eq ok
    obtain ⟨t,k,run,price,res⟩ := lazy_run hc hsp shape entered ready route stack
    have := fee_room shape ready.evenL ready.evenR
    simp only [result,eq,ok,Bool.false_eq_true,if_false] at res
    exact ⟨t,k,k,run,by omega,res⟩
  · intro v u a h entered ready route why
    obtain ⟨w,k,run,price,res⟩ := lazy_run hc hsp shape entered ready route stack
    have restart : Restart base sp s u w := by
      rcases why with empty | twins
      · simpa only [result,empty] using res
      · unfold result at res
        cases eq : h.q <;> simp only [eq,twins,if_true] at res <;> exact res
    obtain ⟨wl,wr,start,left,cost,lrun,rrun⟩ := children shape entered ready why restart
    have go := Top.batchRun hc.root (d := d3) (start := start) (m := m) (pick := 50004)
      (wl := wl) (wr := wr) (h := h) (htCtx 3 0 ys) (fun _ _ _ => rfl) ready.goodL ready.goodR
      left (fun z a b => PairData sp s z l r a.1 b.1)
      (fun t z => Picked stop sp t z ∧ MemEqOutside writes s t)
      lrun rrun (fun _ _ _ _ => finish hc hsp shape)
    exact (Amt.steps (k1 := k) run le_rfl le_rfl go).mono (by clear hsp; omega) (fun _ _ _ _ _ res => res)

/-! Yukon R-t1: the signer's selector at 0x3488 also runs the lower search's twins check, so its
two exit words jump to sp dispatchers in the lower copy's old words: `retCode` (0x3558) to `d2Code`
(0x2618: the selector to 0x3484, the lower search to 0x26d0) and `failCode` (0x355c) to `dfailCode`
(0x260c: the selector to 0x37a8, the lower search to 0x2334). -/
def retCode : List (BitVec 32) := [0x8c0ff06f#32]
def failCode : List (BitVec 32) := [0x8b0ff06f#32]
def dfailCode : List (BitVec 32) := [0x00fa0337#32,0xd26162e3#32,0x1940106f#32]
def d2Code : List (BitVec 32) := [0x00fa0337#32,0x0a616a63#32,0x6650006f#32]

shrincs_block hopRet := symRun {} retCode 0x3558#64 1
shrincs_block hopFail := symRun {} failCode 0x355c#64 1
shrincs_block dfTest := symRun {} (dfailCode.take 2) 0x260c#64 2
shrincs_block dfBack := symRun {} (dfailCode.drop 2) 0x2614#64 1
shrincs_block d2Test := symRun {} (d2Code.take 2) 0x2618#64 2
shrincs_block d2Back := symRun {} (d2Code.drop 2) 0x2620#64 1

theorem fail_test (c : CodeAt im 0x260c dfailCode) (hp : s.pc = 0x260c) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x2334 else 0x2614) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c2 : CodeAt im 0x260c (dfailCode.take 2) := by simpa using CodeAt.sub c 0 2 (by decide)
  refine ⟨_,symRun_sound dfTest c2 s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9012#64 else 9748#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem ret_test (c : CodeAt im 0x2618 d2Code) (hp : s.pc = 0x2618) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x26d0 else 0x2620) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c2 : CodeAt im 0x2618 (d2Code.take 2) := by simpa using CodeAt.sub c 0 2 (by decide)
  refine ⟨_,symRun_sound d2Test c2 s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9936#64 else 9760#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem fail_hi (j : CodeAt im 0x355c failCode) (c : CodeAt im 0x260c dfailCode) :
    Exit im (0x3488+212) (0x3488+800) := by
  intro s hp sp
  have ru := symRun_sound hopFail j s (by rw [hp]; rfl) trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := fail_test c (s := hopFail.res.toState s) rfl
  have gu : RegsPreserved [] s (hopFail.res.toState s) := SymState.regsPreserved rfl s _
  have nl : ¬ ((hopFail.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have rw' := symRun_sound dfBack (CodeAt.sub c 2 1 (by decide)) v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (dfBack.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (SymState.memEq_of_nil rfl s _ a))

theorem ret_hi (j : CodeAt im 0x3558 retCode) (c : CodeAt im 0x2618 d2Code) :
    Exit im (0x3488+208) 0x3484 := by
  intro s hp sp
  have ru := symRun_sound hopRet j s (by rw [hp]; rfl) trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := ret_test c (s := hopRet.res.toState s) rfl
  have gu : RegsPreserved [] s (hopRet.res.toState s) := SymState.regsPreserved rfl s _
  have nl : ¬ ((hopRet.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have rw' := symRun_sound d2Back (CodeAt.sub c 2 1 (by decide)) v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (d2Back.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (SymState.memEq_of_nil rfl s _ a))

theorem fail_lo (j : CodeAt im 0x355c failCode) (c : CodeAt im 0x260c dfailCode) (hp : s.pc = 0x355c)
    (sp : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2334 ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ru := symRun_sound hopFail j s hp trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := fail_test c (s := hopFail.res.toState s) rfl
  have gu : RegsPreserved [] s (hopFail.res.toState s) := SymState.regsPreserved rfl s _
  have lt : ((hopFail.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),
    fun a => (mv a).trans (SymState.memEq_of_nil rfl s _ a)⟩

theorem ret_lo (j : CodeAt im 0x3558 retCode) (c : CodeAt im 0x2618 d2Code) (hp : s.pc = 0x3558)
    (sp : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x26d0 ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ru := symRun_sound hopRet j s hp trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := ret_test c (s := hopRet.res.toState s) rfl
  have gu : RegsPreserved [] s (hopRet.res.toState s) := SymState.regsPreserved rfl s _
  have lt : ((hopRet.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),
    fun a => (mv a).trans (SymState.memEq_of_nil rfl s _ a)⟩

theorem signer {tail : List (BitVec 32)} (link : CodeAt im 0x3488 (codeW 0x8c0ff06f#32 0x8b0ff06f#32 tail))
    (df : CodeAt im 0x260c dfailCode) (d2 : CodeAt im 0x2618 d2Code) (hsp : 0xfa0000 ≤ sp.toNat)
    (children : Children im 0x3488 sp) :
    ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
      htShape 3 = .join m n l r → u.getReg .x2 = sp →
      Continuation im 0x3238 0x3488 u 0 ys m n l r
        (fun t z => Picked 0x3484 sp t z ∧ MemEqOutside writes u t) := by
  have hc := (installW link (stop := 0x3484) (fun c => ret_hi c d2) (fun c => fail_hi c df)).1
  exact fun _ _ _ _ _ _ => continuation hc hsp children

end Sr.TopE.Select

namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}

def enterCode : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x00001b37#32,0x08700b93#32,
  0x0284bd83#32,0x000b3423#32,0x180d8a63#32]
def limitCode : List (BitVec 32) := [0x0184e303#32,0x0004e383#32,0x18737663#32]
def partnerCode : List (BitVec 32) :=
  [0x000a0c13#32,0x00030c93#32,0x00c0006f#32,0x00030c13#32,0x000a0c93#32]
def completeCode := enterCode ++ limitCode ++ [0x000d8393#32] ++ leafCode ++
  selectCode ++ partnerCode ++ ptrCode ++ flipCode ++ popMarkedCode ++
  packetCode ++ askCode ++ ecallCode ++ reduceCode ++ countCode ++ saveCode ++ [0xe60d9ae3#32]

theorem complete_length : completeCode.length = 108 := rfl

theorem shared (hc : CodeAt im pc completeCode) : JoinBlocks im pc :=
  ⟨CodeAt.sub hc 66 14 (by decide),CodeAt.sub hc 80 4 (by decide),
   CodeAt.sub hc 84 1 (by decide),CodeAt.sub hc 85 8 (by decide)⟩

shrincs_block enterBlock := symRun {} (enterCode.take 5) 0x1000#64 5
shrincs_block kindBlock := symRun {} (enterCode.drop 5) 0x1000#64 3
shrincs_block limitBlock := symRun {} limitCode 0x1000#64 3
shrincs_block tipPtr := symRun {} [0x000d8393#32] 0x1000#64 1
shrincs_block againBlock := symRun {} [0xe60d9ae3#32] 0x1000#64 1

structure Context (s : MachineState) (i : Nat) : Prop extends Here s i where
  buf : s.getReg .x22 = 0x1000
  radix : s.getReg .x23 = 135
  tree : s.getMem 0x1008 = 0
  kind : s.getReg .x27 = s.getMem (W (stateAddr i+40))

theorem enter_at (hc : CodeAt im pc completeCode) : CodeAt im pc (enterCode.take 5) := by
  rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 5 (by decide)

theorem dispatch (hc : CodeAt im pc completeCode) {v : MachineState} (pv : v.pc = pc+20)
    (hi : i < 2048) (id : v.getReg .x8 = W i) (row : v.getReg .x9 = W (stateAddr i))
    (tbl : v.getReg .x18 = 0x40000) (buf : v.getReg .x22 = 0x1000#64)
    (rad : v.getReg .x23 = 135) :
    ∃ t, Steps im v 3 3 t ∧
      t.pc = (if v.getMem (W (stateAddr i+40)) = 0 then pc+432 else pc+32) ∧ Context t i ∧
      RegsPreserved [.x27] v t ∧ MemEqOutside [(0x1008,0x1010)] v t := by
  have far : BitVec.ofNat 64 (stateAddr i+40) ≠ 4104#64 := by
    intro he; have := congrArg BitVec.toNat he; simp [stateAddr] at this; omega
  have c : CodeAt im (pc+20) (enterCode.drop 5) := CodeAt.sub hc 5 3 (by decide)
  have step := symRun_reloc kindBlock rfl c v pv (by
    simp only [Result.obligs,kindBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,buf,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    norm_num; omega)
  let t := kindBlock.res.st.toState v (kindBlock.res.pc.eval v + (pc+20-4096#64))
  have gt : RegsPreserved [.x27] v t := SymState.regsPreserved rfl v _
  have mem (j : Word) : t.getMem j = if j = 4104#64 then 0 else v.getMem j := by
    simp [t,SymState.toState_getMem,kindBlock.res,memEval,Addr.eval,E.eval,buf]
  have kind : v.getMem (v.getReg .x9 + 40#64) = v.getMem (W (stateAddr i+40)) := by
    unfold W at row ⊢
    rw [row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨t,step,?_,⟨⟨id,row,tbl⟩,buf,rad,?_,?_⟩,gt,?_⟩
  · rw [show t.pc = _ from SymState.toState_pc ..]
    change (if v.getMem (v.getReg .x9+40#64) == 0#64 then 4508#64 else 4108#64) + (pc+20-4096#64) = _
    rw [kind]
    by_cases h : v.getMem (W (stateAddr i+40)) = 0#64
    · simpa [h] using bv_reloc_off pc 20 4508 432 rfl
    · simpa [h] using bv_reloc_off pc 20 4108 32 rfl
  · simp [mem]
  · rw [mem,if_neg far]; exact kind
  · intro j hj
    rw [mem,if_neg]
    intro e; subst j; exact absurd (hj _ (List.mem_cons_self ..)) (by decide)

theorem point (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) :
    ∃ v, Steps im s 5 5 v ∧ v.pc = pc+20 ∧ Here v i ∧ v.getReg .x22 = 0x1000#64 ∧
      v.getReg .x23 = 135 ∧ RegsPreserved [.x9,.x18,.x22,.x23] s v ∧
      ∀ p, v.getMem p = s.getMem p := by
  have link := enter_at hc
  have run := symRun_reloc enterBlock rfl link s hp trivial
  let v := enterBlock.res.st.toState s (enterBlock.res.pc.eval s + (pc-4096#64))
  have pv : v.pc = pc+20 := bv_reloc_pc0 pc 20
  have gv : RegsPreserved [.x9,.x18,.x22,.x23] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  exact ⟨v,run,pv,⟨id,row,rfl⟩,rfl,rfl,gv,fun _ => rfl⟩

theorem enter (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (hi : i < 2048) (id : s.getReg .x8 = W i) :
    ∃ t, Steps im s 8 8 t ∧
      t.pc = (if s.getMem (W (stateAddr i+40)) = 0 then pc+432 else pc+32) ∧ Context t i ∧
      RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t ∧ MemEqOutside [(0x1008,0x1010)] s t := by
  obtain ⟨v,run,pv,hv,buf,rad,gv,mv⟩ := point hc hp id
  obtain ⟨t,step,pt,ctx,gt,mt⟩ := dispatch hc pv hi hv.id hv.row hv.base buf rad
  rw [mv] at pt
  exact ⟨t,run.trans step,pt,ctx,gv.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mv j)⟩

theorem gate (hc : CodeAt im pc completeCode) (hp : s.pc = pc+32)
    (hi : i < 2048) (a : Context s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+44 else pc+436) ∧
      t.getReg .x6 = W n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have c : CodeAt im (pc+32) limitCode := CodeAt.sub hc 8 3 (by decide)
  have step := symRun_reloc limitBlock rfl c s hp (by
    simp only [Result.obligs,limitBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [a.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w; unfold W at limit
    rw [a.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4500#64 else 4108#64) + (pc + 32 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 32 4108#64 44 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 32 4500#64 436 rfl

theorem again (hc : CodeAt im pc completeCode) (hp : s.pc = pc+428) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x27 = 0 then pc+432 else pc+32) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc againBlock rfl (CodeAt.sub hc 107 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x27 != 0#64 then 3700#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x27 = 0
  · simpa [h] using bv_reloc_off pc 428 4100 432 rfl
  · simpa [show s.getReg .x27 ≠ 0#64 from h] using bv_reloc_off pc 428 3700 32 rfl

private theorem leaf_oblig (s : MachineState) (i x : Nat) (hi : i < 2048)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 x)
    (ax : x%8 = 0) (lx : 0xd4000 ≤ x) (bx : x+72 ≤ MEMORY_BYTES) :
    leafBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,leafBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,ptr,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)
private theorem leaf_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (leafState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [leafBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem leaf_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := leafState s z
    let x := s.getReg .x7
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ||| (s.getReg .x6 <<< 33) |||
      (s.getMem (x+16#64) <<< 40) ||| (s.getMem (x+40#64) <<< 41) |||
        (s.getMem (x+64#64) <<< 42) ∧
    t.getMem 4112#64 = s.getMem x ∧ t.getMem 4120#64 = s.getMem (x+8#64) ∧
    t.getMem 4128#64 = s.getMem (x+24#64) ∧ t.getMem 4136#64 = s.getMem (x+32#64) ∧
    t.getMem 4144#64 = s.getMem (x+48#64) ∧ t.getMem 4152#64 = s.getMem (x+56#64) := by
  simp [leafState,SymState.toState_getMem,leafBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

private theorem leaf_mask (a b c : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) <<< 40) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 41) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 42) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40 := by
  rw [← Z.mask3,BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add]

theorem packet_leaf (code : CodeAt im (pc+48) leafCode) (s : MachineState) (hp : s.pc = pc+48)
    {i lf n treeId : Nat} {layer : Fin 4} (hi : i < 2048) (hl : lf < 1024) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 (0xd4000+72*lf))
    (hdr : s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = Z.leafHdr layer lf)
    (a b c : Node) (ha : NodeAt s (s.getReg .x7) a)
    (hb : NodeAt s (s.getReg .x7+24#64) b) (hd : NodeAt s (s.getReg .x7+48#64) c) :
    ∃ t, Steps im s 28 28 t ∧ t.pc = pc+320 ∧
      t.getReg .x24 = BitVec.ofNat 64 (n+1) ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25,.x28,.x29,.x30] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      Packet t (Fold.wireFoldLeaf layer treeId lf n [a,b,c]) := by
  have st := symRun_reloc leafBlock rfl code s hp (leaf_oblig s i _ hi node base ptr
    (by omega) (by omega) (by unfold MEMORY_BYTES; omega))
  let z := leafBlock.res.pc.eval s + (pc+48-4096#64)
  have mem := leaf_mem s z base
  refine ⟨leafState s z,st,bv_reloc_off pc 48 4368 320 rfl,
    (congrArg (· + 1#64) nonce).trans (bv_ofNat_add n 1),rfl,
    SymState.regsPreserved rfl s _,mem,?_⟩
  obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := leaf_words s z base
  obtain ⟨a0,a1,a2⟩ := ha
  obtain ⟨b0,b1,b2⟩ := hb
  obtain ⟨c0,c1,c2⟩ := hd
  rw [BitVec.add_assoc] at b1 b2 c1 c2
  change s.getMem (s.getReg .x7+40#64) = _ at b2
  change s.getMem (s.getReg .x7+64#64) = _ at c2
  rw [node.row,bv_ofNat_add (stateAddr i) 16,hdr,nonce,a2,b2,c2,
    BitVec.or_assoc (Z.leafHdr layer lf ||| _),BitVec.or_assoc (Z.leafHdr layer lf ||| _),
    leaf_mask,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< 33),← BitVec.or_assoc,
    Z.header3 layer.isLt (by omega) hn] at w0
  unfold Fold.wireFoldLeaf wireCircuit
  refine ⟨_,rfl,?_⟩
  intro j hj
  interval_cases j
  · exact w0
  · exact (mem 4104#64 (by decide)).trans tree
  exacts [w2.trans a0,w3.trans a1,w4.trans b0,w5.trans b1,w6.trans c0,w7.trans c1]

theorem query_leaf (hc : JoinBlocks im pc) (code : CodeAt im (pc+48) leafCode) (s : MachineState) (hp : s.pc = pc+48)
    {d : WalkPlan} {ends : List (List Node)} {i k x cap n : Nat}
    (rows : Rows d s ends (.tip cap) i k x)
    (ht : k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40))) :
    Amt im s (tipP (htCtx d.layer d.tree ends) k x n) 43 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true n e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  have bounds := d.bounds
  let lf := leafAtIdx d.layer k x
  obtain ⟨_,hi,_,hl,hdr,addr,len,nds⟩ := rows
  rw [addr] at ptr
  have ends3 : ∃ a b c, ends.getD lf [] = [a,b,c] := by
    change (ends.getD lf []).length = 3 at len
    generalize ends.getD lf [] = es at len ⊢
    obtain ⟨a,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨b,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨c,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    simp at len
    exact ⟨a,b,c,by rw [len]⟩
  obtain ⟨a,b,c,h3⟩ := ends3
  unfold lf at h3
  rw [h3] at nds
  obtain ⟨u,ru,pu,lu,rr,gu,mu,pkt⟩ := packet_leaf (layer := d.layer) (lf := lf) code s hp (by omega) (by omega) hn node base tree nonce ptr hdr
    a b c (by rw [ptr]; exact nds 0 (by decide))
    (by rw [ptr,bv_ofNat_add _ 24]; exact nds 1 (by decide))
    (by rw [ptr,bv_ofNat_add _ 48]; exact nds 2 (by decide))
  have p := hash_core hc u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) pkt
  simp only [tipP,htCtx,if_pos ht,h3,pure_bind]
  refine Amt.steps (k1 := 28) (K := 15) ru le_rfl le_rfl (Amt.bind p le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans lu,
    (gt _ (by decide)).trans rr,by simp [record]; omega⟩,
    gu.trans gt (by decide) (by decide),?_⟩
  intro a ha
  rw [mt,mu]
  all_goals
    simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega

def clearFrom (s : MachineState) (eb j n : Nat) :=
  ∀ k, j ≤ k → k < n → fld 32 s eb k = 0

theorem clearFrom.move {start : Nat} (h : clearFrom s eb start n)
    (same : Eqr s t eb (eb+24*n)) : clearFrom t eb start n :=
  fun k lo hi => (fld_congr same hi).trans (h k lo hi)

theorem clearFrom.cons (z : fld 32 s eb j = 0)
    (tail : clearFrom t eb (j+1) n) (same : Eqr s t eb (eb+24*(j+1))) :
    clearFrom t eb j n := by
  intro k lo hi
  by_cases e : k = j
  · subst k
    exact (fld_congr same (show j < j+1 by omega)).trans z
  exact tail k (by omega) hi

def changes (i eb j n : Nat) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+32),(eb+24*j,eb+24*n)]

structure Slab (s : MachineState) (i eb cap : Nat) (tip : Bool) (es : List PEnt) : Prop where
  high : i < 2048
  align : eb%8 = 0
  lo : 0x700000 ≤ eb
  room : eb+24*cap ≤ MEMORY_BYTES
  small : cap < 65535
  len : es.length ≤ cap
  count : countAt s (stateAddr i) = es.length
  limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb
  data : Marked s eb (es.mapIdx (record tip))

variable {tip : Bool}

theorem Slab.move (a : Slab s i eb cap tip es)
    (same : ∀ j, 0x40000 ≤ j → j < MEMORY_BYTES → t.getMem (W j) = s.getMem (W j)) :
    Slab t i eb cap tip es := by
  have := a.high
  have := a.lo
  have := a.room
  have := a.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨a.high,a.align,a.lo,a.room,a.small,a.len,?_,?_,?_,a.data.move ?_⟩
  · unfold countAt; unfold W at same
    rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact a.count
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),a.ptr]
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    exact same j (by omega) (by omega)

theorem changes.rows (hi : i < 2048) (lo : 0x700000 ≤ eb)
    (h : MemEqOutside (changes i eb j n) s t) : RowFrame d s t := by
  have bounds := d.bounds
  constructor
  · intro y hy o ho side
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro y yl yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem changes.trans {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (h : MemEqOutside (changes i eb a b) s t) (h' : MemEqOutside (changes i eb b c) t u) :
    MemEqOutside (changes i eb a c) s u := by
  intro p hp
  rw [h',h]
  all_goals
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega

def modified := [.x15,.x16] ++ askClob

theorem Context.keep {rs : List Reg} (a : Context s i) (g : RegsPreserved rs s t)
    (cl : rs ⊆ modified) (tree : t.getMem 0x1008 = s.getMem 0x1008)
    (kind : t.getMem (W (stateAddr i+40)) = s.getMem (W (stateAddr i+40))) :
    Context t i := by
  have h : RegsPreserved modified s t := fun r hr => g r (fun e => hr (cl e))
  exact ⟨a.toHere.keep h (by decide),(h _ (by decide)).trans a.buf,
    (h _ (by decide)).trans a.radix,tree.trans a.tree,
    (h _ (by decide)).trans (a.kind.trans kind.symm)⟩

theorem append (hc : CodeAt im pc completeCode) (hp : s.pc = pc+372)
    (ctx : Context s i) (a : Slab s i eb cap tip es)
    (lt : es.length < cap) (e : PEnt) (ready : Ready s tip es.length e) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = (if s.getReg .x27 = 0 then pc+432 else pc+32) ∧
      Context t i ∧ Slab t i eb cap tip (es++[e]) ∧ fld 32 t eb es.length = 0 ∧
      RegsPreserved modified s t ∧
      extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1 ∧
      MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
  have := a.small
  have := a.high
  have := a.lo
  have := a.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ca : CodeAt im (pc+372) countCode := CodeAt.sub hc 93 9 (by decide)
  have cb : CodeAt im (pc+408) saveCode := CodeAt.sub hc 102 5 (by decide)
  obtain ⟨v,run,pv,gv,ptr,_,_,cnt,sel,mv⟩ := count_run ca s hp (stateAddr i) eb es.length
    (by unfold stateAddr; omega) (by unfold stateAddr; omega) ctx.row a.count a.ptr (by omega)
  obtain ⟨w,step,pw,gw,mw,ent,link,zero⟩ := save_run cb v
    (by rw [pv,BitVec.add_assoc]; rfl) eb es.length a.align (by omega)
    (record tip es.length e) ptr ((gv _ (by decide)).trans ready.low)
    ((gv _ (by decide)).trans ready.high) ready.top ((gv _ (by decide)).trans ready.left)
    ((gv _ (by decide)).trans ready.right) ready.tags.1 ready.tags.2
  obtain ⟨t,back,pt,gt,mt⟩ := again (s := w) hc (by rw [pw,BitVec.add_assoc]; rfl)
  have reg : RegsPreserved modified s w := gv.trans gw (by decide) (by decide)
  rw [reg _ (by decide)] at pt
  have regs : RegsPreserved modified s t := reg.trans gt (by decide) (by decide)
  have mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
    intro p h
    rw [mt,mw,mv] <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢ <;> tauto
  have same (j : Nat) (hj : j < MEMORY_BYTES) (h1 : j < stateAddr i+24 ∨ stateAddr i+32 ≤ j)
      (h2 : j < eb+24*es.length) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [h1,h2]
  have equal : t.getMem (W (stateAddr i+24)) = v.getMem (W (stateAddr i+24)) := by
    rw [mt]; apply mw
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    omega
  have g : Payload s w eb es.length := by
    apply payload_of_mem
    intro j h1 h2
    rw [← mt]
    exact same j (by omega) (by unfold stateAddr; omega) h2
  have data := a.data.extend (e := e) g ent zero
  refine ⟨t,(run.trans step).trans back,pt,ctx.keep regs (fun _ x => x) ?_ ?_,
    ⟨a.high,a.align,a.lo,a.room,a.small,by simp; omega,?_,?_,?_,data.move (fun _ _ _ => mt _)⟩,
    by unfold fld lw; rw [mt]; exact link,regs,by rw [equal]; exact sel,mem⟩
  · apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · exact same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega)
  · unfold W at equal
    simp only [countAt,equal,List.length_append,List.length_singleton]
    exact cnt
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.ptr]

theorem tip_pointer (rows : Rows d s ys (.tip cap) i k x) :
    s.getMem (W (stateAddr i+40)) ≠ 0 := by
  have b := d.bounds
  obtain ⟨_,_,_,hl,_,ptr,_⟩ := rows
  unfold W
  rw [ptr]
  intro eq
  have z := congrArg BitVec.toNat eq
  rw [bv_ofNat_toNat_of_lt (by omega)] at z
  change _ = 0 at z
  omega

theorem question (hc : CodeAt im pc completeCode) (hp : s.pc = pc+32)
    (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) (loc : Located 3 (.tip cap) i k x)
    (lt : es.length < cap) :
    Amt im s (tipP (htCtx 3 0 ys) k x es.length) 47 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true es.length e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  obtain ⟨v,run,pv,nonce,gv,mv⟩ := gate hc hp a.high ctx a.count a.limit
  rw [if_pos lt] at pv
  have c : CodeAt im (pc+44) [0x000d8393#32] := CodeAt.sub hc 11 1 (by decide)
  have step := symRun_reloc tipPtr rfl c v pv trivial
  let w := tipPtr.res.st.toState v (tipPtr.res.pc.eval v + (pc+44-4096#64))
  have pw : w.pc = pc+48 := bv_reloc_off pc 44 4100 48 rfl
  have gw : RegsPreserved [.x7] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved askClob s w := gv.trans gw (by decide) (by decide)
  have mw : RowFrame d3.top s w := ⟨fun _ _ _ _ _ => mv _,fun _ _ _ => mv _⟩
  have cw := ctx.keep g (by decide) (mv _) (mv _)
  have ptr : w.getReg .x7 = w.getMem (W (stateAddr i+40)) := by
    change v.getReg .x27 = _
    rw [gv _ (by decide),ctx.kind]
    exact (mv _).symm
  have five : cap = 5 := loc.tip.1
  have code : CodeAt im (pc+48) leafCode := CodeAt.sub hc 12 28 (by decide)
  have q := query_leaf (shared hc) code w pw (mw.rows rows) loc.tip.2 (n := es.length)
    (by omega) cw.toHere cw.buf cw.radix cw.tree nonce ptr
  refine Amt.steps (k1 := 4) (K := 43) (run.trans step) le_rfl le_rfl (q.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,ready,gt,mt⟩
  exact ⟨calls,pt,ready,g.trans gt (by decide) (by decide),fun j hj => (mt j hj).trans (mv j)⟩

theorem tips_run (hc : CodeAt im pc completeCode)
    (loc : Located 3 (.tip cap) i k x) (m : Nat) (len : es.length+m = cap)
    (hp : s.pc = pc+32) (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) :
    Amt im s (tipsP (htCtx 3 0 ys) k x m es) (62*m+3) fun t F _ calls =>
      calls = m ∧ F.length = cap ∧ t.pc = pc+436 ∧ Slab t i eb cap true F ∧
      clearFrom t eb es.length cap ∧ RegsPreserved modified s t ∧ MemEqOutside (changes i eb es.length cap) s t := by
  induction m generalizing s es with
  | zero =>
    obtain ⟨t,run,pt,_,gt,mt⟩ := gate hc hp a.high ctx a.count a.limit
    rw [if_neg (by omega)] at pt
    rw [tipsP]
    exact Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl
      (Amt.pure ⟨rfl,by omega,pt,a.move (fun _ _ _ => mt _),fun _ _ _ => by omega,fun r hr => gt r
        (fun h => hr ((by decide : [Reg.x6,.x7] ⊆ modified) h)),fun j _ => mt j⟩)
  | succ m ih =>
    have lt : es.length < cap := by omega
    rw [tipsP]
    refine Amt.bind (question hc hp ctx a rows loc lt) (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,ready,gu,mu⟩
    have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
        u.getMem (W j) = s.getMem (W j) := by
      apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have hi := a.high
    have cu := ctx.keep gu (by decide) (mu _ (by decide))
      (same _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega))
    obtain ⟨v,step,pv,cv,av,zv,gv,_,mv⟩ := append hc pu cu (a.move same) lt e ready
    have nz : u.getReg .x27 ≠ 0 := by rw [gu _ (by decide),ctx.kind]; exact tip_pointer rows
    rw [if_neg nz] at pv
    have mem : MemEqOutside (changes i eb es.length (es++[e]).length) s v := by
      intro p h
      rw [mv,mu]
      all_goals
        simp only [changes,askRange,List.length_append,List.length_singleton,List.forall_mem_cons,
          List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
        omega
    have len' : (es++[e]).length + m = cap := by simp; omega
    have tail := ih len' pv cv av ((changes.rows hi a.lo mem).rows rows)
    refine Amt.mono (K := 15+(62*m+3)) ?_ (by omega) (fun _ _ _ _ _ res => res)
    refine Amt.steps (k1 := 15) step le_rfl le_rfl (tail.mono le_rfl ?_)
    rintro t F _ _ _ ⟨calls,lenF,pt,atF,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at zt mt
    have old : Eqr v t eb (eb+24*(es.length+1)) := by
      have := a.lo
      have := a.room
      intro j lo hi
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    exact ⟨by omega,lenF,pt,atF,clearFrom.cons zv zt old,(gu.trans gv (by decide) (by decide) :
      RegsPreserved modified s v).trans gt (by decide) (by decide),
      changes.trans (b := es.length+1) (by omega) (by omega) (by simpa using mem) mt⟩

theorem restore_slab {tip : Bool} (hd : d3.top.Descriptors s ys) (il : 2 ≤ i)
    (ih : i < 2*d3.top.width) (capEq : d3.capacity i = cap) (len : es.length ≤ cap)
    (cnt : countAt s (stateAddr i) = es.length)
    (data : Marked s (d3.entry i) (es.mapIdx (record tip))) :
    Slab s i (d3.entry i) cap tip es := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨al,lo,_,small,_⟩ := v.1 i il ih
  have hi := WalkPlan.entry_room v il ih
  obtain ⟨limit,ptr⟩ := hd.2 i il ih
  have bound : d3.bucket 1 ≤ MEMORY_BYTES := by rw [Setup.top_bounds.1]; decide
  have := d3.top.bounds
  subst cap
  exact ⟨by omega,al,lo,hi.trans bound,small,len,cnt,limit,ptr,data⟩

def CompletedTip (i cap : Nat) (t : MachineState) (a : Top.Child) : Prop :=
  ∃ F, a = (.tip F,cap,loneP F (List.range cap)) ∧ F.length = cap ∧
    Slab t i (d3.entry i) cap true F ∧ Batch t (.tip cap) i (.tip F)

theorem batch_tip (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (11+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+436 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have bounds := d3.top.bounds
  have il := rows.1
  have ih := rows.2.1
  have size := rows.2.2.1
  have slab := restore_slab hd (by omega) ih size ev rest.1 rest.2
  obtain ⟨u,go,pu,ctx,gu,mu⟩ := enter hc hp slab.high id
  rw [if_neg (tip_pointer rows)] at pu
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
      u.getMem (W j) = s.getMem (W j) := by
    apply mu
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have ru : RowFrame d3.top s u := by
    constructor
    · intro y hy o ho _
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega)
    · intro z lo hi
      exact high z (by omega) (by unfold MEMORY_BYTES; omega)
  have := slab.len
  have run := tips_run hc loc (cap-es.length) (by omega) pu ctx (slab.move high) (ru.rows rows)
  rw [batchP,show 11+62*(cap-es.length) = 8+(62*(cap-es.length)+3) by omega]
  refine Amt.steps (k1 := 8) go le_rfl le_rfl (Amt.bind run le_rfl ?_)
  rintro t F _ _ _ ⟨calls,len,pt,atF,zt,gt,mt⟩
  have mem : MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
    intro p h
    rw [mt p h,mu]
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have room : d3.entry i+24*F.length ≤ d3.bucket 1 := by
    rw [len,← size]
    exact WalkPlan.entry_room valid (by omega) ih
  have data : ListAt d3.top false t i (F.mapIdx (record true)) := by
    refine ⟨atF.ptr,?_,atF.data.1,by simp⟩
    rw [List.length_mapIdx]
    exact room.trans (by rw [Setup.top_bounds.1]; decide)
  refine Amt.pure ⟨by omega,pt,(gt _ (by decide)).trans (gu _ (by decide)),
    (gt _ (by decide)).trans ctx.id,(changes.rows slab.high slab.lo mem).descriptors hd,
    ⟨F,by rw [len],len,atF,ih,size,by omega,room,data⟩,zt,mem⟩

theorem side_run (hc : CodeAt im pc completeCode) (s : MachineState) (hp : s.pc = pc+160)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then pc+188 else pc+176) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+160) selectCode := CodeAt.sub hc 40 4 (by decide)
  have step := symRun_reloc selectBlock rfl c s hp (by
    simp only [Result.obligs,selectBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  refine ⟨_,step,?_,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v == 0#64 then 4124#64 else 4112#64) + (pc + 160 - 4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 160 4124 188 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 160 4112 176 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

private theorem ref_addr (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem addresses (hc : CodeAt im pc completeCode) (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have c : CodeAt im (pc+196) ptrCode := CodeAt.sub hc 49 14 (by decide)
  have step := symRun_reloc ptrBlock rfl c s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addr
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addr
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have f : CodeAt im (pc+252) flipCode := CodeAt.sub hc 63 1 (by decide)
    have z := symRun_reloc flipBlock rfl f u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩

shrincs_block leftPartner := symRun {} (partnerCode.take 3) 0x1000#64 3
shrincs_block rightPartner := symRun {} (partnerCode.drop 3) 0x1000#64 2

theorem partners_run (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (hi : i < 1024) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (idx : s.getReg .x20 = W ((st-1)/2+1)) :
    ∃ t n, n ≤ 7 ∧ Steps im s n n t ∧ t.pc = pc+196 ∧
      t.getReg .x7 = W (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,base,v,gu,mu⟩ := side_run hc s hp (st := st) hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = W (headAt s i) := by
    rw [gu _ (by decide),← head]; simp [W]
  have active : u.getReg .x20 = W ((st-1)/2+1) := (gu _ (by decide)).trans idx
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e,Nat.zero_ne_one,ite_false] at opp own
    have c : CodeAt im (pc+188) (partnerCode.drop 3) := CodeAt.sub hc 47 2 (by decide)
    have step := symRun_reloc rightPartner rfl c u pu trivial
    have g := SymState.regsPreserved (st := rightPartner.res.st) (clob := [.x24,.x25]) rfl u
      (rightPartner.res.pc.eval u + (pc + 188 - 4096#64))
    exact ⟨_,6,by decide,ru.trans step,bv_reloc_off pc 188 4104 196 rfl,base,v,
      by rw [opp]; exact num,by rw [own]; exact active,gu.trans g (by decide) (by decide),mu⟩
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    have c : CodeAt im (pc+176) (partnerCode.take 3) := CodeAt.sub hc 44 3 (by decide)
    have step := symRun_reloc leftPartner rfl c u pu trivial
    have g := SymState.regsPreserved (st := leftPartner.res.st) (clob := [.x24,.x25]) rfl u
      (leftPartner.res.pc.eval u + (pc + 176 - 4096#64))
    exact ⟨_,7,by decide,ru.trans step,bv_reloc_off pc 176 4116 196 rfl,base,v,
      by rw [own]; exact active,by rw [opp]; exact num,gu.trans g (by decide) (by decide),mu⟩

structure ChildAt (s : MachineState) (i : Nat) (a : PSt) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  high : d3.entry i + 24*a.es.length ≤ d3.bucket 1
  data : ∃ tip, EntsAt s (d3.entry i) (a.es.mapIdx (record tip))

theorem child_of_batch {tr : Tr} (data : Batch s tr i L) : ChildAt s i L := by
  cases tr <;> cases L
  · obtain ⟨_,_,_,hi,a⟩ := data
    exact ⟨a.ptr,hi,true,a.data⟩
  · exact data.elim
  · exact data.elim
  · obtain ⟨_,_,hi,a,_⟩ := data
    exact ⟨a.ptr,hi,false,a.data⟩

theorem ChildAt.read (a : ChildAt s i L) (il : 2 ≤ i) (ih : i < 824) (lt : j < L.es.length) :
    let b := d3.entry i
    b%8 = 0 ∧ 0x700000 ≤ b ∧ b+24*L.es.length ≤ MEMORY_BYTES ∧
    Val s (b+24*j) (L.at' j) := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨al,lo,_⟩ := v.1 i il ih
  obtain ⟨tip,d⟩ := a.data
  have hl := a.high
  rw [Setup.top_bounds.1] at hl
  have entry : d3.top.entry i = d3.entry i := rfl
  rw [entry] at lo
  have val := (d j (by simpa using lt)).1
  refine ⟨al,lo,by unfold MEMORY_BYTES; omega,?_⟩
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,lt,record,PSt.at'] using val

theorem take_pair (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length) :
    ∃ t k, k ≤ 24 ∧ Steps im s k k t ∧ t.pc = pc+264 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      t.getReg .x13 = W (d3.entry (2*i)+24*p.1) ∧
      t.getReg .x14 = W (d3.entry (2*i+1)+24*p.2) ∧
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d3 t i st q := by
  obtain ⟨u,n,hn,ru,pu,base,v,x,y,gu,mu⟩ := partners_run hc hp (by omega) node cur head idx
  obtain ⟨w,m,hm,rw',pw,z,w',ptr,gw,mw⟩ := addresses hc u pu (d := d3) (p := p) (by omega)
    base v x y (by rw [mu]; exact a.ptr) (by rw [mu]; exact b.ptr)
  have mem (r : Word) : w.getMem r = s.getMem r := (mw r).trans (mu r)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have link : CodeAt im (pc+256) popMarkedCode := CodeAt.sub hc 64 2 (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = pc+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d3 t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · obtain ⟨al,lo,bound,_⟩ := a.read (by omega) (by omega) lt.1
      have c := cur.same (t := w) mem
      simp only [Cursor,e,Nat.add_zero,Nat.zero_ne_one,ite_false] at c ptr ⊢
      exact pop_marked_run link w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo L.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.1 ptr
    · obtain ⟨al,lo,bound,_⟩ := b.read (by omega) (by omega) lt.2
      have c := cur.same (t := w) mem
      simp only [Cursor,e,ite_true] at c ptr ⊢
      exact pop_marked_run link w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo R.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.2 ptr
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show n+m+2 ≤ 24; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide)

theorem query_join (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length)
    (small : p.1 < 65535 ∧ p.2 < 65535) (j : Nat) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 53 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t false j e ∧ ixs e = p ∧
      RegsPreserved askClob s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d3 t i st q := by
  have hi : i < 412 := rows.2.1
  obtain ⟨u,n,hn,ru,pu,ux,uy,pl,pr,gu,mu,cq⟩ :=
    take_pair hc hp il hi ctx.toHere cur head idx a b lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx,vl⟩ := a.read (by omega) (by omega) lt.1
  obtain ⟨ay,ly,by',vr⟩ := b.read (by omega) (by omega) lt.2
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (W (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 x (k-1) 0 0 := by
    intro ne
    have hdr : s.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
      rows.2.2.2.2.2.2.1 ne
    have := loc.1
    have := loc.2.1
    unfold W at hdr ⊢
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  have tree : u.getMem 0x1008 = 0 :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans ctx.tree
  obtain ⟨v,rv,pv,gv,mv,pkt⟩ := packet_core (shared hc) u pu hi (ctx.toHere.keep gu (by decide))
    ((gu _ (by decide)).trans ctx.buf) pl pr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) tree (val (by omega) (by omega) vl)
    (val (by omega) (by omega) vr) (k := k) (j := x) word
  have ne : i ≠ 1 := by omega
  rw [if_neg ne] at pv
  have g : RegsPreserved askClob s v := gu.trans gv (by decide) (by decide)
  have z := hash_core (shared hc) v pv ((g _ (by decide)).trans ctx.buf)
    ((g _ (by decide)).trans ctx.radix) (pkt ne)
  have notTip : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x) := loc.join.2.1
  simp only [askP,htCtx,if_neg notTip,pure_bind]
  refine Amt.steps (k1 := 38) (K := 15) (ru.trans rv) (by omega) (by omega) (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ux),
    (gt _ (by decide)).trans ((gv _ (by decide)).trans uy),by simp [record]; omega⟩,
    rfl,g.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mv,mu]
    all_goals
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply Cursor.frameHash (d := d3.top) cq (Setup.plan_valid 3 0) (by omega) hi
    intro j lo up
    rw [mt,mv] <;> rw [bv_ofNat_toNat_of_lt up] <;>
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega

def update (i eb j n : Nat) :=
  [(0x1000,0x1008),(0x1010,0x1060),(stateAddr i+24,stateAddr i+40),(eb+24*j,eb+24*n)]

theorem moved (a : Slab s i eb cap false es) (mem : MemEqOutside (joinRange i) s t) :
    Slab t i eb cap false es := by
  have := a.high
  have := a.lo
  have := a.room
  have := a.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES)
      (far : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  refine ⟨a.high,a.align,a.lo,a.room,a.small,a.len,?_,?_,?_,a.data.move ?_⟩
  · unfold countAt; unfold W at same
    rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega)]
    exact a.count
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega),a.ptr]
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    exact same j (by omega) (by omega) (by unfold stateAddr; omega)

theorem cursor_after (hi : i < 412) (il : 2 ≤ i)
    (cur : Cursor d3 s i st q) (size : d3.capacity i = cap)
    (a : ChildAt orig (2*i) L) (b : ChildAt orig (2*i+1) R)
    (pairs : ∀ p ∈ q, p.1 < L.es.length ∧ p.2 < R.es.length)
    (sel : extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1)
    (lt : n < cap)
    (mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),
      (d3.entry i+24*n,d3.entry i+24*(n+1))] s t) : Cursor d3 t i st q := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (valid.1 i il (by change i < 824; omega)).2.1
  have links {j len : Nat} (ij : i < j) (jh : j < 824)
      (bound : d3.entry j+24*len ≤ d3.bucket 1) (k : Nat) (hk : k < len) :
      fld 32 t (d3.entry j) k = fld 32 s (d3.entry j) k := by
    have before : d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before valid il ij jh
    rw [size] at before
    rw [Setup.top_bounds.1] at bound
    unfold fld lw
    rw [mem]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  obtain ⟨side,xs,hd,ch,eq⟩ := cur
  unfold W at sel
  refine ⟨by rw [sel,side],xs,?_,Chain.congr ?_ ch,eq⟩
  · rw [mem,hd]
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro j hj
    rw [eq] at pairs
    have h := pairs _ (List.mem_map_of_mem (f := fun k =>
      if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · rw [e,Nat.add_zero]
      rw [if_neg (by omega)] at h
      exact links (by omega) (by omega) a.high j h.1
    · rw [e]
      rw [if_pos (by omega)] at h
      exact links (by omega) (by omega) b.high j h.2

theorem pending_run (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 68 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+432 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved modified s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pair := mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))
  have run := query_join hc hp il ctx cur head idx a b loc rows (by omega) (by omega) es.length
  rw [← bind_pure (askP _ _ _ _ _ _)]
  refine Amt.bind run (by decide) ?_
  rintro u e cost calls fee ⟨rfl,pu,ready,eq,gu,mu,cq⟩
  have cu : Context u i := by
    apply ctx.keep gu (by decide)
    · apply mu
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
      omega
    · apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      omega
  obtain ⟨t,step,pt,ct,atF,zt,gt,sel,mt⟩ := append hc pu cu (moved slab mu) lt e ready
  have zero : u.getReg .x27 = 0 := (gu _ (by decide)).trans (ctx.kind.trans rows.2.2.2.2.2.1)
  rw [if_pos zero] at pt
  have next := mi.ask lt eq
  have tail : Cursor d3 t i st q := by
    refine cursor_after hi il cq rows.2.2.1 a b ?_ sel lt mt
    intro z hz
    have := next.rng z (List.mem_append_right _ hz)
    omega
  refine (Amt.steps (k1 := 15) (K := 0) step le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ res => res)
  refine ⟨rfl,pt,eq,ct,tail,next,atF,zt,gu.trans gt (by decide) (by decide),?_⟩
  intro j hj
  rw [mt,mu]
  all_goals
    simp only [update,joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at hj ⊢
    omega

def flowCode : List (BitVec 32) := [
  0x0080006f#32,0x0240006f#32,0x0184e303#32,0x0004e383#32,0x00737c63#32,
  0x0204e303#32,0x00030a63#32,0x001d0a13#32,0x001a5a13#32,0xecdff06f#32]
def code := completeCode ++ flowCode
theorem code_length : code.length = 118 := rfl
theorem first (hc : CodeAt im pc code) : CodeAt im pc completeCode :=
  (Survive.Fold91.split_code hc).1

shrincs_block skip := symRun {} (flowCode.take 1) 0x1000#64 1
shrincs_block returnTip := symRun {} ((flowCode.drop 1).take 1) 0x1000#64 1
shrincs_block checkFull := symRun {} ((flowCode.drop 2).take 3) 0x1000#64 3
shrincs_block checkHead := symRun {} ((flowCode.drop 5).take 2) 0x1000#64 2
shrincs_block pairIndex := symRun {} (flowCode.drop 7) 0x1000#64 3

theorem full (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (ctx : Context s i) (a : Slab s i eb cap false es) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if es.length < cap then pc+452 else pc+472) ∧
      RegsPreserved [.x6,.x7] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have one : CodeAt im (pc+432) (flowCode.take 1) := CodeAt.sub hc 108 1 (by decide)
  have ru := symRun_reloc skip rfl one s hp trivial
  let u := skip.res.st.toState s (skip.res.pc.eval s + (pc+432-4096#64))
  have pu : u.pc = pc+440 := bv_reloc_off pc 432 4104 440 rfl
  have c : CodeAt im (pc+440) ((flowCode.drop 2).take 3) := CodeAt.sub hc 110 3 (by decide)
  have hi := a.high
  have row : u.getReg .x9 = BitVec.ofNat 64 (stateAddr i) := ctx.row
  have step := symRun_reloc checkFull rfl c u pu (by
    simp only [Result.obligs,checkFull.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (u.getMem (u.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (u.getMem (u.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = es.length := by
    unfold v
    rw [row,bv_ofNat_add (stateAddr i) 24,← a.count,countAt]
    change ((extractWord32 (s.getMem _) 0).zeroExtend 64).toNat = _
    simp; omega
  have wc : w.toNat = cap := by
    unfold w
    rw [row,← a.limit]
    change ((extractWord32 (s.getMem _) 0).zeroExtend 64).toNat = _
    simp [W]; omega
  have g : RegsPreserved [.x6,.x7] u
      (checkFull.res.st.toState u (checkFull.res.pc.eval u+(pc+440-4096#64))) :=
    SymState.regsPreserved rfl u _
  have g0 : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  refine ⟨_,ru.trans step,?_,g0.trans g (by decide) (by decide),fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4128#64 else 4108#64) + (pc+440-4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ es.length < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : es.length < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 440 4108#64 452 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 440 4128#64 472 rfl

theorem queue (hc : CodeAt im pc code) (hp : s.pc = pc+452)
    (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+476 else pc+460) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+452) ((flowCode.drop 5).take 2) := CodeAt.sub hc 113 2 (by decide)
  have step := symRun_reloc checkHead rfl c s hp (by
    simp only [Result.obligs,checkHead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v == 0#64 then 4120#64 else 4104#64) + (pc+452-4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_off pc 452 4120 476 rfl
  · simpa [z,mt eq.mpr z] using bv_reloc_off pc 452 4104 460 rfl
theorem set_index (hc : CodeAt im pc code) (hp : s.pc = pc+460)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+160 ∧ t.getReg .x20 = W ((st-1)/2+1) ∧
      RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+460) (flowCode.drop 7) := CodeAt.sub hc 115 3 (by decide)
  refine ⟨_,symRun_reloc pairIndex rfl c s hp trivial,bv_reloc_off pc 460 3796 160 rfl,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (s.getReg .x26+1#64) >>> 1 = _
  rw [index]
  apply BitVec.eq_of_toNat_eq
  simp [W,Nat.shiftRight_eq_div_pow]
  omega

theorem tip_run (hc : CodeAt im pc code) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (12+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+472 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have run := batch_tip (first hc) hp loc id hd rows ev rest
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t a k calls fee ⟨cnt,pt,sp,id,desc,done,zt,mem⟩
  have link : CodeAt im (pc+436) ((flowCode.drop 1).take 1) := CodeAt.sub hc 109 1 (by decide)
  have last := symRun_reloc returnTip rfl link t pt trivial
  let v := returnTip.res.st.toState t (returnTip.res.pc.eval t + (pc+436-4096#64))
  have vpc : v.pc = pc+472 := bv_reloc_off pc 436 4132 472 rfl
  refine (Amt.steps (k1 := 1) (K := 0) last le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  have vr : RowFrame d3.top t v := ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨F,eq,len,slab,hi,size,il,room,data⟩ := done
  exact ⟨cnt,vpc,sp,id,vr.descriptors desc,⟨F,eq,len,slab.move (fun _ _ _ => rfl),hi,size,il,
    room,⟨data.ptr,data.high,fun j h => data.data j h,by simp⟩⟩,zt.move (fun _ _ _ => rfl),mem⟩

def drain (c : Ctx) (cap k x : Nat) (L R : PSt) :
    List PEnt → List (Nat × Nat) → OracleComp HashSpec (List PEnt)
  | es, [] => pure es
  | es, p::q => if cap ≤ es.length then pure es else do
      let e ← askP c k x L R p
      drain c cap k x L R (es++[e]) q

theorem moreP_drain (c : Ctx) (m cap k x : Nat) (L R : PSt) (X Y : List PEnt)
    (st fuel : Nat) (es : List PEnt) (q : List (Nat × Nat)) :
    moreP c m cap k x L R X Y (fuel+(cap-es.length)) es st q =
      (do let F ← drain c cap k x L R es q
          if cap ≤ F.length then pure F
          else moreP c m cap k x L R X Y (fuel+(cap-F.length)) F st []) := by
  induction q generalizing es with
  | nil =>
    rw [drain,pure_bind]
    by_cases h : cap ≤ es.length
    · rw [if_pos h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
      cases fuel <;> simp only [moreP,h,if_true]
    · rw [if_neg h]
  | cons p q ih =>
    rw [drain]
    by_cases h : cap ≤ es.length
    · rw [if_pos h,pure_bind,if_pos h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
      cases fuel <;> simp only [moreP,h,if_true]
    · rw [if_neg h,bind_assoc,show fuel+(cap-es.length) = fuel+(cap-(es.length+1))+1 by omega,
        moreP,if_neg h]
      congr 1
      funext e
      simpa only [List.length_append,List.length_singleton] using ih (es++[e])

def clob : List Reg := .x20 :: modified

theorem update.rows (hi : i < 412) (lo : 0x700000 ≤ eb)
    (h : MemEqOutside (update i eb j n) s t) : RowFrame d3.top s t := by
  constructor
  · intro y hy o ho side
    change y < 824 at hy
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro y yl yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem ChildAt.after {j : Nat} {a : PSt}
    (h : MemEqOutside (update i (d3.entry i) n cap) s t)
    (il : 2 ≤ i) (hi : i < 412) (ij : i < j) (jh : j < 824) (le : cap ≤ d3.capacity i)
    (a' : ChildAt s j a) : ChildAt t j a := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (valid.1 i il (by change i < 824; omega)).2.1
  have before : d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before valid il ij jh
  have high := a'.high
  rw [Setup.top_bounds.1] at high
  obtain ⟨tip,data⟩ := a'.data
  refine ⟨?_,a'.high,tip,data.congr ?_⟩
  · unfold W
    rw [(update.rows hi lo h).row j jh 8 (by decide) (by decide)]
    exact a'.ptr
  · intro y yl yh
    rw [List.length_mapIdx] at yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem turn (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 77 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+432 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pos := (mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))).1
  obtain ⟨v,run,pv,gv,mv⟩ := full hc hp ctx slab
  rw [if_pos lt] at pv
  obtain ⟨u,step,pu,head,gu,mu⟩ := queue hc pv hi (ctx.toHere.keep gv (by decide)) (cur.same mv)
  rw [if_neg (by simp)] at pu
  obtain ⟨w,back,pw,idx,gw,mw⟩ := set_index hc pu
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans index)) (by omega) bound
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans ((mu _).trans (mv _))
  have g : RegsPreserved modified s u := gv.trans gu (by decide) (by decide)
  have f : RegsPreserved clob s w := g.trans gw (by decide) (by decide)
  have cw : Context w i :=
    ⟨ctx.toHere.keep f (by decide),(f _ (by decide)).trans ctx.buf,
     (f _ (by decide)).trans ctx.radix,(mem _).trans ctx.tree,
     (f _ (by decide)).trans (ctx.kind.trans (mem _).symm)⟩
  have frame : RowFrame d3.top s w := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have child {j : Nat} {A : PSt} (a : ChildAt s j A) : ChildAt w j A := by
    obtain ⟨ptr,high,tip,z⟩ := a
    exact ⟨by rw [mem,ptr],high,tip,z.congr (fun _ _ _ => mem _)⟩
  have num : (w.getReg .x6).toNat = headAt w i := by
    rw [gw _ (by decide),head,headAt,headAt,mw,mu]
  have pay := pending_run (first hc) pw il cw (cur.same mem) num idx (child a) (child b)
    loc (frame.rows rows) (slab.move (fun _ _ _ => mem _)) ls rs small mi lt
  refine Amt.steps (k1 := 9) (K := 68) ((run.trans step).trans back) le_rfl le_rfl (pay.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,eq,ct,cq,next,atF,zt,gt,mt⟩
  exact ⟨calls,pt,eq,ct,cq,next,atF,zt,f.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mem j)⟩

def Drained (pc : Word) (i cap nl nr st start : Nat) (s t : MachineState) (F : List PEnt)
    (cost calls : Nat) : Prop :=
  F.length = start+calls ∧ cost ≤ 77*calls+6 ∧ Context t i ∧
  Slab t i (d3.entry i) cap false F ∧ MoreI cap nl nr F st [] ∧
  (if cap ≤ F.length then t.pc = pc+472 else t.pc = pc+476 ∧ Cursor d3 t i st []) ∧
  clearFrom t (d3.entry i) start F.length ∧
  RegsPreserved clob s t ∧ MemEqOutside (update i (d3.entry i) start F.length) s t

theorem done (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (hi : i < 412) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (slab : Slab s i (d3.entry i) cap false es)
    (mi : MoreI cap nl nr es st q) (stop : cap ≤ es.length ∨ q = []) :
    Amt im s (pure es) (77*(cap-es.length)+6)
      (Drained pc i cap nl nr st es.length s) := by
  obtain ⟨v,run,pv,gv,mv⟩ := full hc hp ctx slab
  have empty : MoreI cap nl nr es st [] := by
    refine ⟨mi.len,?_,?_⟩
    · rw [List.append_nil]; exact (List.nodup_append.mp mi.nodup).1
    · rw [List.append_nil]
      exact fun p h => mi.rng p (List.mem_append_left _ h)
  by_cases lt : es.length < cap
  · rw [if_pos lt] at pv
    have eq := stop.resolve_left (by omega)
    subst q
    obtain ⟨t,step,pt,_,gt,mt⟩ := queue hc pv hi (ctx.toHere.keep gv (by decide)) (cur.same mv)
    rw [if_pos rfl] at pt
    have mem (j : Word) : t.getMem j = s.getMem j := (mt _).trans (mv _)
    have g : RegsPreserved modified s t := gv.trans gt (by decide) (by decide)
    refine (Amt.steps (k1 := 6) (K := 0) (run.trans step) le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,le_rfl,ctx.keep g (by decide) (mem _) (mem _),slab.move (fun _ _ _ => mem _),
      empty,by rw [if_neg (by omega)]; exact ⟨pt,cur.same mem⟩,
      fun _ _ _ => by omega,gv.trans gt (by decide) (by decide),fun j _ => mem j⟩
  · rw [if_neg lt] at pv
    refine (Amt.steps (k1 := 4) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,by decide,ctx.keep gv (by decide) (mv _) (mv _),slab.move (fun _ _ _ => mv _),
      empty,by rw [if_pos (by omega)]; exact pv,fun _ _ _ => by omega,fun r h => gv r
        (fun hr => h ((by decide : [Reg.x6,.x7] ⊆ clob) hr)),fun j _ => mv j⟩

theorem drain_run (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st q) :
    Amt im s (drain (htCtx 3 0 ys) cap k x L R es q) (77*(cap-es.length)+6)
      (Drained pc i cap nl nr st es.length s) := by
  have hi : i < 412 := rows.2.1
  induction q generalizing s es with
  | nil => rw [drain]; exact done hc hp hi ctx cur slab mi (.inr rfl)
  | cons p q ih =>
    rw [drain]
    by_cases full : cap ≤ es.length
    · rw [if_pos full]; exact done hc hp hi ctx cur slab mi (.inl full)
    rw [if_neg full]
    have lt : es.length < cap := by omega
    refine Amt.bind (turn hc hp il ctx cur index bound a b loc rows slab ls rs small mi lt)
      (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,_,cu,cq,next,au,zu,gu,mu⟩
    have le : es.length+1 ≤ d3.capacity i := by
      have z : d3.capacity i = cap := rows.2.2.1
      omega
    have tail := ih pu cu cq ((gu _ (by decide)).trans index)
      (a.after mu il hi (by omega) (by omega) le) (b.after mu il hi (by omega) (by omega) le)
      ((update.rows hi slab.lo mu).rows rows) au next
    refine tail.mono (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rintro t F c h _ ⟨len,price,ct,atF,inv,exit,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at len zt mt
    have old : Eqr u t (d3.entry i) (d3.entry i+24*(es.length+1)) := by
      have := slab.lo
      have := slab.room
      intro j lo hi'
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    refine ⟨by omega,by omega,ct,atF,inv,exit,clearFrom.cons zu zt old,gu.trans gt (by decide) (by decide),?_⟩
    intro j hj
    rw [mt,mu]
    all_goals
      simp only [update,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega

shrincs_block emptyTest := symRun {} [0xff5d7ee3#32] 0x1000#64 1

theorem at_end (link : CodeAt im (pc+476) [0xff5d7ee3#32]) (hp : s.pc = pc+476)
    (num : s.getReg .x26 = W st) (total : s.getReg .x21 = W n)
    (small : st < 2^32) (bound : n < 2^32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if st < n then pc+480 else pc+472) ∧
      RegsPreserved [] s t ∧ ∀ j, t.getMem j = s.getMem j := by
  refine ⟨_,symRun_reloc emptyTest rfl link s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x26).ult (s.getReg .x21) then 4092#64 else 4100#64) +
    (pc+476-4096#64) = _
  have lt : (!(s.getReg .x26).ult (s.getReg .x21)) = true ↔ ¬ st < n := by
    unfold W at num total
    simp [num,total,BitVec.ult]; omega
  simp only [lt]
  by_cases e : st < n
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 476 4100#64 480 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 476 4092#64 472 rfl

structure Prefix (aux : MachineState → Nat → Prop) (i cap nl nr : Nat)
    (s : MachineState) (es : List PEnt) (st : Nat) : Prop where
  ctx : Context s i
  slab : Slab s i (d3.entry i) cap false es
  pairs : MoreI cap nl nr es st []
  num : s.getReg .x26 = W st
  total : s.getReg .x21 = W (nl+nr)
  keep : aux s st

def Stable (aux : MachineState → Nat → Prop) (i cap : Nat) : Prop :=
  ∀ {s t : MachineState} {j n st : Nat}, j ≤ n → n ≤ cap → aux s st →
    RegsPreserved clob s t → MemEqOutside (update i (d3.entry i) j n) s t → aux t st

def Advance (im : Image) (pc : Word) (aux : MachineState → Nat → Prop)
    (ys : List (List Node)) (i k x m cap : Nat) (l r : Tr) (L R : PSt) (nl nr : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {st : Nat}, s.pc = pc+480 →
    Prefix aux i cap nl nr s es st → Cursor d3 s i st [] →
    ChildAt s (2*i) L → ChildAt s (2*i+1) R → Rows d3.top s ys (.join m cap l r) i k x →
    es.length < cap → st < nl+nr →
    ∃ t steps cycles, Steps im s steps cycles t ∧ steps ≤ cycles ∧ cycles ≤ 160 ∧
      t.pc = pc+432 ∧ Context t i ∧ Slab t i (d3.entry i) cap false es ∧
      Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) ∧
      t.getReg .x26 = W (st+1) ∧ t.getReg .x21 = W (nl+nr) ∧ aux t (st+1) ∧
      ChildAt t (2*i) L ∧ ChildAt t (2*i+1) R ∧ Rows d3.top t ys (.join m cap l r) i k x

def StableFrom (aux : MachineState → Nat → Prop) (i cap start : Nat) : Prop :=
  ∀ {s t : MachineState} {j n st : Nat}, start ≤ j → j ≤ n → n ≤ cap → aux s st →
    RegsPreserved clob s t → MemEqOutside (update i (d3.entry i) j n) s t → aux t st

def StableWrites (aux : MachineState → Nat → Prop) (i cap start : Nat) : Prop :=
  ∀ {s t : MachineState} {j n st : Nat}, start ≤ j → j ≤ n → n ≤ cap → aux s st →
    countAt s (stateAddr i) = j → countAt t (stateAddr i) = n →
    clearFrom t (d3.entry i) j n →
    RegsPreserved clob s t → MemEqOutside (update i (d3.entry i) j n) s t → aux t st

theorem more_loop_writes (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = pc+432) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (77*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  induction remaining using Nat.strong_induction_on generalizing s st es q with
  | h remaining ih =>
    rw [moreP_drain]
    have hi : i < 412 := rows.2.1
    have d := drain_run hc hp il ctx cur index (by omega) a b loc rows slab ls rs small mi
    refine Amt.bind d (by omega) ?_
    rintro u F cost calls _ ⟨flen,price,cu,au,inv,exit,zu,gu,mu⟩
    have ku := stable lower (by omega : es.length ≤ F.length) au.len keep slab.count au.count zu gu mu
    have num := (gu _ (by decide : Reg.x26 ∉ clob)).trans index
    have sum := (gu _ (by decide : Reg.x21 ∉ clob)).trans total
    by_cases full : cap ≤ F.length
    · rw [if_pos full] at exit ⊢
      exact Amt.pure ⟨exit,flen,st,cu,au,inv,num,sum,ku⟩
    rw [if_neg full] at exit ⊢
    obtain ⟨v,run,pv,gv,mv⟩ := at_end link exit.1 num sum (by omega) (by omega)
    have mem : MemEqOutside (update i (d3.entry i) es.length F.length) s v :=
      fun j hj => (mv _).trans (mu j hj)
    have pref : Prefix aux i cap nl nr v F st :=
      ⟨cu.keep gv (by decide) (mv _) (mv _),au.move (fun _ _ _ => mv _),inv,
        (gv _ (by decide)).trans num,(gv _ (by decide)).trans sum,
        stable lower (by omega : es.length ≤ F.length) au.len keep slab.count
          (au.move (t := v) (fun _ _ _ => mv _)).count (zu.move (fun _ _ _ => mv _)) (gu.trans gv (by decide) (by decide)) mem⟩
    have sz := au.len
    rw [show seed+remaining+(cap-F.length) = seed+remaining+(cap-F.length-1)+1 by omega,
      moreP,if_neg full,List.length_take,List.length_take,min_eq_left ls,min_eq_left rs]
    by_cases h : st < nl+nr
    · rw [if_pos h] at pv ⊢
      have le : F.length ≤ d3.capacity i := by
        have z : d3.capacity i = cap := rows.2.2.1
        omega
      obtain ⟨w,n,c,step,nc,bill,pw,cw,aw,cq,num',sum',kw,lw,rw',rows'⟩ :=
        advance pv pref (exit.2.same mv) (a.after mem il hi (by omega) (by omega) le)
          (b.after mem il hi (by omega) (by omega) le) ((update.rows hi slab.lo mem).rows rows)
          (by omega) h
      have next : MoreI cap nl nr F (st+1) (newP m (L.es.take nl) (R.es.take nr) st) := by
        have a1 : (L.es.take nl).length = nl := by simp [ls]
        have b1 : (R.es.take nr).length = nr := by simp [rs]
        have z : MoreI cap (L.es.take nl).length (R.es.take nr).length F st [] := by rwa [a1,b1]
        simpa only [a1,b1] using z.read (b := m)
      have recRun := ih (remaining-1) (by omega) (by omega) (by omega) pw cw cq num' sum' kw lw rw' rows' aw next
      rw [show seed+remaining+(cap-F.length-1) = seed+(remaining-1)+(cap-F.length) by omega]
      refine Amt.mono (K := 161+(77*(cap-F.length)+167*(remaining-1)+7)) ?_
        (by omega) (fun _ _ _ _ _ z => z)
      refine Amt.steps (k1 := 161) (run.trans step) (by omega) (by omega) (recRun.mono le_rfl ?_)
      rintro t G _ _ _ ⟨pt,size,post⟩
      exact ⟨pt,by omega,post⟩
    · rw [if_neg h] at pv ⊢
      exact (Amt.steps (k1 := 1) (K := 0) run le_rfl le_rfl (Amt.pure
        (Q := fun t G _ count => t.pc = pc+472 ∧ G.length = es.length+(calls+count) ∧
          ∃ step, Prefix aux i cap nl nr t G step) ⟨pv,flen,st,pref⟩)).mono
        (by omega) (fun _ _ _ _ _ z => z)

theorem more_run_writes (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  obtain ⟨v,run,pv,ctx,gv,mv⟩ := enter (first hc) hp slab.high id
  rw [if_pos (show s.getMem (W (stateAddr i+40)) = 0 from rows.2.2.2.2.2.1)] at pv
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < 2^64) :
      v.getMem (W j) = s.getMem (W j) := by
    apply mv
    unfold W; rw [bv_ofNat_toNat_of_lt hi]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have frame : RowFrame d3.top s v := by
    constructor
    · intro y hy o ho _
      change y < 824 at hy
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    · intro z lo hi
      exact high z (by omega) (by omega)
  have cq := Cursor.frameHash (d := d3.top) cur valid (by omega) rows.2.1 high
  have child {j : Nat} {A : PSt} (jl : 2 ≤ j) (jh : j < 824) (h : ChildAt s j A) :
      ChildAt v j A := by
    obtain ⟨ptr,room,tip,data⟩ := h
    rw [Setup.top_bounds.1] at room
    have low : 0x700000 ≤ d3.entry j := (valid.1 j jl jh).2.1
    refine ⟨?_,by rw [Setup.top_bounds.1]; exact room,tip,data.congr ?_⟩
    · rw [high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),ptr]
    · intro z l h
      rw [List.length_mapIdx] at h
      exact high z (by omega) (by omega)
  have hi : i < 412 := rows.2.1
  have loop := more_loop_writes hc link il loc ls rs small @stable lower @advance (es.length+st) (nl+nr-st)
    (by omega) pv ctx cq ((gv _ (by decide)).trans index) ((gv _ (by decide)).trans total)
    (keep _ gv mv) (child (by omega) (by omega) a) (child (by omega) (by omega) b)
    (frame.rows rows) (slab.move (fun j lo hi => high j lo (by unfold MEMORY_BYTES at hi; omega))) mi
  have := mi.len
  rw [show cap+nl+nr = es.length+st+(nl+nr-st)+(cap-es.length) by omega,
    show 77*(cap-es.length)+167*(nl+nr-st)+15 = 8+(77*(cap-es.length)+167*(nl+nr-st)+7) by omega]
  exact Amt.steps (k1 := 8) run le_rfl le_rfl loop

theorem more_loop_from (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableFrom aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = pc+432) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (77*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step :=
  more_loop_writes hc link il loc ls rs small (start := start) (aux := aux)
    (fun lo le hi h _ _ _ => stable lo le hi h) lower @advance seed remaining len hp ctx cur index total keep a b rows slab mi

theorem more_run_from (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableFrom aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step :=
  more_run_writes hc link il loc ls rs small (start := start) (aux := aux)
    (fun lo le hi h _ _ _ => stable lo le hi h) lower @advance hp id cur index total keep a b rows slab mi le

theorem more_loop (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (stable : Stable aux i cap)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = pc+432) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (77*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step :=
  more_loop_from hc link il loc ls rs small (start := 0) (aux := aux)
    (fun _ => stable) (Nat.zero_le _) @advance seed remaining len hp ctx cur index total keep a b rows slab mi

theorem more_run (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (stable : Stable aux i cap)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step :=
  more_run_from hc link il loc ls rs small (start := 0) (aux := aux)
    (fun _ => stable) (Nat.zero_le _) @advance hp id cur index total keep a b rows slab mi le

def chooseCode : List (BitVec 32) := [
  0x001d7893#32,0x001d5793#32,0x001d0d13#32,0x00000393#32,
  0x00018313#32,0x00088463#32,0x00020313#32,0x0a67fc63#32]
def loadNextCode : List (BitVec 32) := [
  0x00741313#32,0x01230333#32,0x00689393#32,0x00730333#32,0x00836803#32,
  0x00179313#32,0x00f30333#32,0x00331313#32,0x00680333#32,
  0x00033683#32,0x00833703#32,0x00178793#32]
def advanceCode := chooseCode ++ loadNextCode ++ readPublishCode ++
  [0xf01ff06f#32] ++ stateCode ++ [0xef1ff06f#32]

theorem advance_length : advanceCode.length = 57 := rfl

shrincs_block chooseBlock := symRun {} (chooseCode.take 6) 0x1000#64 6
shrincs_block otherBlock := symRun {} [0x00020313#32] 0x1000#64 1
shrincs_block pastBlock := symRun {} [0x0a67fc63#32] 0x1000#64 1

def nextRegs := [Reg.x6,.x7,.x15,.x17,.x26]

theorem choose (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+480)
    (num : s.getReg .x26 = W st) (ls : s.getReg .x3 = W nl) (rs : s.getReg .x4 = W nr)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (lt : st < nl+nr) :
    ∃ t n, n ≤ 8 ∧ Steps im s n n t ∧
      t.pc = (if st/2 < (if st%2 = 0 then nl else nr) then pc+512 else pc+692) ∧
      t.getReg .x17 = W (st%2) ∧ t.getReg .x15 = W (st/2) ∧ t.getReg .x26 = W (st+1) ∧
      t.getReg .x7 = 0 ∧ RegsPreserved nextRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+480) (chooseCode.take 6) := by
    rw [← BitVec.add_zero (pc+480)]; exact CodeAt.sub hc 0 6 (by decide)
  have run := symRun_reloc chooseBlock rfl c s hp trivial
  let v := chooseBlock.res.st.toState s (chooseBlock.res.pc.eval s + (pc+480-4096#64))
  have gv : RegsPreserved nextRegs s v := SymState.regsPreserved rfl s _
  have par : (s.getReg .x26 &&& 1#64) = W (st%2) := by
    rw [num,show 1#64 = W (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_and,BitVec.toNat_ofNat]
    norm_num
    omega
  have index : v.getReg .x15 = W (st/2) := by
    change s.getReg .x26 >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    simp [num,W,Nat.shiftRight_eq_div_pow]; omega
  have step : v.getReg .x26 = W (st+1) := by
    change s.getReg .x26 + 1#64 = _
    unfold W at num ⊢
    rw [num,bv_ofNat_add st 1]
  have z : W (st%2) = 0#64 ↔ st%2 = 0 := by
    rw [← BitVec.toNat_inj]; simp [W]; omega
  have pv : v.pc = if st%2 = 0 then pc+508 else pc+504 := by
    change (if (s.getReg .x26 &&& 1#64) == 0#64 then 4124#64 else 4120#64) +
      (pc+480-4096#64) = _
    by_cases h : st%2 = 0
    · simpa [par,z,h] using bv_reloc_off pc 480 4124 508 rfl
    · simpa [par,z,h] using bv_reloc_off pc 480 4120 504 rfl
  let len := if st%2 = 0 then nl else nr
  have pick : ∃ u k, k ≤ 7 ∧ Steps im s k k u ∧ u.pc = pc+508 ∧
      u.getReg .x6 = W len ∧ u.getReg .x17 = W (st%2) ∧ u.getReg .x15 = W (st/2) ∧
      u.getReg .x26 = W (st+1) ∧ u.getReg .x7 = 0 ∧ RegsPreserved nextRegs s u ∧
      ∀ p, u.getMem p = s.getMem p := by
    by_cases h : st%2 = 0
    · rw [if_pos h] at pv
      exact ⟨v,6,by decide,run,pv,by unfold len; rw [if_pos h]; exact ls,par,index,step,rfl,gv,fun _ => rfl⟩
    rw [if_neg h] at pv
    have link : CodeAt im (pc+504) [0x00020313#32] := by
      have a := CodeAt.sub hc 6 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    have r := symRun_reloc otherBlock rfl link v pv trivial
    have g := SymState.regsPreserved (st := otherBlock.res.st) (clob := [.x6]) rfl v
      (otherBlock.res.pc.eval v + (pc+504-4096#64))
    exact ⟨_,7,le_rfl,run.trans r,bv_reloc_off pc 504 4100 508 rfl,
      by unfold len; rw [if_neg h]; exact rs,par,index,step,rfl,gv.trans g (by decide) (by decide),fun _ => rfl⟩
  obtain ⟨u,k,hk,r,pu,size,side,ix,nxt,zero,g,mem⟩ := pick
  have link : CodeAt im (pc+508) [0x0a67fc63#32] := by
    have a := CodeAt.sub hc 7 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,k+1,by omega,r.trans (symRun_reloc pastBlock rfl link u pu trivial),?_,side,ix,nxt,zero,g.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),fun z => mem z⟩
  rw [SymState.toState_pc]
  change (if !(u.getReg .x15).ult (u.getReg .x6) then 4280#64 else 4100#64) +
    (pc+508-4096#64) = (if st/2 < len then _ else _)
  have test : (!(u.getReg .x15).ult (u.getReg .x6)) = true ↔ ¬ st/2 < len := by
    have hl : len ≤ 65535 := by unfold len; split <;> omega
    simp [ix,size,W,BitVec.ult]; omega
  simp only [test]
  by_cases e : st/2 < len
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 508 4100#64 512 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 508 4280#64 692 rfl

shrincs_block nextBase := symRun {} (loadNextCode.take 4) 0x1000#64 4
shrincs_block nextRead := symRun {} [0x00836803#32] 0x1000#64 1
shrincs_block nextValue := symRun {} (loadNextCode.drop 5) 0x1000#64 7
shrincs_block backHit := symRun {} [0xf01ff06f#32] 0x1000#64 1
shrincs_block backSkip := symRun {} [0xef1ff06f#32] 0x1000#64 1

theorem value_next (hc : CodeAt im (pc+480) advanceCode) (pu : s.pc = pc+532)
    {v : Node} (base : s.getReg .x16 = W eb) (ix : s.getReg .x15 = W j)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x13,.x14,.x15] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cp : CodeAt im (pc+532) (loadNextCode.drop 5) := by
    have a := CodeAt.sub hc 13 7 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have loc : s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) =
      W (eb+24*j) := by rw [base,ix]; unfold W; rw [t24,bv_ofNat_add]
  have hm : MEMORY_BYTES = 2^24 := rfl
  have load := symRun_reloc nextValue rfl cp s pu (by
    simp only [Result.obligs,nextValue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (1#64).toNat % 64 = 1 by rfl,show (3#64).toNat % 64 = 3 by rfl,loc]
    simp only [W,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := nextValue.res.st.toState s (nextValue.res.pc.eval s + (pc+532-4096#64))
  have gt : RegsPreserved [.x6,.x13,.x14,.x15] s t := SymState.regsPreserved rfl s _
  refine ⟨t,load,bv_reloc_off pc 532 4124 560 rfl,base,?_,?_,?_,
    gt,fun _ => rfl⟩
  · change s.getReg .x15 + 1#64 = _
    rw [ix]; unfold W; rw [bv_ofNat_add j 1]
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3)) = _
    rw [loc]; exact val.1
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) + 8#64) = _
    rw [loc]; unfold W; rw [bv_ofNat_add _ 8]; exact val.2.1

theorem read_base (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+528)
    (hi : j < 824) (reg : s.getReg .x6 = W (stateAddr j))
    (ptr : (extractWord32 (s.getMem (W (stateAddr j+8))) 0).toNat = eb) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+528) [0x00836803#32] := by
    have a := CodeAt.sub hc 12 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,symRun_reloc nextRead rfl c s hp (by
    simp only [Result.obligs,nextRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega),bv_reloc_off pc 528 4100 532 rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (extractWord32 (s.getMem (s.getReg .x6 + 8#64)) 0).zeroExtend 64 = _
  rw [reg]; unfold W; rw [bv_ofNat_add (stateAddr j) 8,← ptr]
  apply BitVec.eq_of_toNat_eq
  simp [W]

theorem load_base (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+512)
    {side : Nat} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x6,.x7,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+512) (loadNextCode.take 4) := by
    have a := CodeAt.sub hc 8 4 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have addr : ((s.getReg .x8 <<< 7) + s.getReg .x18) + (s.getReg .x17 <<< 6) =
      W (stateAddr (2*i+side)) := by
    have high : W i <<< 7 = W (128*i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    have low : W side <<< 6 = W (64*side) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    rw [id,tbl,par,high,low]
    unfold W
    rw [show (0x40000 : Word) = 0x40000#64 by rfl,bv_ofNat_add (128*i) 0x40000,bv_ofNat_add]
    congr 1; unfold stateAddr; omega
  have step := symRun_reloc nextBase rfl c s hp trivial
  let u := nextBase.res.st.toState s (nextBase.res.pc.eval s + (pc+512-4096#64))
  have g : RegsPreserved [.x6,.x7] s u := SymState.regsPreserved rfl s _
  have pu : u.pc = pc+528 := bv_reloc_off pc 512 4112 528 rfl
  have h : u.getReg .x6 = W (stateAddr (2*i+side)) := addr
  obtain ⟨t,r,pt,base,gt,mt⟩ := read_base hc pu (by omega : 2*i+side < 824) h (eb := eb) ptr
  exact ⟨t,step.trans r,pt,base,g.trans gt (by decide) (by decide),fun z => mt z⟩

theorem load_next (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+512)
    {side : Nat} {v : Node} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side) (idx : s.getReg .x15 = W j)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  obtain ⟨u,step,pu,base,g,mem⟩ := load_base hc hp hi hs id tbl par ptr
  have vu : Val u (eb+24*j) v := by unfold Val; rw [mem,mem]; exact val
  obtain ⟨t,r,pt,b,idx',lo,high,gt,mt⟩ := value_next hc pu base ((g _ (by decide)).trans idx) ea room vu
  exact ⟨t,step.trans r,pt,b,idx',lo,high,g.trans gt (by decide) (by decide),fun z => (mt z).trans (mem z)⟩

theorem back (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+688 ∨ s.pc = pc+704) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+432 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  rcases hp with h|h
  · have c : CodeAt im (pc+688) [0xf01ff06f#32] := by
      have a := CodeAt.sub hc 52 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backHit rfl c s h trivial,bv_reloc_off pc 688 3840 432 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have c : CodeAt im (pc+704) [0xef1ff06f#32] := by
      have a := CodeAt.sub hc 56 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backSkip rfl c s h trivial,bv_reloc_off pc 704 3824 432 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

def leftN (st nl : Nat) := min ((st+1)/2) nl
def rightN (st nr : Nat) := min (st/2) nr

structure Front (i m : Nat) (L R : PSt) (nl nr : Nat) (s : MachineState) (st : Nat) : Prop where
  left : Queues s (d3.bucket i) m 0 (d3.entry (2*i)) L.es (leftN st nl)
  right : Queues s (d3.bucket i) m 1 (d3.entry (2*i+1)) R.es (rightN st nr)
  zl : clearFrom s (d3.entry (2*i)) (leftN st nl) nl
  zr : clearFrom s (d3.entry (2*i+1)) (rightN st nr) nr

theorem Front.move (f : Front i m L R nl nr s st)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : d3.entry (2*i)+24*nl ≤ d3.bucket 1) (b : d3.entry (2*i+1)+24*nr ≤ d3.bucket 1)
    (eq : ∀ p : Word, d3.entry (2*i) ≤ p.toNat → p.toNat < 0xdad2a0 →
      t.getMem p = s.getMem p) : Front i m L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have ⟨lo,up⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at up
  have ab : d3.entry (2*i) ≤ d3.entry (2*i+1) :=
    (Nat.le_add_right ..).trans (WalkPlan.slab_before (d := d3.top) v (by omega : 2 ≤ 2*i)
      (by omega : 2*i < 2*i+1) (by change 2*i+1 < 824; omega))
  have move {side eb n : Nat} {xs : List PEnt} (le : d3.entry (2*i) ≤ eb) (hs : side < 2)
      (room : eb+24*n ≤ d3.bucket 1) (q : Queues s (d3.bucket i) m side eb xs n) :
      Queues t (d3.bucket i) m side eb xs n := by
    intro x hx
    have read (z : Nat) (hz : z ≤ 2) :
        t.getHalfword (W (Packed.slot (d3.bucket i) x side+z)) =
          s.getHalfword (W (Packed.slot (d3.bucket i) x side+z)) := by
      have al : d3.bucket i%8 = 0 := (v.2 i (by omega) hi).1
      rw [MachineState.getHalfword,MachineState.getHalfword,eq]
      all_goals unfold W Packed.slot; rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (q x hx).1,
      (congrArg BitVec.toNat (read 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
    intro j hj
    have := List.mem_range.mp (List.mem_filter.mp hj).1
    unfold fld lw
    rw [eq] <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have clear {eb j n : Nat} (le : d3.entry (2*i) ≤ eb) (room : eb+24*n ≤ d3.bucket 1)
      (z : clearFrom s eb j n) : clearFrom t eb j n := by
    intro k h klt
    rw [← z k h klt]
    unfold fld lw
    rw [eq] <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  exact ⟨move le_rfl (by decide) (by unfold leftN; omega) f.left,
    move ab (by decide) (by unfold rightN; omega) f.right,clear le_rfl a f.zl,clear ab b f.zr⟩

def linksArea (i m nl nr : Nat) := [(stateAddr i+24,stateAddr i+40),
  (d3.entry (2*i),d3.entry (2*i)+24*nl),(d3.entry (2*i+1),d3.entry (2*i+1)+24*nr),
  (d3.bucket i,d3.bucket i+8*m)]

structure Edited (s t : MachineState) (i m : Nat) (L R : PSt) (nl nr : Nat) : Prop where
  mem : MemEqOutside (linksArea i m nl nr) s t
  count : countAt t (stateAddr i) = countAt s (stateAddr i)
  left : Payload s t (d3.entry (2*i)) L.es.length
  right : Payload s t (d3.entry (2*i+1)) R.es.length

theorem Edited.rows (e : Edited s t i m L R nl nr) (il : 2 ≤ i) (hi : i < 412) :
    RowFrame d3.top s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have bd := (Plan.bucket_room v (by omega) hi).1
  rw [Setup.top_bounds.1] at bd
  constructor
  · intro j hj off ho side
    change j < 824 at hj
    apply e.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro z zl zh
    apply e.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem ChildAt.edit (a : ChildAt s j L) (jh : j < 824) (rows : RowFrame d3.top s t)
    (data : Payload s t (d3.entry j) L.es.length) : ChildAt t j L := by
  obtain ⟨tip,ents⟩ := a.data
  refine ⟨by unfold W; rw [rows.row j jh 8 (by decide) (by decide)]; exact a.ptr,a.high,tip,?_⟩
  intro k hk
  obtain ⟨u,v,w,_⟩ := data k (by simpa using hk)
  simp only [EntAt,Val,u,v,w]
  exact ents k hk

theorem published {p : Nat} (hi : i < 412) (il : 2 ≤ i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (bd : d3.bucket 1 ≤ d3.bucket i) (slot : d3.bucket i ≤ p ∧ p+8 ≤ d3.bucket i+8*m)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (f : Front i m L R nl nr s st)
    (mem : MemEqOutside [(stateAddr i+24,stateAddr i+40),
      (d3.entry (2*i+st%2),d3.entry (2*i+st%2)+24*(st/2)),(p,p+8)] s t)
    (cnt : countAt t (stateAddr i) = countAt s (stateAddr i))
    (data : Payload s t (d3.entry (2*i+st%2)) (st/2+1)) :
    Edited s t i m L R nl nr ∧ clearFrom t (d3.entry (2*i)) (leftN (st+1) nl) nl ∧
      clearFrom t (d3.entry (2*i+1)) (rightN (st+1) nr) nr := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have last := b.high
  have top := Setup.top_bounds.1
  have info : (st%2 = 0 ∧ st/2 < nl) ∨ (st%2 = 1 ∧ st/2 < nr) := by
    split at he <;> omega
  have write : MemEqOutside (linksArea i m nl nr) s t := by
    intro z hz
    apply mem
    simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega
  have same (y : Nat) (yl : d3.entry (2*i) ≤ y) (yh : y < d3.bucket 1)
      (avoid : y < d3.entry (2*i+st%2) ∨ d3.entry (2*i+st%2)+24*(st/2) ≤ y) :
      t.getMem (W y) = s.getMem (W y) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have payload {eb n : Nat} (low : d3.entry (2*i) ≤ eb) (room : eb+24*n ≤ d3.bucket 1)
      (which : eb = d3.entry (2*i+st%2) ∨ eb+24*n ≤ d3.entry (2*i+st%2) ∨
        d3.entry (2*i+st%2)+24*(st/2) ≤ eb) : Payload s t eb n := by
    intro j hj
    by_cases active : eb = d3.entry (2*i+st%2) ∧ j < st/2
    · rw [active.1]; exact data j (by omega)
    unfold fld lw
    rw [same _ (by omega) (by omega) (by omega),same _ (by omega) (by omega) (by omega),
      same _ (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl,id⟩
  refine ⟨⟨write,cnt,payload le_rfl a.high ?_,payload (by omega) last ?_⟩,?_,?_⟩
  · rcases info with h|h <;> simp only [h.1,Nat.add_zero,eq_self,true_or]; omega
  · rcases info with h|h <;> simp only [h.1,Nat.add_zero,eq_self,true_or]; omega
  · intro j hj jlt
    unfold leftN at hj
    have old := f.zl j (by unfold leftN; omega) jlt
    unfold fld lw at old ⊢
    rw [same _ (by omega) (by omega) ?_,old]
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega
  · intro j hj jlt
    unfold rightN at hj
    have old := f.zr j (by unfold rightN; omega) jlt
    unfold fld lw at old ⊢
    rw [same _ (by omega) (by omega) ?_,old]
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega

theorem Front.choose (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr) :
    fld 32 s (d3.entry (2*i+st%2)) (st/2) = 0 ∧
    Queues s (d3.bucket i) m (st%2) (d3.entry (2*i+st%2))
      (if st%2 = 0 then L.es else R.es) (st/2) ∧
    Queues s (d3.bucket i) m (1-st%2) (d3.entry (2*i+(1-st%2)))
      (if st%2 = 0 then R.es else L.es)
      (if st%2 = 0 then min (st/2) nr else min (st/2+1) nl) := by
  rcases Nat.mod_two_eq_zero_or_one st with h|h
  · simp only [h,ite_true,Nat.add_zero,Nat.sub_zero] at he ⊢
    exact ⟨f.zl _ (by unfold leftN; omega) he,by rw [← show leftN st nl = st/2 by unfold leftN; omega]; exact f.left,f.right⟩
  · simp only [h,one_ne_zero,ite_false,Nat.sub_self,Nat.add_zero] at he ⊢
    exact ⟨f.zr _ (by unfold rightN; omega) he,by rw [← show rightN st nr = st/2 by unfold rightN; omega]; exact f.right,
      by rw [← show leftN st nl = min (st/2+1) nl by unfold leftN; omega]; exact f.left⟩

theorem Front.after_read (he : st/2 < if st%2 = 0 then nl else nr)
    (own : Queues t (d3.bucket i) m (st%2) (d3.entry (2*i+st%2))
      (if st%2 = 0 then L.es else R.es) (st/2+1))
    (opp : Queues t (d3.bucket i) m (1-st%2) (d3.entry (2*i+(1-st%2)))
      (if st%2 = 0 then R.es else L.es)
      (if st%2 = 0 then min (st/2) nr else min (st/2+1) nl))
    (zl : clearFrom t (d3.entry (2*i)) (leftN (st+1) nl) nl)
    (zr : clearFrom t (d3.entry (2*i+1)) (rightN (st+1) nr) nr) :
    Front i m L R nl nr t (st+1) := by
  refine ⟨?_,?_,zl,zr⟩
  · unfold leftN
    rcases Nat.mod_two_eq_zero_or_one st with h|h
    · simp [h] at own he
      rw [show min ((st+1+1)/2) nl = st/2+1 by omega]; exact own
    · simp [h] at opp
      rw [show (st+1+1)/2 = st/2+1 by omega]; exact opp
  · unfold rightN
    rcases Nat.mod_two_eq_zero_or_one st with h|h
    · simp [h] at opp
      rw [show (st+1)/2 = st/2 by omega]; exact opp
    · simp [h] at he own
      rw [show min ((st+1)/2) nr = st/2+1 by omega]; exact own

theorem node_at {tr : Tr} (wf : Wf tr L) (lt : j < L.es.length) :
    InMerkle (L.es.getD j default).v := by
  cases tr <;> cases L
  · exact wf.2 _ (getD_mem lt)
  · exact wf.elim
  · exact wf.elim
  · exact (wf.1 _ (getD_mem lt)).1

theorem next_input (il : 2 ≤ i) (hi : i < 412) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (he : st/2 < if st%2 = 0 then nl else nr) :
    let eb := d3.entry (2*i+st%2)
    let v := ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v
    (extractWord32 (s.getMem (W (stateAddr (2*i+st%2)+8))) 0).toNat = eb ∧
      eb%8 = 0 ∧ eb+24*(st/2+1) ≤ MEMORY_BYTES ∧ Val s (eb+24*(st/2)) v ∧ InMerkle v := by
  rcases Nat.mod_two_eq_zero_or_one st with h|h
  · simp only [h,ite_true,Nat.add_zero] at he ⊢
    obtain ⟨al,_,room,val⟩ := a.read (by omega) (by omega) (he.trans_le ls)
    exact ⟨a.ptr,al,by omega,val,node_at wl (he.trans_le ls)⟩
  · simp only [h,one_ne_zero,ite_false] at he ⊢
    obtain ⟨al,_,room,val⟩ := b.read (by omega) (by omega) (he.trans_le rs)
    exact ⟨b.ptr,al,by omega,val,node_at wr (he.trans_le rs)⟩

def advanceRegs := [Reg.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x26,.x28,.x29]

structure Next (pc : Word) (i m : Nat) (L R : PSt) (nl nr st : Nat)
    (s t : MachineState) : Prop where
  exit : t.pc = pc+432
  regs : RegsPreserved advanceRegs s t
  idx : t.getReg .x26 = W (st+1)
  edit : Edited s t i m L R nl nr
  front : Front i m L R nl nr t (st+1)
  cursor : Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st)

theorem read_next (hc : CodeAt im (pc+480) advanceCode) (hp : u.pc = pc+512)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (idx : u.getReg .x15 = W (st/2))
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t n c, Steps im u n c t ∧ n ≤ c ∧ c ≤ 56 ∧ Next pc i m L R nl nr st s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hm,hu,_⟩ := v.2 i (by omega) hi
  change d3.bucket i%8 = 0 at ba
  change 0 < d3.modulus i at hm
  change d3.modulus i ≤ 2^20 at hu
  rw [md] at hm hu
  have ⟨bd,hiB⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at hiB
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have hlo (side : Nat) (hs : side < 2) : 0x700000 ≤ d3.entry (2*i+side) :=
    (v.1 _ (by omega) (by change 2*i+side < 824; omega)).2.1
  obtain ⟨ptr,al,room,val,hv⟩ := next_input il hi a b wl wr ls rs he
  have ptr' := ptr
  rw [← mu] at ptr'
  have val' := val
  unfold Val at val'
  rw [← mu,← mu] at val'
  obtain ⟨w,load,pw,base,index,low,high,gw,mw⟩ := load_next hc hp hi (by omega : st%2 < 2)
    ((gu _ (by decide)).trans ctx.id) ((gu _ (by decide)).trans ctx.base) par idx ptr' al room val'
  have mem (z : Word) := (mw z).trans (mu z)
  have row' : Packed.RowAt w (stateAddr i) m (d3.bucket i) :=
    ⟨row.align,row.bound,by rw [mem,row.modulus],by rw [mem,row.buckets],by rw [mem,row.radix]⟩
  obtain ⟨zero,own,opp⟩ := f.choose he
  have zero' : fld 32 w (d3.entry (2*i+st%2)) (st/2) = 0 := by
    unfold fld lw at zero ⊢; rw [mem,zero]
  have bounds :
      d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.bucket i ∧
      d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.bucket i ∧
      (d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.entry (2*i+(1-st%2)) ∨
       d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.entry (2*i+st%2)) := by
    have := b.high
    rcases Nat.mod_two_eq_zero_or_one st with h|h <;> simp [h] at he ⊢ <;> omega
  have link : CodeAt im (pc+560) readPublishCode := by
    have z := CodeAt.sub hc 20 32 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  have sm : st/2 < 65535 := by split at he <;> omega
  obtain ⟨z,k,hk,run,pz,gz,mz,q1,q2,side,count,data,chain⟩ :=
    read_publish_data link w pw _ m _ _ _ hm hu ba (by unfold MEMORY_BYTES; omega)
      al (hlo _ (by omega : st%2 < 2)) (hlo _ (by omega : 1-st%2 < 2)) row'
      ((gw _ (by decide)).trans ((gu _ (by decide)).trans ctx.row)) L.es R.es st nl nr ls rs he
      ((gw _ (by decide)).trans par) base index sm zero' bounds.1 bounds.2.1 bounds.2.2
      (own.same mem) (opp.same mem) (Or.inl hv) low high
  have cq : Cursor d3 z i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) :=
    pending_cursor ⟨side.trans (by omega),chain⟩
  obtain ⟨t,jump,pt,gt,mt⟩ := back hc (Or.inl (by rw [pz,BitVec.add_assoc]; rfl))
  have patch := (payload_of_mem (s := s) (t := w) (fun _ _ _ => mem _)).trans data
  have patch' := patch.trans (payload_of_mem (t := t) (fun _ _ _ => mt _))
  have cnt : countAt t (stateAddr i) = countAt s (stateAddr i) := by
    unfold countAt; rw [mt,count,mem]
  let p := Packed.slot (d3.bucket i) (((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat % m) (st%2)
  have slot : d3.bucket i ≤ p-p%8 ∧ p-p%8+8 ≤ d3.bucket i+8*m := by
    have := Nat.mod_lt ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat hm
    change d3.bucket i%8 = 0 at ba
    unfold p Packed.slot; omega
  have ⟨edit,zl,zr⟩ := published hi il a b sep ls rs bd slot he f
    (fun x hx => (mt x).trans ((mz x hx).trans (mem x))) cnt patch'
  have reg : RegsPreserved advanceRegs s z :=
    (gu.trans (c := advanceRegs) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  refine ⟨t,_,_,(load.trans run).trans jump,by omega,by omega,
    pt,reg.trans gt (by decide) (by decide),?_,edit,
    Front.after_read he (q1.same mt) (q2.same mt) zl zr,cq.same mt⟩
  rw [gt _ (by decide),gz _ (by decide),gw _ (by decide),nxt]

theorem skip_next (hc : CodeAt im (pc+480) advanceCode) (hp : u.pc = pc+692)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (ctx : Context s i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (f : Front i m L R nl nr s st)
    (he : ¬st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (zero : u.getReg .x7 = 0)
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t, Steps im u 4 4 t ∧ Next pc i m L R nl nr st s t := by
  have link : CodeAt im (pc+692) stateCode := by
    have z := CodeAt.sub hc 53 3 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  obtain ⟨v,run,pv,head,side,count,gv,mv⟩ :=
    state_run link u hp (stateAddr i) (st%2) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by omega) ((gu _ (by decide)).trans ctx.row) par
      (by rw [zero]; decide)
  obtain ⟨t,jump,pt,gt,mt⟩ := back hc (Or.inr (by rw [pv,BitVec.add_assoc]; rfl))
  have valid : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (valid.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (valid.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have same (z : Word) (hz : 0x700000 ≤ z.toNat) : t.getMem z = s.getMem z :=
    (mt z).trans ((mv z (by simp [stateAddr]; omega)).trans (mu z))
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) : Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    exact same _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have edit : Edited s t i m L R nl nr :=
    ⟨fun z hz => (mt z).trans ((mv z (by
        simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
        exact hz.1)).trans (mu z)),
     by unfold countAt; rw [mt,count,mu],pay lo a.high,pay lo' b.high⟩
  have ff := f.move il hi md (by have := a.high; omega) (by have := b.high; omega)
    (t := t) (fun z hz _ => same z (by omega))
  have lens : leftN (st+1) nl = leftN st nl ∧ rightN (st+1) nr = rightN st nr := by
    unfold leftN rightN; split at he <;> omega
  have next : Front i m L R nl nr t (st+1) := by
    exact ⟨lens.1.symm ▸ ff.left,lens.2.symm ▸ ff.right,lens.1.symm ▸ ff.zl,lens.2.symm ▸ ff.zr⟩
  have reg : RegsPreserved advanceRegs s t :=
    (gu.trans (c := advanceRegs) gv (by decide) (by decide)).trans gt (by decide) (by decide)
  refine ⟨t,run.trans jump,pt,reg,(gt _ (by decide)).trans ((gv _ (by decide)).trans nxt),edit,next,?_⟩
  rw [newP_skip he]
  exact pending_cursor ⟨by rw [mt,side],[],by rw [mt,head,zero]; rfl,trivial,rfl⟩

theorem next_run (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+480)
    (il : 2 ≤ i) (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (num : s.getReg .x26 = W st) (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (lt : st < nl+nr) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ 64 ∧ Next pc i m L R nl nr st s t := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨u,n,bill,run,pu,par,idx,nxt,zero,gu,mu⟩ := choose hc hp num left right small lt
  by_cases he : st/2 < if st%2 = 0 then nl else nr
  · rw [if_pos he] at pu
    obtain ⟨t,j,c,r,hj,hc',done⟩ :=
      read_next hc pu il hi md rows.2.2.2.2.1 ctx a b sep wl wr ls rs small f he par idx nxt gu mu
    exact ⟨t,_,_,run.trans r,by omega,by omega,done⟩
  · rw [if_neg he] at pu
    obtain ⟨t,r,done⟩ := skip_next hc pu il hi md ctx a b ls rs f he par zero nxt gu mu
    exact ⟨t,_,_,run.trans r,le_rfl,by omega,done⟩

variable {start : Nat}

def moreArea (i m cap start nl nr : Nat) :=
  (0x1000,0x1060) :: (d3.entry i+24*start,d3.entry i+24*cap) :: linksArea i m nl nr

def moreRegs : List Reg := [.x1,.x9,.x18,.x22,.x23,.x27] ++ clob ++ advanceRegs

structure Progress (orig : MachineState) (i m cap start : Nat) (L R : PSt)
    (nl nr : Nat) (s : MachineState) (st : Nat) : Prop where
  left : s.getReg .x3 = W nl
  right : s.getReg .x4 = W nr
  front : Front i m L R nl nr s st
  mem : MemEqOutside (moreArea i m cap start nl nr) orig s
  regs : RegsPreserved moreRegs orig s
  ldata : Payload orig s (d3.entry (2*i)) L.es.length
  rdata : Payload orig s (d3.entry (2*i+1)) R.es.length
  fresh : clearFrom s (d3.entry i) start (countAt s (stateAddr i))

theorem progress_start (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (cnt : countAt s (stateAddr i) = start)
    (g : RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t)
    (mem : MemEqOutside [(0x1008,0x1010)] s t) :
    Progress s i m cap start L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) :
      Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  refine ⟨(g _ (by decide)).trans left,(g _ (by decide)).trans right,
    f.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    fun r hr => g r (fun h => hr ((by decide : [Reg.x9,.x18,.x22,.x23,.x27] ⊆ moreRegs) h)),
    pay lo a.high,pay lo' b.high,?_⟩
  · intro p pl _
    apply mem; simp; omega
  · intro p out
    have := out _ (List.mem_cons_self ..)
    apply mem; simp at this ⊢; omega
  · have eq : countAt t (stateAddr i) = start := by
      unfold countAt
      rw [mem]; exact cnt
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp [stateAddr]; omega
    rw [eq]
    exact fun _ _ _ => by omega

theorem progress_stable (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (size : d3.capacity i = cap) (a : ChildAt orig (2*i) L) (b : ChildAt orig (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) :
    StableWrites (Progress orig i m cap start L R nl nr) i cap start := by
  intro s t j n st lower jn nc keep old new fresh g mem
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have before (k : Nat) (ki : i < k) (kh : k < 824) :
      d3.entry i+24*cap ≤ d3.entry k := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) v il ki kh
  have low := before (2*i) (by omega) (by omega)
  have pay {eb len : Nat} (el : d3.entry i+24*cap ≤ eb) (room : eb+24*len ≤ d3.bucket 1) :
      Payload s t eb len := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  refine ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,
    keep.front.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    keep.regs.trans g (by decide) (by decide),keep.ldata.trans (pay low a.high),
    keep.rdata.trans (pay (before _ (by omega) (by omega)) b.high),?_⟩
  · intro p pl _
    apply mem
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro p out
    refine (mem p ?_).trans (keep.mem p out)
    simp only [moreArea,linksArea,update,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · rw [new]
    have prev := keep.fresh
    rw [old] at prev
    have room := Plan.entry_room v il (by omega)
    rw [size,Setup.top_bounds.1] at room
    have saved : Eqr s t (d3.entry i) (d3.entry i+24*j) := by
      intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    intro y yl yh
    by_cases earlier : y < j
    · exact prev.move saved y yl earlier
    exact fresh y (by omega) yh

theorem advance (hc : CodeAt im (pc+480) advanceCode)
    (il : 2 ≤ i) (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) :
    Advance im pc (Progress orig i m cap start L R nl nr) ys i k x m cap l r L R nl nr := by
  intro s es st hp pref _ a b rows _ lt
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have keep := pref.keep
  obtain ⟨t,n,c,run,nc,bill,post⟩ := next_run hc hp il rows pref.ctx a b sep wl wr ls rs small
    keep.front pref.num keep.left keep.right lt
  have h := post.edit
  have frame := h.rows il hi
  have g := post.regs
  have valid : d3.Valid := Setup.plan_valid 3 0
  have bound (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*cap ≤ d3.entry j := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) valid il ij jh
  have low := bound (2*i) (by omega) (by omega)
  have low' := bound (2*i+1) (by omega) (by omega)
  have lo := pref.slab.lo
  have bd := (Plan.bucket_room valid (by omega) hi).1
  have room : d3.entry i+24*cap ≤ d3.bucket 1 := by
    rw [← size]; exact Plan.entry_room valid il (by omega)
  have tree : t.getMem 0x1008 = s.getMem 0x1008 := by
    apply h.mem
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  have ct : Context t i :=
    ⟨⟨(g _ (by decide)).trans pref.ctx.id,(g _ (by decide)).trans pref.ctx.row,
      (g _ (by decide)).trans pref.ctx.base⟩,(g _ (by decide)).trans pref.ctx.buf,
      (g _ (by decide)).trans pref.ctx.radix,tree.trans pref.ctx.tree,
      (g _ (by decide)).trans (pref.ctx.kind.trans (frame.row i (by change i < 824; omega)
        40 (by decide) (by decide)).symm)⟩
  have slab := pref.slab
  have ih : i < 824 := by omega
  have atF : Slab t i (d3.entry i) cap false es := by
    refine ⟨slab.high,slab.align,slab.lo,slab.room,slab.small,slab.len,h.count.trans slab.count,
      ?_,?_,slab.data.move ?_⟩
    · have eq := frame.row i ih 0 (by decide) (by decide)
      rw [Nat.add_zero] at eq
      rw [W,eq]; exact slab.limit
    · rw [W,frame.row i ih 8 (by decide) (by decide)]; exact slab.ptr
    · intro z zl zh
      have := slab.len
      rw [List.length_mapIdx] at zh
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
      simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  refine ⟨t,n,c,run,nc,by omega,post.exit,ct,atF,post.cursor,post.idx,(g _ (by decide)).trans pref.total,
    ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,post.front,?_,
      keep.regs.trans g (by decide) (by decide),keep.ldata.trans h.left,keep.rdata.trans h.right,?_⟩,
    a.edit (by omega) frame h.left,b.edit (by omega) frame h.right,frame.rows rows⟩
  · intro z hz
    exact (h.mem z (fun p hp => hz p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))).trans
      (keep.mem z hz)
  · rw [h.count]
    apply keep.fresh.move
    rw [slab.count]
    intro z zl zh
    have := slab.len
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def completionCode := code ++ [0x0ec0006f#32,0xff5d7ee3#32] ++ advanceCode

theorem completion_length : completionCode.length = 177 := rfl

theorem completion_link (hc : CodeAt im pc completionCode) :
    CodeAt im pc code ∧ CodeAt im (pc+476) [0xff5d7ee3#32] ∧ CodeAt im (pc+480) advanceCode :=
  ⟨by rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 118 (by decide),
   CodeAt.sub hc 119 1 (by decide),CodeAt.sub hc 120 57 (by decide)⟩

theorem completion_exit (hc : CodeAt im pc completionCode) (hp : s.pc = pc+472) :
    Steps im s 1 1 (s.setPC (pc+708)) := by
  have link : CodeAt im (pc+472) [0x0ec0006f#32] := CodeAt.sub hc 118 1 (by decide)
  have read : ShrincsGolf.Riscv.fetch im s = some (.base (.JAL .x0 236#21)) :=
    (CodeAt.fetch_at link 0 _ rfl s (by simpa using hp)).trans rfl
  have go : ordinaryStep s (.base (.JAL .x0 236#21)) = some (s.setPC (pc+708)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp,BitVec.add_assoc]
    rfl
  exact Steps.step read go (Steps.refl _)

theorem complete_join (hc : CodeAt im pc completionCode)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+16)
      fun t F _ calls => t.pc = pc+708 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix (Progress s i m cap es.length L R nl nr) i cap nl nr t F step := by
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨body,link,ext⟩ := completion_link hc
  have run := more_run_writes body link il loc ls rs small (start := es.length)
    (aux := Progress s i m cap es.length L R nl nr)
    (progress_stable il hi md size a b ls rs) le_rfl (advance ext il sep wl wr ls rs small)
    hp id cur index total (fun _ => progress_start il hi md a b ls rs left right f slab.count) a b rows slab mi le
  rw [← bind_pure (moreP _ _ _ _ _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t F c calls price ⟨pt,len,step,ct,atF,inv,num,sum,keep⟩
  have g : RegsPreserved moreRegs s (t.setPC (pc+708)) := fun j hj => keep.regs j hj
  refine (Amt.steps (k1 := 1) (K := 0) (completion_exit hc pt) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨rfl,len,step,?_,atF.move (fun _ _ _ => rfl),inv,num,sum,?_⟩
  · exact ⟨⟨ct.id,ct.row,ct.base⟩,ct.buf,ct.radix,ct.tree,ct.kind⟩
  · have front := keep.front
    exact ⟨keep.left,keep.right,⟨front.left.same (fun _ => rfl),front.right.same (fun _ => rfl),
      fun j h l => front.zl j h l,fun j h l => front.zr j h l⟩,fun z hz => keep.mem z hz,
      g,fun j h => keep.ldata j h,fun j h => keep.rdata j h,fun j lo hi => keep.fresh j lo hi⟩

theorem complete_tip (hc : CodeAt im pc completionCode) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (13+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+708 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have run := tip_run (completion_link hc).1 hp loc id hd rows ev rest
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t a c calls price ⟨len,pt,sp,idx,desc,done,zt,mem⟩
  refine (Amt.steps (k1 := 1) (K := 0) (completion_exit hc pt) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  have frame : RowFrame d3.top t (t.setPC (pc+708)) := ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨F,eq,size,slab,hi,limit,il,room,data⟩ := done
  exact ⟨len,rfl,sp,idx,frame.descriptors desc,⟨F,eq,size,slab.move (fun _ _ _ => rfl),hi,limit,il,
    room,⟨data.ptr,data.high,fun j h => data.data j h,by simp⟩⟩,zt.move (fun _ _ _ => rfl),fun p h => mem p h⟩

theorem slab_next (il : 2 ≤ i) (ih : i+1 < 824) :
    d3.entry (i+1) = d3.entry i + (if i < 412 then 48 else 24)*d3.capacity i := by
  have hc := (Setup.checked 3 (by decide)).1
  let g := Setup.seek i (Setup.bands 3)
  obtain ⟨hg,a,z,next⟩ := Setup.locate hc (by omega : 1 ≤ i) (by change i < 824; omega)
  change Setup.Good 3 g at hg
  change g.lo ≤ i at a
  change i < g.hi at z
  have eq := (hg.same (by decide) a z).1
  have inc : g.e 3 (i+1) = g.e 3 i + Setup.es 3 g.lo := by
    unfold Setup.Band.e
    rw [show i+1-g.lo = i-g.lo+1 by omega,Nat.succ_mul,Nat.add_assoc]
  obtain ⟨pos,_,_,⟨_,root,tip,_⟩,_⟩ := hg
  change 412 ≤ g.hi-1 → 412 ≤ g.lo at tip
  have nr : g.lo ≠ 1 := by omega
  change (Setup.seek (i+1) (Setup.bands 3)).e 3 (i+1) =
    g.e 3 i + (if i < 412 then 48 else 24)*Setup.cap 3 i
  rw [(next ih).1,inc,eq,Setup.es,if_neg nr]
  change _ + (if 412 ≤ g.lo then 24 else 48)*_ = _
  split_ifs <;> first | rfl | omega

theorem child_separation (il : 2 ≤ i) (hi : i < 412)
    (room : L.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i)) :
    d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1) := by
  rw [slab_next (by omega) (by omega)]
  split_ifs at room ⊢ <;> omega

theorem extend_queues {b side : Nat} {xs : List PEnt} (prefixList : es <+: xs)
    (q : Queues s b m side eb es es.length) : Queues s b m side eb xs es.length := by
  obtain ⟨tail,rfl⟩ := prefixList
  intro x hx
  have h : inResidue m (es++tail) (List.range es.length) x =
      inResidue m es (List.range es.length) x := by
    apply List.filter_congr
    intro j hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hj)]
  rw [h]; exact q x hx

theorem front_of_children {A B : PSt} (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (lpre : A.es <+: L.es) (rpre : B.es <+: R.es)
    (ll : A.es.length ≤ nl) (rl : B.es.length ≤ nr)
    (zl : clearFrom s (d3.entry (2*i)) A.es.length nl)
    (zr : clearFrom s (d3.entry (2*i+1)) B.es.length nr) :
    Front i m L R nl nr s st := by
  have a : leftN st nl = A.es.length := by unfold leftN; omega
  have b : rightN st nr = B.es.length := by unfold rightN; omega
  exact ⟨a.symm ▸ extend_queues lpre queues.1,b.symm ▸ extend_queues rpre queues.2,
    a.symm ▸ zl,b.symm ▸ zr⟩

theorem Progress.inputs (h : Progress orig i m cap start L R nl nr t st) (il : 2 ≤ i) (hi : i < 412) :
    RowFrame d3.top orig t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have l1 : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have l2 : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have bd := (Plan.bucket_room v (by omega) hi).1
  rw [Setup.top_bounds.1] at bd
  constructor
  · intro j hj off ho side
    change j < 824 at hj
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    omega
  · intro z zl zh
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    omega

theorem Progress.saved (h : Progress orig i m cap start L R nl nr t st) (il : 2 ≤ i) (hi : i < 412)
    (le : start ≤ d3.capacity i) :
    Eqr orig t (d3.entry i) (d3.entry i+24*start) := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have before (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before (d := d3.top) v il ij jh
  have l1 := before (2*i) (by omega) (by omega)
  have l2 := before (2*i+1) (by omega) (by omega)
  have bd := (Plan.bucket_room v (by omega) hi).1
  have room := Plan.entry_room v il (by omega)
  have := Setup.top_bounds.1
  intro z zl zh
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

def useArea (d : FreshPlan) (n : Nat) :=
  [(0x1000,0x1008),(0x1010,0x1060),(d.P+24*d.F.length,d.P+24*n),(d.dst,d.destEnd)]

structure Growing (d : FreshPlan) (orig s : MachineState) (es : List PEnt) : Prop where
  prefixList : d.F <+: es
  len : es.length ≤ d.F.length+d.limit
  count : s.getReg .x20 = W es.length
  next : s.getReg .x21 = W (d.P+24*es.length)
  data : Marked s d.P (es.mapIdx (record false))
  regs : RegsPreserved FreshPlan.changed orig s
  mem : MemEqOutside (useArea d es.length) orig s

section Scan
variable {d : FreshPlan} {fresh entry ret : Word}
open FreshPlan

theorem Growing.frame {rs : List Reg} (h : Growing d orig s es)
    (sub : rs ⊆ changed) (keep : Reg.x20 ∉ rs ∧ Reg.x21 ∉ rs)
    (g : RegsPreserved rs s t) (m : MemEqOutside [(d.dst,d.destEnd)] s t)
    (hd : d.Valid) : Growing d orig t es := by
  have len := h.len
  have sep := hd.output.2.2
  have bound := hd.parent.2.2
  unfold stop at sep bound
  refine ⟨h.prefixList,len,(g _ keep.1).trans h.count,(g _ keep.2).trans h.next,
    h.data.move ?_,h.regs.trans g (fun _ x => x) sub,?_⟩
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    apply m
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bound; omega)]
    simp only [List.mem_singleton,forall_eq]
    omega
  · intro p out
    exact (m p (fun j hj => out j (by simp only [List.mem_singleton] at hj; simp [useArea,hj]))).trans
      (h.mem p out)

theorem Growing.read (h : Growing d orig s es)
    {b e : Nat} (free : d.free b e) (j : Nat) (lo : b ≤ j) (hi : j < e) :
    s.getMem (BitVec.ofNat 64 j) = orig.getMem (BitVec.ofNat 64 j) := by
  have len := h.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨_,_,_,_⟩ := free
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [useArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold stop at *
  omega

theorem Growing.source (h : Growing d orig s es) (hd : d.Valid)
    (a : d.Source orig fresh) : d.Source s fresh := by
  have ll := hd.left.2.2
  have rr := hd.right.2.2
  have head : d.free (stateAddr d.node+16) (stateAddr d.node+24) := by
    have := hd.hn
    have := hd.parent.2.1
    have := hd.output.1
    unfold free stateAddr
    have hm : MEMORY_BYTES = 2^24 := rfl
    omega
  refine ⟨⟨(h.regs _ (by decide)).trans a.here.id,(h.regs _ (by decide)).trans a.here.row,
    (h.regs _ (by decide)).trans a.here.base⟩,?_,(h.read head _ le_rfl (by omega)).trans a.hdr,
    (h.regs _ (by decide)).trans a.base,(h.regs _ (by decide)).trans a.mod,
    ⟨(h.read ll _ le_rfl (by omega)).trans a.vl.1,(h.read ll _ (by omega) (by omega)).trans a.vl.2.1,a.vl.2.2⟩,
    ?_,(h.regs _ (by decide)).trans a.table,by rw [h.regs _ (by decide),a.branch],?_⟩
  · rw [h.mem,a.tree]
    have := hd.parent.2.1
    have := hd.output.1
    simp only [useArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < 4096 ∨ 4104 ≤ 4104) ∧ (4104 < 4112 ∨ 4192 ≤ 4104) ∧
      (4104 < d.P+24*d.F.length ∨ _ ≤ 4104) ∧ (4104 < d.dst ∨ _ ≤ 4104)
    omega
  · intro y hy
    exact ⟨(h.read rr _ (by omega) (by omega)).trans (a.vr y hy).1,
      (h.read rr _ (by omega) (by omega)).trans (a.vr y hy).2.1,(a.vr y hy).2.2⟩
  · intro y hy
    exact (h.read hd.markTable _ (by omega) (by omega)).trans (a.words y hy)

theorem fresh_pair_counted
    (hc : CodeAt im fresh batchFreshCode) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) :
    ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
      (∀ z ∈ Y, z < d.r.es.length) → out.length+q ≤ d.limit → es.length ≤ d.F.length+out.length →
      y < d.r.es.length → 0 < q → mark d.F d.x y = 0 → s.pc = fresh → s.getReg .x1 = ret →
      BatchUseAt entry d.dst d.R d.x q out (y::Y) s → Growing d orig s es →
      Amt im s (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F [(d.x,y)] es out) 54 fun t z _ calls =>
        calls ≤ 1 ∧ t.pc = ret ∧ Growing d orig t z.1 ∧ BatchUseAt entry d.dst d.R d.x q out (y::Y) t ∧
          ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = W j := by
  intro s y q Y out es valid within' len hy nz zero hp retAddr cur h
  have hm : MEMORY_BYTES = 2^24 := rfl
  have a := h.source hd src
  have parent := hd.parent
  have endP := parent.2.2
  have endR := hd.right.2.2.2.1
  have side := hd.right.2.2.2.2.1
  have bound := hd.output
  have start := parent.2.1
  have limit := hd.hy
  unfold FreshPlan.stop at endP side
  have enough : es.length+1 ≤ d.F.length+d.limit := by omega
  have pc' : fresh-220+220 = fresh := by simp
  have blocks := fresh_blocks (pc := fresh-220) (im := im) (by rwa [pc'])
  have z := fresh_run (ends := ends) blocks s (hp.trans pc'.symm) hd.hn hd.ne a.here a.tree hd.ht
    a.hdr a.base cur.slab cur.left cur.right h.next a.mod hd.left.1 hd.left.2.1 hd.left.2.2.2.1
    hd.right.1 hd.right.2.1 (by omega) parent.1 (by omega) a.vl (a.vr y hy) hd.hx (by omega)
  rw [useP_cons,if_pos zero]
  refine Amt.bind z le_rfl ?_
  rintro t e cost calls _ ⟨one,pt,g,m,ent,high,t6,t20,t21⟩
  have read (j : Nat) (lo : 0x1060 ≤ j) (hi : j < MEMORY_BYTES)
      (sep : j < d.P+24*es.length ∨ d.P+24*(es.length+1) ≤ j) :
      t.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) := by
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [freshRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have pay : Payload s t d.P es.length := by
    intro i hi
    have eq := read (d.P+24*i+16) (by omega) (by omega) (by omega)
    exact ⟨read _ (by omega) (by omega) (by omega),read _ (by omega) (by omega) (by omega),
      by unfold lw; rw [eq],by unfold fld lw; rw [eq]; exact id⟩
  simp only [useP]
  have pre := h.prefixList
  have lower := pre.length_le
  refine Amt.pure ⟨by omega,by rw [pt,retAddr,even],⟨pre.trans (List.prefix_append _ _),
    by simpa using enough,?_,?_,h.data.extend pay ent high,
    h.regs.trans g (fun _ x => x) (by decide),?_⟩,⟨?_,(g _ (by decide)).trans cur.left,
    (g _ (by decide)).trans cur.right,(g _ (by decide)).trans cur.slab,
    (g _ (by decide)).trans cur.count,(g _ (by decide)).trans cur.cursor,?_,?_⟩,
    es.length,rfl,t6.trans h.count⟩
  · rw [t20,h.count,W,List.length_append,← bv_ofNat_add]; rfl
  · simp only [t21,h.next,W,List.length_append,List.length_singleton]
    rw [show d.P+24*(es.length+1) = d.P+24*es.length+24 by omega,← bv_ofNat_add (d.P+24*es.length) 24]; rfl
  · intro j hj
    rw [m,h.mem]
    all_goals
      simp only [useArea,freshRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,List.length_append,List.length_singleton] at hj ⊢
      omega
  · rw [g _ (by decide),cur.target]
  · have := hd.right.2.1
    exact Chain.frameZ (n := d.r.es.length) (fun j hj => read _ (by omega) (by omega) (by omega))
      _ (List.forall_mem_cons.mpr ⟨hy,valid⟩) cur.chain
  · intro i hi
    unfold FreshPlan.destEnd FreshPlan.stop at bound
    exact (read _ (by omega) (by omega) (by omega)).trans (cur.array i hi)

theorem fresh_pair
    (hc : CodeAt im fresh batchFreshCode) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) :
    BatchUseFreshBounded im entry fresh ret d.dst d.R d.x d.limit 54
      (htCtx 3 0 ends) d.k d.i d.l d.r d.F (Growing d orig) := by
  intro s y q Y out es valid room len hy nz zero hp ra cur h
  exact (fresh_pair_counted (entry := entry) hc even hd src ends s y q Y out es valid room len hy nz
    zero hp ra cur h).mono le_rfl (fun _ _ _ _ _ p => p.2)

theorem reuse_pair_counted (markCode : CodeAt im entry batchUseMarkCode)
    (hc : CodeAt im fresh batchFreshCode) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) (ma : d.marks%8 = 0) :
    BatchUsePairWithin true im entry ret d.dst d.R d.x d.limit d.F.length 61
      (htCtx 3 0 ends) d.k d.i d.l d.r d.F (Growing d orig) := by
  have bound := hd.parent.2.2
  unfold stop MEMORY_BYTES at bound
  intro s y q Y out es valid room len hy nz hp ra cur h
  refine batchUseMarkWith true markCode (K := 54) (fresh := fresh) _ _ _ _ _ _ (Growing d orig)
    ?_ ?_ ma hd.markTable.2.1 (by omega) even s y q Y out es hy hp ra cur h
    (fun t => fresh_pair_counted hc even hd src ends t y q Y out es valid room len hy nz)
  · exact fun _ _ _ g m h => h.frame (by decide) (by decide) g (fun p _ => m p) hd
  · intro s es h
    have a := h.source hd src
    exact ⟨a.table,a.branch,a.words⟩

theorem reuse_pair (markCode : CodeAt im entry batchUseMarkCode)
    (hc : CodeAt im fresh batchFreshCode) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) (ma : d.marks%8 = 0) :
    BatchUsePairBounded im entry ret d.dst d.R d.x d.limit 61
      (htCtx 3 0 ends) d.k d.i d.l d.r d.F (Growing d orig) := by
  intro s y q Y out es valid room len hy nz hp ra cur h
  exact (reuse_pair_counted markCode hc even hd src ends ma s y q Y out es valid room len hy nz
    hp ra cur h).mono le_rfl (fun _ _ _ _ _ p => p.2)

theorem use_size (c : Ctx) (k x : Nat) (l r : PSt) (F : List PEnt)
    (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat)
    (size : es.length ≤ F.length+out.length) :
    PathInv (fun z : List PEnt × List Nat => z.1.length ≤ F.length+z.2.length)
      (useP c k x l r F ps es out) := by
  induction ps generalizing es out with
  | nil => exact size
  | cons p ps ih =>
    rw [useP]
    split
    · exact ih _ _ (by simp; omega)
    · exact PathInv.bind (Top.path_triv _) fun v _ => ih _ _ (by simp; omega)

theorem scan_run_counted (hc : CodeAt im pc batchLookupUseCode)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (even : (pc+72) &&& ~~~1#64 = pc+72)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (row : Packed.RowAt s (stateAddr d.node) m b)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m d.R d.r R)
    (hv : InMerkle (d.l.at' d.x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (d.l.at' d.x))
    (hi : s.getReg .x14 = nodeLo1 (d.l.at' d.x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (27+(74*min q Y.length+2)) fun t z _ calls => calls ≤ min q Y.length ∧
        t.pc = pc+112 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  have bound := hd.output.2.1
  have sep := hd.right.2.2.2.2.2
  unfold FreshPlan.destEnd at bound sep
  have run := batchLookupUseWithin true hc
    _ _ _ _ _ _ _ (reuse_pair_counted markCode joinCode even hd src ends ma)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g mem hd)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g (fun p _ => mem p) hd)
    hm hu ba be da hd.right.1 hd.right.2.2.2.1 R valid q out es s hp (by omega) room size
    (by omega) row src.here.row side buckets hv lo hi dstReg slab left quota target array parent
  exact (Wk.Amt.inv run (use_size _ _ _ _ _ _ _ _ _ size)).mono le_rfl
    fun _ _ _ _ _ ⟨⟨paid,pt,res⟩,le⟩ => ⟨paid,pt,le,res⟩

theorem scan_run (hc : CodeAt im pc batchLookupUseCode)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (even : (pc+72) &&& ~~~1#64 = pc+72)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (row : Packed.RowAt s (stateAddr d.node) m b)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m d.R d.r R)
    (hv : InMerkle (d.l.at' d.x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (d.l.at' d.x))
    (hi : s.getReg .x14 = nodeLo1 (d.l.at' d.x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (27+(74*min q Y.length+2)) fun t z _ _ =>
        t.pc = pc+112 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  exact (scan_run_counted hc markCode joinCode even hd src ends ma da hm hu ba be R valid q out es hp
    room size row side buckets hv lo hi dstReg slab left quota target array parent).mono le_rfl
      (fun _ _ _ _ _ p => p.2)

end Scan

def candidates (eb : Nat) := 0xa30000 + 8*(eb/16)

theorem candidates_before {b : Nat} (h : eb+24*n ≤ b) :
    candidates eb+8*n ≤ candidates b := by unfold candidates; omega

theorem candidates_space (lo : 0x700000 ≤ eb) (hi : eb+24*n ≤ 0x98ec00) :
    candidates eb%8 = 0 ∧ 0xdb0000 ≤ candidates eb ∧ candidates eb+8*n ≤ 0xf00000 := by
  unfold candidates
  omega

/-- Yukon R-d: the 72 words after the signer's order subroutine (not run: the subroutine calls the
selector's `CODE_sort` at 0x3560, `sortSiteS`). -/
-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): the 10 pad words hold the books generator's piece `Lz.bP` (P, Hd and the head value; not run from here).
-- Yukon R-d header part (idea: iwantaname21, submission b2b61243; extended by Yukon): the signer's header block and 10 pad words after the order
def orderTail : List (BitVec 32) := ShrincsGolfCandidate.S2769.Machine.hlpHeader ++
  [0x001f1693#32, 0x00d636b3#32, 0x0016c693#32, 0x00df1f33#32, 0x01c69693#32, 0x40df8fb3#32, 0x41e606b3#32, 0x01069693#32, 0x01f686b3#32, 0x3c90106f#32]

theorem orderTail_length : orderTail.length = 72 := rfl

/-- Yukon R-d (idea: iwantaname21, submission b2b61243): the sorter reached by the signer's `jal x1,-2080`
at `p+52`. -/
def sortSiteS (p : Word) : Word := p + 52 + signExtend21 (2095072#21)

def orderCode : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32,
  0xfe0ff0ef#32] ++ batchUsableCode ++ [0x000d8067#32] ++ orderTail

theorem order_length : orderCode.length = 102 := rfl

shrincs_block orderLoad := symRun {} (orderCode.take 3) 0x1000#64 3
shrincs_block orderSetup := symRun {} ((orderCode.drop 3).take 10) 0x1000#64 10

theorem order_load (hc : CodeAt im pc orderCode) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc (orderCode.take 3) := by
    simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc orderLoad rfl link s hp (by
    simp only [Result.obligs,orderLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoad.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

def orderClob := [Reg.x1,.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24]

theorem candidate_index (addr : Word) (ptr : addr = W eb) (hi : eb < MEMORY_BYTES) :
    0xa30000#64 + ((addr >>> 4) <<< 3) = W (candidates eb) := by
  rw [ptr]
  apply BitVec.eq_of_toNat_eq
  unfold MEMORY_BYTES at hi
  simp [W,candidates,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem order_index (s : MachineState) (x : Word) :
    (orderSetup.res.st.toState s x).getReg .x23 =
      0xa30000#64 + ((s.getReg .x21 >>> 4) <<< 3) := by
  simp only [SymState.toState_getReg,orderSetup.res,RegFile.get,E.eval,BinOp.eval]

  exact BitVec.add_comm _ _

theorem order_setup (hc : CodeAt im pc orderCode) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteS pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetup rfl (CodeAt.sub hc 3 10 (by decide)) s hp trivial
  let v := orderSetup.res.st.toState s (orderSetup.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := 2095072) ((CodeAt.fetch_at hc 13 0xfe0ff0ef#32 rfl v pv).trans rfl)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 2095072 = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_return (hc : CodeAt im pc orderCode) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

structure Waiting (s : MachineState) (i cap : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  count : countAt s (stateAddr i) = es.length
  data : Marked s (d3.entry i) (es.mapIdx (record tip))
  space : d3.entry i+24*es.length ≤ d3.bucket 1
  room : es.length ≤ 2*cap
  list : ∃ J : List Nat, J.Nodup ∧ (∀ j ∈ J, j < es.length) ∧ J.length ≤ cap ∧
    U = loneP es J ∧ Arr s (candidates (d3.entry i)) J ∧
    s.getMem (W (stateAddr i+32)) = W (candidates (d3.entry i)+8*J.length)

theorem Waiting.payload {U : List Nat} {tip : Bool} (h : Waiting s i cap tip es U)
    (rows : Eqr s t (stateAddr i) (stateAddr i+40))
    (p : Payload s t (d3.entry i) es.length) (c : Eqr s t 0xdb0000 0xf00000)
    (il : 2 ≤ i) (hi : i < 824) : Waiting t i cap tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  obtain ⟨J,nd,ok,le,eq,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  have room := h.space
  rw [Setup.top_bounds.1] at room
  have a := candidates_space (n := J.length) lo (by omega)
  refine ⟨?_,?_,h.data.payload (by simpa using p),h.space,h.room,J,nd,ok,le,eq,?_,?_⟩
  · rw [W,rows _ (by omega) (by omega)]; exact h.ptr
  · unfold countAt; rw [rows _ (by omega) (by omega)]; exact h.count
  · intro j hj
    exact (c _ (by omega) (by omega)).trans (src j hj)
  · rw [W,rows _ (by omega) (by omega)]; exact last

def orderWrites (i n : Nat) := [(d3.entry i,d3.entry i+24*n),(0xf00000,0xf58000)]
def orderRegs := [Reg.x1,.x20,.x21,.x22,.x23,.x24,.x25] ++ leafClob

structure Ordered (s : MachineState) (i : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  data : EntsAt s (d3.entry i) (es.mapIdx (record tip))
  upper : ∀ j ∈ U, fld 48 s (d3.entry i) j = 0
  chain : Chain 32 s (d3.entry i) U
  distinct : U.Nodup
  valid : ∀ j ∈ U, j < es.length
  head : s.getReg .x24 = W (hd1 U)
  last : s.getReg .x20 = W (0xf52000+2*U.length)
  indices : ∀ j < U.length, (s.getHalfword (W (0xf52000+2*j))).toNat = U.reverse.getD j 0+1

theorem order_run (hc : CodeAt im pc orderCode) (sa : CodeAt im (sortSiteS pc) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_load hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setup hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort : CodeAt im (sortSiteS pc) CODE_sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_return hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

structure Completed (s : MachineState) (i : Nat) (old : PSt) (a : Top.Child) : Prop where
  pre : old.es <+: a.1.es
  lower : old.es.length ≤ a.2.1
  upper : a.2.1 ≤ a.1.es.length
  small : a.2.1 ≤ d3.capacity i
  fit : a.1.es.length ≤ (if i < 412 then 2 else 1)*d3.capacity i
  links : clearFrom s (d3.entry i) old.es.length a.2.1
  waiting : ∃ tip, Waiting s i (d3.capacity i) tip a.1.es a.2.2

section Children
variable {A B : PSt} {a b : Top.Child} {q : List (Nat × Nat)} {F : List PEnt}

theorem Completed.child (h : Completed s i A a) : ChildAt s i a.1 := by
  obtain ⟨tip,w⟩ := h.waiting
  exact ⟨w.ptr,w.space,tip,w.data.1⟩

theorem Completed.short (h : Completed s i A a) (il : 2 ≤ i) (hi : i < 824) :
    a.2.1 ≤ 65535 :=
  h.small.trans (((show d3.Valid from Setup.plan_valid 3 0).1 i il hi).2.2.2.1.le)

theorem Progress.waiting {start : Nat} (h : Progress orig i m cap start L R nl nr t st)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (size : d3.capacity i = cap)
    (la : ChildAt orig (2*i) L) (ra : ChildAt orig (2*i+1) R)
    (le : nl ≤ L.es.length) (re : nr ≤ R.es.length)
    {j : Nat} {C : PSt} {U : List Nat} (ij : i < j) (jh : j < 824)
    (pay : Payload orig t (d3.entry j) C.es.length)
    (w : ∃ tip, Waiting orig j (d3.capacity j) tip C.es U) :
    ∃ tip, Waiting t j (d3.capacity j) tip C.es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have l1 : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have l2 : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  obtain ⟨bl,bu⟩ := Plan.bucket_room v (by omega) hi
  have p := Plan.entry_room v il (by omega)
  have pl := la.high
  have pr := ra.high
  rw [md] at bu
  rw [size] at p
  have := Setup.top_bounds.1
  obtain ⟨tip,data⟩ := w
  refine ⟨tip,data.payload ?_ pay ?_ (by omega) jh⟩
  all_goals
    intro z zl zh
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by first | omega | unfold stateAddr at zh; omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at zl zh ⊢
    omega

structure Filled (s t : MachineState) (i m cap : Nat) (es F : List PEnt)
    (a b : Top.Child) : Prop where
  pre : es <+: F
  fresh : clearFrom t (d3.entry i) es.length F.length
  left : ∃ tip, Waiting t (2*i) (d3.capacity (2*i)) tip a.1.es a.2.2
  right : ∃ tip, Waiting t (2*i+1) (d3.capacity (2*i+1)) tip b.1.es b.2.2
  post : ∃ step, Prefix (Progress s i m cap es.length a.1 b.1 a.2.1 b.2.1)
    i cap a.2.1 b.2.1 t F step

theorem join_from_children (hc : CodeAt im pc completionCode)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
      (cap+a.2.1+b.2.1) es st q) (77*(cap-es.length)+167*(a.2.1+b.2.1-st)+16)
      fun t F _ calls => t.pc = pc+708 ∧ F.length = es.length+calls ∧ Filled s t i m cap es F a b := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have sum : st ≤ a.2.1+b.2.1 := by have := ca.lower; have := cb.lower; omega
  have front := front_of_children queues even ca.pre cb.pre ca.lower cb.lower ca.links cb.links
  have run := complete_join hc il loc ca.upper cb.upper
    ⟨ca.short (by omega) (by omega),cb.short (by omega) (by omega)⟩
    (child_separation il hi ca.fit) wl wr hp id cur index total left right front
    ca.child cb.child rows slab (mi.mono ca.lower cb.lower) sum
  refine (Wk.Amt.inv run (Wk.more_pre _ _ _ _ _ _ _ _ _ _ _ _)).mono le_rfl ?_
  rintro t F c calls price ⟨⟨pt,len,step,post⟩,pre⟩
  have z := post.keep.fresh
  rw [post.slab.count] at z
  exact ⟨pt,len,pre,z,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := a.1) (by omega) (by omega) post.keep.ldata ca.waiting,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := b.1) (by omega) (by omega) post.keep.rdata cb.waiting,step,post⟩

end Children

def tipIndices : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x000bb023#32,0x00100313#32,0x006bb423#32,0x00200313#32,0x006bb823#32,
  0x00300313#32,0x006bbc23#32,0x00400313#32,0x026bb023#32,0x028b8b13#32,0x0364b023#32]

shrincs_block tipRow := symRun {} (tipIndices.take 3) 0x1000#64 3
shrincs_block tipBase := symRun {} ((tipIndices.drop 3).take 5) 0x1000#64 5
shrincs_block tipStores := symRun {} ((tipIndices.drop 8).take 11) 0x1000#64 11

theorem tip_base (hc : CodeAt im pc tipIndices) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x23 = W (candidates eb) ∧ RegsPreserved [.x6,.x9,.x18,.x21,.x23] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (tipIndices.take 3) := by simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc tipRow rfl link s hp trivial
  let v := tipRow.res.st.toState s (tipRow.res.pc.eval s + (pc-4096#64))
  have pv : v.pc = pc+12 := bv_reloc_pc0 pc 12
  have gv : RegsPreserved [.x9,.x18] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  have step := symRun_reloc tipBase rfl (CodeAt.sub hc 3 5 (by decide)) v pv (by
    simp only [Result.obligs,tipBase.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipBase.res.st.toState v (tipBase.res.pc.eval v + (pc+12-4096#64))
  have gt : RegsPreserved [.x6,.x21,.x23] v t := SymState.regsPreserved rfl v _
  have addr : t.getReg .x21 = W eb := by
    simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
    rfl
  refine ⟨t,run.trans step,bv_reloc_off pc 12 4116 32 rfl,row,?_,
    gv.trans gt (by decide) (by decide),fun _ => rfl⟩
  refine Eq.trans ?_ (candidate_index _ addr bound)
  simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval]
  exact BitVec.add_comm _ _

def tipArea (i dst : Nat) := [(stateAddr i+32,stateAddr i+40),(dst,dst+40)]

theorem tip_stores (hc : CodeAt im pc tipIndices) (hp : s.pc = pc+32)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i)) {dst : Nat}
    (da : dst%8 = 0) (lo : 0xdb0000 ≤ dst) (bound : dst+40 ≤ 0xf00000)
    (base : s.getReg .x23 = W dst) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+76 ∧ RegsPreserved [.x6,.x22] s t ∧
      MemEqOutside (tipArea i dst) s t ∧ Arr t dst (List.range 5) ∧
      t.getMem (W (stateAddr i+32)) = W (dst+40) := by
  have run := symRun_reloc tipStores rfl (CodeAt.sub hc 8 11 (by decide)) s hp (by
    simp only [Result.obligs,tipStores.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,base,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipStores.res.st.toState s (tipStores.res.pc.eval s + (pc+32-4096#64))
  have mem (p : Word) : t.getMem p =
      if p = W (stateAddr i+32) then W (dst+40) else
      if p = W (dst+32) then 4 else if p = W (dst+24) then 3 else
      if p = W (dst+16) then 2 else if p = W (dst+8) then 1 else
      if p = W dst then 0 else s.getMem p := by
    simp only [t,SymState.toState_getMem,tipStores.res,memEval,Addr.eval,E.eval,BinOp.eval,
      row,base,W,BitVec.add_zero,bv_ofNat_add (stateAddr i) 32,bv_ofNat_add dst 32,
      bv_ofNat_add dst 24,bv_ofNat_add dst 16,bv_ofNat_add dst 8,bv_ofNat_add dst 40]
    rfl
  refine ⟨t,run,bv_reloc_off pc 32 4140 76 rfl,SymState.regsPreserved rfl s _,?_,?_,
    by rw [mem,if_pos rfl]⟩
  · intro p out
    simp only [tipArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out
    rw [mem]
    split_ifs <;> first | rfl | (subst p; unfold W at out; rw [bv_ofNat_toNat_of_lt
      (by first | omega | unfold stateAddr; omega)] at out; omega)
  · intro j hj
    rw [List.length_range] at hj
    rw [mem,List.getElem_range]
    simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,stateAddr]
    split_ifs <;> try simp only [show (4 : Word).toNat = 4 from rfl,show (3 : Word).toNat = 3 from rfl,
      show (2 : Word).toNat = 2 from rfl,show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl]
    all_goals omega

def childCode := completionCode ++ [0x19c00313#32,0x04646863#32] ++ tipIndices
theorem child_length : childCode.length = 198 := rfl
theorem child_completion (hc : CodeAt im pc childCode) : CodeAt im pc completionCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 177 (by decide)

shrincs_block whichChild := symRun {} [0x19c00313#32,0x04646863#32] 0x1000#64 2

theorem child_dispatch (hc : CodeAt im pc childCode) (hp : s.pc = pc+708)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+792 else pc+716) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc whichChild rfl (CodeAt.sub hc 177 2 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4180#64 else 4104#64) + (pc+708-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off pc 708 4180 792 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off pc 708 4104 716 rfl

def tipWrites (i old : Nat) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+40),
    (d3.entry i+24*old,d3.entry i+24*5),(candidates (d3.entry i),candidates (d3.entry i)+40)]

theorem tip_child (hc : CodeAt im pc childCode)
    (hp : s.pc = pc) (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (34+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+792 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ Completed t i (.tip es) a ∧
        Batch t (.tip cap) i a.1 ∧ MemEqOutside (tipWrites i es.length) s t := by
  have five : cap = 5 := loc.tip.1
  subst cap
  have run := Wk.Amt.inv (complete_tip (child_completion hc) hp loc id hd rows ev rest) (Wk.batch_pre _ _ _ _)
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u a c calls price ⟨⟨num,pu,sp,idx,desc,done,fresh,mu⟩,pre⟩
  obtain ⟨F,rfl,len,slab,ih,size,il,room,data⟩ := done
  have hi : i < 824 := ih
  have limit : d3.capacity i = 5 := size
  have bound := room
  rw [Setup.top_bounds.1,len] at bound
  obtain ⟨al,lo,last⟩ := candidates_space (n := 5) slab.lo bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  have indices : CodeAt im (pc+716) tipIndices := CodeAt.sub hc 179 19 (by decide)
  obtain ⟨w,go,pw,gw,mw⟩ := child_dispatch hc pu idx hi
  have large : 412 ≤ i := rows.1
  rw [if_neg (by omega)] at pw
  obtain ⟨v,a,pv,row,base,gv,mv⟩ := tip_base indices pw ((gw _ (by decide)).trans idx)
    hi (eb := d3.entry i) (by rw [mw]; exact slab.ptr) (by omega)
  obtain ⟨t,b,pt,gt,mt,arr,stop⟩ := tip_stores indices pv hi row al lo last base
  have mem : MemEqOutside (tipArea i (candidates (d3.entry i))) u t :=
    fun p h => (mt p h).trans ((mv p).trans (mw p))
  have frame : RowFrame d3.top u t := by
    constructor
    · intro j jh o oh side
      change j < 824 at jh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    · intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  have lo' := slab.lo
  have same : Eqr u t (d3.entry i) (d3.entry i+24*5) := by
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have marked := slab.data.move (t := t) (by rwa [List.length_mapIdx,len])
  have ptr : (extractWord32 (t.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i :=
    ((frame.descriptors desc).2 _ (by omega) ih).2
  have cnt : countAt t (stateAddr i) = F.length := by
    unfold countAt
    rw [mem]; exact slab.count
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g : RegsPreserved [.x6,.x9,.x18,.x21,.x22,.x23] u t :=
    (gw.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x9,.x18,.x21,.x23] u v).trans
      gt (by decide) (by decide)
  refine (Amt.steps (k1 := 21) (K := 0) ((go.trans a).trans b) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [BitVec.add_assoc] at pt
  refine ⟨num,pt,(g _ (by decide)).trans sp,(g _ (by decide)).trans idx,frame.descriptors desc,
    ⟨pre,ev,len.ge,limit.ge,?_,fresh.move same,true,ptr,cnt,marked,room,?_,
      List.range 5,List.nodup_range,?_,by rw [List.length_range,limit],rfl,arr,?_⟩,
    ⟨ih,size,il,room,ptr,data.high,marked.1,by simp⟩,?_⟩
  · change F.length ≤ _
    rw [limit,len]; split <;> decide
  · change F.length ≤ _
    omega
  · intro j hj
    change j < F.length
    rw [len]
    exact List.mem_range.mp hj
  · rw [List.length_range]; exact stop
  · intro p out
    rw [mem,mu]
    all_goals
      simp only [tipWrites,tipArea,changes,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega

section Arrange
variable {a b : Top.Child} {tl tr : Bool}


def arrangeCode : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x01800def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x00800def#32,0x19c0006f#32] ++
  orderCode ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

theorem arrange_length : arrangeCode.length = 124 := rfl

shrincs_block toFirst := symRun {} (arrangeCode.take 2) 0x1000#64 2
shrincs_block toSecond := symRun {} ((arrangeCode.drop 3).take 3) 0x1000#64 3
shrincs_block pastSort := symRun {} [0x19c0006f#32] 0x1000#64 1
shrincs_block toParent := symRun {} ((arrangeCode.drop 110).take 7) 0x1000#64 7
shrincs_block limits := symRun {} ((arrangeCode.drop 117).take 4) 0x1000#64 4

theorem to_first (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirst rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_second (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecond rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecond.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecond.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem Waiting.same {U : List Nat} (h : Waiting s i cap tl es U)
    (eq : ∀ p, t.getMem p = s.getMem p) : Waiting t i cap tl es U := by
  obtain ⟨J,nd,ok,le,hu,arr,last⟩ := h.list
  refine ⟨?_,?_,h.data.move (fun _ _ _ => eq _),h.space,h.room,
    J,nd,ok,le,hu,fun j hj => (eq _).trans (arr j hj),(eq _).trans last⟩
  · rw [eq]; exact h.ptr
  · unfold countAt; rw [eq]; exact h.count

def sortBill (i : Nat) := SFit.sortCost (2*d3.capacity i)+15*d3.capacity i+9

theorem call_order (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+32 := by
    rcases hp with h|h
    · exact ⟨24,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨8,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+32)
  have step : ordinaryStep s (.base (.JAL .x27 off)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,target]
  have run : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have ret : v.getReg .x27 &&& ~~~1#64 = s.pc+4 := by
    change (s.pc+4) &&& ~~~1#64 = _
    apply bv_and_not_one_of_even
    have := hc.2.1
    rcases hp with h|h
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+12)%2^64%2=0; omega
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+28)%2^64%2=0; omega
  have link : CodeAt im (pc+32) orderCode := CodeAt.sub hc 8 102 (by decide)
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_run link sa (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parent (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+468 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  have jump := symRun_reloc pastSort rfl (CodeAt.sub hc 7 1 (by decide)) s hp trivial
  let v := pastSort.res.st.toState s (pastSort.res.pc.eval s + ((pc+28)-4096#64))
  have pv : v.pc = pc+440 := bv_reloc_off pc 28 4508 440 rfl
  have vr : v.getReg .x9 = W (stateAddr (2*i+1)) := row
  have run := symRun_reloc toParent rfl (CodeAt.sub hc 110 7 (by decide)) v pv (by
    simp only [Result.obligs,toParent.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vr,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] v
      (toParent.res.st.toState v (toParent.res.pc.eval v + ((pc+440)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,jump.trans run,bv_reloc_off pc 440 4124 468 rfl,fun r h => (g r h).trans (by cases r <;> rfl),fun _ => rfl,
    ⟨id,?_,tbl⟩,?_,rfl,rfl,rfl,rfl⟩
  · change (s.getReg .x8 <<< 6) + s.getReg .x18 = _
    rw [id,tbl,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 0).zeroExtend 64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i+1)) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W]

theorem clear_parent (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+468)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+496 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limits rfl (CodeAt.sub hc 117 4 (by decide)) s hp (by
    simp only [Result.obligs,limits.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limits.res.st.toState s (limits.res.pc.eval s + ((pc+468)-4096#64))
  have pv : v.pc = pc+484 := bv_reloc_off pc 468 4112 484 rfl
  have gv : RegsPreserved [.x6,.x7] s v := SymState.regsPreserved rfl s _
  have addr : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 = W bucket := by
    rw [base,W,bv_ofNat_add (stateAddr i) 8,← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have len : (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 = W m := by
    rw [base,← row.modulus]
    apply BitVec.eq_of_toNat_eq
    simp
  have last : v.getReg .x7 = W (bucket+8*m) := by
    change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
      ((extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 <<< 3) = _
    rw [addr,len]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have link : CodeAt im (pc+484) clearCode := CodeAt.sub hc 121 3 (by decide)
  obtain ⟨t,run,pt,_,g,zero,mem⟩ := clear_run link m hm bucket _ ba be rfl v pv addr last
  rw [BitVec.add_assoc] at pt
  exact ⟨t,setup.trans run,pt,gv.trans g (by decide) (by decide),zero,fun p out => mem p out⟩


structure LeftList (s : MachineState) (i : Nat) (tl : Bool) (a : Top.Child) : Prop where
  data : EntsAt s (d3.entry i) (a.1.es.mapIdx (record tl))
  upper : ∀ j ∈ a.2.2, fld 48 s (d3.entry i) j = 0
  chain : Chain 32 s (d3.entry i) a.2.2
  distinct : a.2.2.Nodup
  valid : ∀ j ∈ a.2.2, j < a.1.es.length

theorem LeftList.move (h : LeftList s i tl a)
    (eq : Eqr s t (d3.entry i) (d3.entry i+24*a.1.es.length)) : LeftList t i tl a :=
  ⟨h.data.congr (by simpa using eq),
    fun j hj => (fld_congr eq (h.valid j hj)).trans (h.upper j hj),
    Chain.congr (fun j hj => fld_congr eq (h.valid j hj)) h.chain,h.distinct,h.valid⟩

theorem Waiting.after_order (h : Waiting s j (d3.capacity j) tr b.1.es b.2.2)
    (il : 2 ≤ i) (hi : i < j) (jh : j < 824) (sep : d3.entry i+24*n ≤ d3.entry j)
    (mem : MemEqOutside (orderWrites i n) s t) :
    Waiting t j (d3.capacity j) tr b.1.es b.2.2 := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  apply h.payload _ (payload_of_mem _) _ (by omega) jh
  all_goals
    apply Eqr.of_out mem (by first | omega | unfold stateAddr; omega)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    omega

def pairWrites (i nl nr : Nat) := [(d3.entry (2*i),d3.entry (2*i)+24*nl),
  (d3.entry (2*i+1),d3.entry (2*i+1)+24*nr),(0xf00000,0xf58000)]

def pairRegs := [Reg.x3,.x4,.x9,.x27] ++ orderRegs

structure TwoLists (s : MachineState) (i : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  left : LeftList s (2*i) tl a
  right : Ordered s (2*i+1) tr b.1.es b.2.2
  row : s.getReg .x9 = W (stateAddr (2*i+1))
  ptr : s.getReg .x4 = W (d3.entry (2*i))
  head : s.getReg .x3 = W (hd1 a.2.2)

theorem order_both (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_first hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_order hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
  rw [pu,BitVec.add_assoc] at pv
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := left.space
  rw [Setup.top_bounds.1] at bound
  have val : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (val.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have msv : MemEqOutside (orderWrites (2*i) a.1.es.length) s v :=
    fun p out => (mv p out).trans (mu p)
  have rows : Eqr s v 0x40000 0x60000 := Eqr.of_out msv (by decide)
    (by simp [orderWrites]; omega)
  have ptr := (rows (stateAddr (2*i)+8) (by first | omega | unfold stateAddr; omega) (by first | omega | unfold stateAddr; omega))
  obtain ⟨w,second,pw,gw,mw,rw,slab,head⟩ :=
    to_second hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_order hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
  rw [pw,BitVec.add_assoc] at pt
  have eq : Eqr v t (d3.entry (2*i)) (d3.entry (2*i)+24*a.1.es.length) := by
    have e := Eqr.of_out (x := d3.entry (2*i)) (y := d3.entry (2*i)+24*a.1.es.length)
      mt (by omega) (by simp [orderWrites]; omega)
    exact fun p h1 h2 => (e p h1 h2).trans (mw _)
  have chain : LeftList v (2*i) tl a := ⟨lv.data,lv.upper,lv.chain,lv.distinct,lv.valid⟩
  have g : RegsPreserved pairRegs s v := gu.trans gv (by decide) (by decide)
  have g' : RegsPreserved pairRegs v t := gw.trans gt (by decide) (by decide)
  refine ⟨t,_,((first.trans ls).trans second).trans rs,by omega,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,chain.move eq,rt,
    (gt _ (by decide)).trans rw,(gt _ (by decide)).trans slab,
    (gt _ (by decide)).trans (head.trans lv.head)⟩
  intro p out
  refine ((mt p ?_).trans (mw p)).trans (msv p ?_)
  all_goals
    simp only [pairWrites,orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    tauto

structure Bounds (i m : Nat) (a b : Top.Child) : Prop where
  low : 1 ≤ i
  high : i < 412
  positive : 0 < m
  le : m ≤ 2^20
  align : d3.bucket i % 8 = 0
  above : d3.bucket 1 ≤ d3.bucket i
  stop : d3.bucket i+8*m ≤ 0xdad2a0
  left : d3.entry (2*i) % 8 = 0
  right : d3.entry (2*i+1) % 8 = 0
  first : 0x700000 ≤ d3.entry (2*i)
  sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1)
  last : d3.entry (2*i+1)+24*b.1.es.length ≤ d3.bucket 1
  small : b.1.es.length < 65536
  room : 0xf52000+2*b.2.2.length ≤ MEMORY_BYTES

theorem bounds (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (rc : d3.capacity (2*i+1) ≤ 10260) : Bounds i m a b := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hp,le,_⟩ := v.2 i il hi
  obtain ⟨lo,hu⟩ := Plan.bucket_room v il hi
  have l := v.1 (2*i) (by omega) (by change 2*i < 824; omega)
  have r := v.1 (2*i+1) (by omega) (by change 2*i+1 < 824; omega)
  subst m
  refine ⟨il,hi,hp,le,ba,lo,hu,l.1,r.1,l.2.1,sep,right.space,?_,?_⟩
  · have := right.room; omega
  · obtain ⟨J,_,_,le,eq,_⟩ := right.list
    have h : b.2.2.length ≤ J.length := by rw [eq]; exact List.length_filter_le _ _
    unfold MEMORY_BYTES; omega

def arrangeWrites (i m nl nr : Nat) :=
  (d3.bucket i,d3.bucket i+8*m) :: pairWrites i nl nr

structure Arranged (s : MachineState) (i m : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  bounds : Bounds i m a b
  here : Here s i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : LeftList s (2*i) tl a
  right : EntsAt s (d3.entry (2*i+1)) (b.1.es.mapIdx (record tr))
  distinct : b.2.2.Nodup
  valid : ∀ j ∈ b.2.2, j < b.1.es.length
  slab : s.getReg .x10 = W (d3.entry (2*i+1))
  scan : s.getReg .x11 = 0xf52000
  side : s.getReg .x17 = 1
  last : s.getReg .x20 = W (0xf52000+2*b.2.2.length)
  base : s.getReg .x21 = W (d3.entry (2*i))
  head : s.getReg .x24 = W (hd1 a.2.2)
  indices : ∀ j < b.2.2.length, (s.getHalfword (W (0xf52000+2*j))).toNat =
    b.2.2.reverse.getD j 0+1
  clear : ∀ j < m, s.getMem (W (d3.bucket i+8*j)) = 0

theorem row_move (hi : i < 412) (row : Packed.RowAt s (stateAddr i) m eb)
    (eq : Eqr s t 0x40000 0x60000) : Packed.RowAt t (stateAddr i) m eb := by
  refine ⟨row.align,row.bound,?_,?_,?_⟩
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.modulus
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.buckets
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.radix

theorem pair_rows (h : Bounds i m a b)
    (mem : MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t) :
    Eqr s t 0x40000 0x60000 := by
  have := h.first
  have := h.sep
  exact Eqr.of_out mem (by decide) (by simp [pairWrites]; omega)

theorem TwoLists.finish (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+28)
    (h : TwoLists s i tl tr a b) (g : Bounds i m a b)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1))
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i)) :
    ∃ t, Steps im s (8+(4+3*m)) (8+(4+3*m)) t ∧ t.pc = pc+496 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t ∧
      Arranged t i m tl tr a b := by
  have hi := g.high
  have hm : MEMORY_BYTES = 2^24 := rfl
  have be := g.stop
  have lo := g.above
  have last := g.last
  have sep := g.sep
  have root := Setup.top_bounds.1
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parent hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parent hc pu g.positive g.align (by omega)
    (row_move hi row (fun _ _ _ => mu _)) here.row
  have mem : MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t :=
    fun p out => (mt p out).trans (mu p)
  have same : Eqr s t 0 (d3.bucket 1) := Eqr.of_out mem (by omega) (by simp; omega)
  have regs : RegsPreserved pairRegs s t := gu.trans gt (by decide) (by decide)
  refine ⟨t,prep.trans run,pt,regs,mem,g,⟨(regs _ (by decide)).trans id,
    (gt _ (by decide)).trans here.row,(regs _ (by decide)).trans tbl⟩,
    row_move hi row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),
    h.right.data.congr ?_,h.right.distinct,h.right.valid,
    (gt _ (by decide)).trans slab,(gt _ (by decide)).trans scan,(gt _ (by decide)).trans side,
    (gt _ (by decide)).trans ((gu _ (by decide)).trans h.right.last),
    (gt _ (by decide)).trans (base.trans h.ptr),(gt _ (by decide)).trans (head.trans h.head),
    ?_,clear⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  · intro j hj
    have room := g.room
    rw [MachineState.getHalfword,mem]
    · exact h.right.indices j hj
    simp only [List.mem_singleton,forall_eq,W]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega

def arrangeBill (i m : Nat) := sortBill (2*i)+sortBill (2*i+1)+17+3*m

theorem arrange_run (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ arrangeBill i m ∧ t.pc = pc+496 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Arranged t i m tl tr a b := by
  have g := bounds (a := a) (b := b) il hi md sep right rc
  obtain ⟨u,n,run,price,pu,gu,mu,lists⟩ :=
    order_both (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finish hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

theorem Waiting.retag {U : List Nat} (h : Waiting s i cap tl es U)
    (e : EntsAt s (d3.entry i) (es.mapIdx (record tr))) : Waiting s i cap tr es U := by
  refine ⟨h.ptr,h.count,⟨e,?_⟩,h.space,h.room,h.list⟩
  intro j hj nt
  apply h.data.2 j (by simpa using hj)
  rw [List.length_mapIdx] at hj
  simp only [Twin,Top.stored_values] at nt ⊢
  simpa [List.getD_eq_getElem?_getD,hj,record] using nt


theorem Arranged.root (h : Arranged s 1 m false false a b)
    (go : t.pc = pc) (regs : RegsPreserved [] s t) (mem : ∀ p, t.getMem p = s.getMem p) :
    Top.RootInputAt pc d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  have g := h.bounds
  have first := g.first
  have sep := g.sep
  have stop := g.stop
  refine ⟨go,g.positive,g.le,g.align,by unfold MEMORY_BYTES; omega,g.left,g.right,
    sep,g.last,g.small,by change stateAddr 1+56 ≤ d3.entry (2*1+1); unfold stateAddr; omega,h.distinct,by decide,g.room,.inr (by omega),
    (regs _ (by decide)).trans h.scan,(regs _ (by decide)).trans h.last,?_,
    row_move (by decide) h.row (fun _ _ _ => mem _),(regs _ (by decide)).trans h.here.row,
    (regs _ (by decide)).trans h.base,(regs _ (by decide)).trans h.head,
    (regs _ (by decide)).trans h.slab,(regs _ (by decide)).trans h.side,
    h.left.data.congr (fun _ _ _ => mem _),h.right.congr (fun _ _ _ => mem _),
    Chain.frameZ (fun _ _ => mem _) _ h.left.valid h.left.chain,?_,
    fun j hj => (mem _).trans (h.clear j hj)⟩
  · intro j hj; rw [MachineState.getHalfword,mem]; exact h.indices j hj
  · intro j hj; unfold fld lw; rw [mem]; exact h.left.upper j hj


structure Queued (s : MachineState) (i m : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  bounds : Bounds i m a b
  here : Here s i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : LeftList s (2*i) tl a
  right : EntsAt s (d3.entry (2*i+1)) (b.1.es.mapIdx (record tr))
  valid : ∀ j ∈ b.2.2, j < b.1.es.length
  slab : s.getReg .x10 = W (d3.entry (2*i+1))
  base : s.getReg .x21 = W (d3.entry (2*i))
  head : s.getReg .x24 = W (hd1 a.2.2)
  buckets : BatchBuckets s (d3.bucket i) m (d3.entry (2*i+1)) b.1 b.2.2

theorem Arranged.build (hc : CodeAt im pc batchBuildCode) (hp : s.pc = pc)
    (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (38*b.2.2.length+1) (53*b.2.2.length+1) t ∧ t.pc = pc+152 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  let stored := PSt.tip (b.1.es.mapIdx (record tr))
  have len : stored.es.length = b.1.es.length := by simp [stored,PSt.es]
  have val (j : Nat) : (stored.es.getD j default).v = (b.1.es.getD j default).v := by
    change ((b.1.es.mapIdx (record tr)).getD j default).v = _
    by_cases hj : j < b.1.es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  have g := h.bounds
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hi := g.high
  have lo := g.first
  have sep := g.sep
  have bound := g.stop
  have endR := g.last
  have above := g.above
  have root := Setup.top_bounds.1
  have be : d3.bucket i+8*m ≤ MEMORY_BYTES := by omega
  have ok (j : Nat) (hj : j ∈ b.2.2.reverse) :
      j < stored.es.length ∧ (InMerkle (stored.at' j) ∨ m=1) := by
    have lt := h.valid j (List.mem_reverse.mp hj)
    refine ⟨len.symm ▸ lt,.inl ?_⟩
    change InMerkle (stored.es.getD j default).v
    rw [val]
    exact node_at wf lt
  obtain ⟨t,run,pt,gt,mem,pay,_,buckets⟩ :=
    batch_build_run hc g.positive g.le g.align be g.right stored (by rw [len]; omega)
      (by rw [len]; exact g.small) (by unfold stateAddr; omega) b.2.2.reverse []
      (by simpa using h.distinct) ok (by simp) s hp 0xf52000 _ (by decide)
      (by rw [List.length_reverse]) g.room (.inr (by omega)) h.scan h.last
      (by simpa only [List.length_reverse] using h.indices) h.row h.here.row h.slab h.side h.right
      (batch_buckets_clear g.align be h.clear)
  rw [List.length_reverse] at run
  rw [len] at mem pay
  rw [List.reverse_reverse,List.append_nil] at buckets
  have same : Eqr s t 0 (d3.entry (2*i+1)) :=
    Eqr.of_out mem (by omega) (by simp; omega)
  refine ⟨t,run,pt,gt.mono (by decide),?_,g,⟨(gt _ (by decide)).trans h.here.id,
    (gt _ (by decide)).trans h.here.row,(gt _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),?_,h.valid,
    (gt _ (by decide)).trans h.slab,(gt _ (by decide)).trans h.base,
    (gt _ (by decide)).trans h.head,?_⟩
  · intro p out
    apply mem
    simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    exact ⟨out.2.2.1,out.1⟩
  · intro j hj
    obtain ⟨h0,h1,h2,_⟩ := pay j (by simpa using hj)
    simp only [EntAt,Val,h0,h1,h2]
    exact h.right j hj
  · simpa only [BatchBuckets,inResidue,val] using buckets


def queueCode (w : BitVec 32) :=
  arrangeCode ++ [0x00100313#32,0x00641463#32,w] ++ batchBuildCode

theorem queue_length (w : BitVec 32) : (queueCode w).length = 165 := rfl

variable {w : BitVec 32}

theorem queue_arrange (hc : CodeAt im pc (queueCode w)) : CodeAt im pc arrangeCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 124 (by change _ ≤ 165; decide)

shrincs_block queueChoice := symRun {} [0x00100313#32,0x00641463#32] 0x1000#64 2

theorem Arranged.branch (hc : CodeAt im pc (queueCode w)) (hp : s.pc = pc+496)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 1 then pc+504 else pc+508) ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+496) [0x00100313#32,0x00641463#32] :=
    CodeAt.sub hc 124 2 (by change _ ≤ 165; decide)
  have run := symRun_reloc queueChoice rfl link s hp trivial
  let t := queueChoice.res.st.toState s (queueChoice.res.pc.eval s + ((pc+496)-4096#64))
  have g : RegsPreserved [.x6] s t := SymState.regsPreserved rfl s _
  refine ⟨t,run,?_,g,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change (if s.getReg .x8 != 1#64 then 4108#64 else 4104#64) + (pc+496-4096#64) = _
  have hi := h.bounds.high
  have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
    rw [h.here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  by_cases one : i = 1
  · rw [if_pos one,if_neg (by simp [eq,one])]
    exact bv_reloc_off pc 496 4104 504 rfl
  · rw [if_neg one,if_pos (by simp [eq,one])]
    exact bv_reloc_off pc 496 4108 508 rfl

def MatchJump (pc target : Word) (w : BitVec 32) :=
  ∃ off, decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc+504+signExtend21 off = target

theorem Arranged.match_jump {target : Word} (hc : CodeAt im pc (queueCode w))
    (jump : MatchJump pc target w) (hp : s.pc = pc+496)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 3 3 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branch hc hp
  rw [if_pos rfl] at pu
  obtain ⟨off,dec,addr⟩ := jump
  have fetch := (CodeAt.fetch_at hc 126 w rfl u pu).trans dec
  have go : ordinaryStep u (.base (.JAL .x0 off)) = some (u.setPC target) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pu]
    exact congrArg u.setPC addr
  have last : Steps im u 1 1 (u.setPC target) := Steps.step fetch go (Steps.refl _)
  exact ⟨_,run.trans last,fun r h => gu r h,mu,
    hu.root rfl (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interior (hc : CodeAt im pc (queueCode w)) (hp : s.pc = pc+496)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (2+(38*b.2.2.length+1)) (2+(53*b.2.2.length+1)) t ∧
      t.pc = pc+660 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branch hc hp
  rw [if_neg (by omega)] at pu
  have link : CodeAt im (pc+508) batchBuildCode :=
    CodeAt.sub hc 127 38 (by change _ ≤ 165; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := hu.build link pu wf
  rw [BitVec.add_assoc] at pt
  exact ⟨_,run.trans build,pt,gu.trans gt (by decide) (fun _ h => h),
    fun p out => (mt p out).trans (mu p),done⟩


def childQueueCode (leave root : BitVec 32) :=
  childCode ++ [0x19c00313#32,0x00646463#32,leave] ++ queueCode root

theorem child_queue_length (leave root : BitVec 32) :
    (childQueueCode leave root).length = 366 := rfl

variable {leave : BitVec 32}

theorem child_queue_link (hc : CodeAt im pc (childQueueCode leave w)) :
    CodeAt im pc childCode ∧ CodeAt im (pc+804) (queueCode w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 198 (by change _ ≤ 366; decide)
  · exact CodeAt.sub hc 201 165 (by change _ ≤ 366; decide)

shrincs_block tipReturn := symRun {} [0x19c00313#32,0x00646463#32] 0x1000#64 2

theorem child_route (hc : CodeAt im pc (childQueueCode leave w)) (hp : s.pc = pc+792)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+804 else pc+800) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipReturn rfl (CodeAt.sub hc 198 2 (by change _ ≤ 366; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4108#64 else 4104#64) + (pc+792-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off pc 792 4108 804 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off pc 792 4104 800 rfl

theorem join_route (hc : CodeAt im pc (childQueueCode leave w)) (hp : s.pc = pc+708)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+804 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatch (child_queue_link hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_route hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_run (hc : CodeAt im pc (queueCode w)) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+3 ∧
      t.pc = pc+660 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_run (a := a) (b := b) (queue_arrange hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := arr.interior hc pu il wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem Bounds.preserved (g : Bounds i m a b)
    (mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t) :
    Eqr s t 0 (d3.entry (2*i)) := by
  have := g.sep
  have := g.last
  have := g.above
  have := Setup.top_bounds.1
  apply Eqr.of_out mem (by unfold MEMORY_BYTES; omega)
  simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

theorem Slab.below {F : List PEnt} (h : Slab s i eb cap false F) (lo : 0x700000 ≤ j)
    (room : eb+24*cap ≤ j) (same : Eqr s t 0 j) : Slab t i eb cap false F := by
  have := h.len
  have := h.high
  refine ⟨h.high,h.align,h.lo,h.room,h.small,h.len,?_,?_,?_,h.data.move ?_⟩
  · unfold countAt
    rw [same _ (by omega) (by unfold stateAddr; omega)]; exact h.count
  · rw [W,same _ (by omega) (by unfold stateAddr; omega)]; exact h.limit
  · rw [W,same _ (by omega) (by unfold stateAddr; omega)]; exact h.ptr
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)


structure ForMarks (s : MachineState) (i m cap start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop where
  queued : ∃ tl tr, Queued s i m tl tr a b
  slab : Slab s i (d3.entry i) cap false F
  fresh : clearFrom s (d3.entry i) start F.length
  room : d3.entry i+48*cap ≤ d3.entry (2*i)
  tree : s.getMem 0x1008 = 0

theorem parent_space (il : 2 ≤ i) (hi : i < 412) (size : d3.capacity i = cap) :
    d3.entry i+48*cap ≤ d3.entry (2*i) := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have before : d3.entry (i+1)+24*d3.capacity (i+1) ≤ d3.entry (2*i) :=
    WalkPlan.slab_before (d := d3.top) v (by omega) (by omega) (by change 2*i < 824; omega)
  rw [slab_next il (by omega),if_pos hi,size] at before
  omega

variable {F : List PEnt}

theorem Filled.queue_tagged (hc : CodeAt im pc (childQueueCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1464 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_route hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_run (a := a) (b := b) (child_queue_link hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
      ((gu _ (by decide)).trans post.ctx.base) ru (left.same mu) (right.same mu)
      (child_separation il hi fit) lc rc wf
  rw [BitVec.add_assoc] at pt
  have mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t :=
    fun p out => (mt p out).trans (mu p)
  have same := done.bounds.preserved mem
  have room := parent_space il hi rows.2.2.1
  have low := done.bounds.first
  have len := post.slab.len
  refine ⟨t,_,_,go.trans run,by omega,by omega,pt,gu.trans gt (by decide) (fun _ h => h),
    mem,⟨⟨tl,tr,done⟩,post.slab.below low (by omega) same,
    h.fresh.move (fun p _ h => same p (by omega) (by omega)),room,?_⟩,done⟩
  exact (same 0x1008 (by decide) (by omega)).trans post.ctx.tree

theorem Filled.queue (hc : CodeAt im pc (childQueueCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1464 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.queue_tagged hc sa hp il rows fit lc rc wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

theorem root_data (h : Batch s l i L) (hi : i < 4) :
    EntsAt s (d3.entry i) (L.es.mapIdx (record false)) := by
  cases l <;> cases L
  · have := h.2.2.1; omega
  · exact h.elim
  · exact h.elim
  · exact h.2.2.2.1.data


theorem root_batch (data : Batch s l i L) (il : 2 ≤ i)
    (rows : Eqr s t 0x40000 0x60000) (rest : Eqr s t (d3.entry 4) (d3.bucket 1))
    (top : i < 4 → EntsAt t (d3.entry i) (L.es.mapIdx (record false))) :
    Batch t l i L := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have move {j : Nat} {xs : List PEnt} {tag : Bool} (hi : j < 824)
      (room : d3.entry j+24*xs.length ≤ d3.bucket 1)
      (read : ListAt d3.top false s j (xs.mapIdx (record tag)))
      (head : j < 4 → EntsAt t (d3.entry j) (xs.mapIdx (record tag))) :
      ListAt d3.top false t j (xs.mapIdx (record tag)) := by
    refine ⟨?_,read.high,?_,by simp⟩
    · rw [W,rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact read.ptr
    by_cases small : j < 4
    · exact head small
    have ge : d3.entry 4 ≤ d3.entry j := by
      rcases eq_or_lt_of_le (Nat.le_of_not_gt small) with rfl | lt
      · exact le_rfl
      exact (Nat.le_add_right ..).trans (WalkPlan.slab_before (d := d3.top) v (by decide) lt hi)
    refine read.data.congr ?_
    rw [List.length_mapIdx]; exact fun p lo hi => rest p (ge.trans lo) (lt_of_lt_of_le hi room)
  induction l generalizing i L with
  | tip =>
    cases L with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := data
      exact ⟨hi,cap,lo,end',move hi end' read (by omega)⟩
  | join m n l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es x y _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := data
      change i < 412 at hi
      exact ⟨hi,cap,end',move (by omega) end' read top,
        hl left (by omega) (by omega),hr right (by omega) (by omega)⟩

theorem root_frame (h : Bounds 1 m a b) (next : d3.entry 3+24*b.1.es.length ≤ d3.entry 4)
    (mem : MemEqOutside (arrangeWrites 1 m a.1.es.length b.1.es.length) s t) :
    MemEqOutside writes s t ∧ Eqr s t 0x40000 0x60000 ∧ Eqr s t (d3.entry 4) (d3.bucket 1) := by
  have first : 0x700000 ≤ d3.entry 2 := h.first
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := h.sep
  have stop := h.stop
  have last : d3.entry 3+24*b.1.es.length ≤ d3.bucket 1 := h.last
  have root := Setup.top_bounds.1
  refine ⟨?_,Eqr.of_out mem (by decide) ?_,Eqr.of_out mem (by unfold MEMORY_BYTES; omega) ?_⟩
  · intro p out
    apply mem
    simp [writes,arrangeWrites,pairWrites] at out ⊢
    omega
  all_goals simp [arrangeWrites,pairWrites]; omega

variable {base sp : Word} {A B : PSt}

theorem root_from_children (hc : CodeAt im pc (queueCode w)) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (jump : MatchJump pc (base+504) w) (shape : htShape 3 = .join m n l r)
    (id : s.getReg .x8 = 1) (tbl : s.getReg .x18 = 0x40000)
    (desc : d3.top.Descriptors s ys) (data : PairData sp orig s l r a.1 b.1)
    (ca : Completed s 2 A a) (cb : Completed s 3 B b) :
    ∃ t k, Steps im s k k t ∧ k ≤ arrangeBill 1 m+3 ∧
      PairData sp orig t l r a.1 b.1 ∧
      Top.RootInputAt (base+504) d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨tl,wl⟩ := ca.waiting
  obtain ⟨tr,wr⟩ := cb.waiting
  have left := wl.retag (root_data data.left (by decide))
  have right := wr.retag (root_data data.right (by decide))
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ desc.1
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := by
    have fit : a.1.es.length ≤ 2*d3.capacity 2 := ca.fit
    have eq : d3.entry 3 = d3.entry 2+48*d3.capacity 2 :=
      slab_next (i := 2) (by decide) (by decide)
    omega
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_run (a := a) (b := b) (queue_arrange hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := arr.match_jump hc jump pu
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

section Heads


def headsCode := bs 188 12

def headPad : Nat := 0xf00000

def links : Nat := 0xf29000

def headRegs := [Reg.x5,.x6,.x7,.x28,.x29,.x30]

theorem heads_gate (hc : CodeAt im pc headsCode) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x5 = 0#64 then pc+48 else pc+4) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (bs 188 1) := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 1 (by decide)
  refine ⟨_,symRun_reloc ms2H rfl link s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  dsimp only [ms2H.res,E.eval]
  simp only [CmpOp.eval,beq_iff_eq]
  by_cases z : s.getReg .x5 = 0#64
  · rw [if_pos z,if_pos z]; exact bv_reloc_pc0 pc 48
  · rw [if_neg z,if_neg z]; exact bv_reloc_pc0 pc 4

theorem heads_step (hc : CodeAt im pc headsCode) (hp : s.pc = pc+4)
    {value addr : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = value)
    (he : s.getReg .x31 + hlA value = addr)
    (h1 : Ok (s.getReg .x6 + 18446744073709551608#64)) (h2 : Ok addr)
    (h3 : Ok (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc ∧ RegsPreserved headRegs s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ p, t.getMem p = if p = addr then s.getReg .x5 else
        if p = s.getReg .x30 + 18446744073709551608#64 then s.getMem addr else s.getMem p := by
  subst hw; subst he
  have link : CodeAt im (pc+4) (bs 189 11) := CodeAt.sub hc 1 11 (by decide)
  refine ⟨_,symRun_reloc ms2H1 rfl link s hp (by sr_ev ms2H1.res; exact ⟨h3,h2,h1⟩),
    ?_,SymState.regsPreserved rfl s _,rfl,rfl,rfl,fun _ => by sr_ev ms2H1.res⟩
  rw [SymState.toState_pc]
  dsimp only [ms2H1.res,E.eval]
  simpa only [BitVec.add_zero] using bv_reloc_off pc 4 4092#64 0#64 rfl

def Heads (s : MachineState) (F : List PEnt) (nx m : Nat) :=
  ∀ x < nx, BatchMarkLinks s links (s.getMem (W (headPad+8*(x+1)))).toNat (wl F x m)

theorem links_keep {U : List Nat} (h : BatchMarkLinks s links n U)
    (eq : ∀ j ∈ U, t.getMem (W (links+8*j)) = s.getMem (W (links+8*j))) :
    BatchMarkLinks t links n U := by
  induction U generalizing n with
  | nil => exact h
  | cons j U ih =>
    refine ⟨h.1,?_⟩
    rw [eq j List.mem_cons_self]
    exact ih h.2 (fun k hk => eq k (List.mem_cons_of_mem _ hk))

def headWrites (nx m : Nat) := [(headPad+8,headPad+8*(nx+1)),(links,links+8*m)]

theorem head_read (a : Marked s eb (F.mapIdx (record false))) (hj : j < F.length) :
    hlA (s.getMem (W (eb+24*j+16))) = W (8*((F.getD j default).li+1)) := by
  have hw := a.1.lws j (by simpa using hj)
  have he : (F.mapIdx (record false)).getD j default = record false j (F.getD j default) := by
    simp [List.getD_eq_getElem?_getD,hj]
  rw [he] at hw
  obtain ⟨lo,lt,_⟩ := hw
  simp only [record,Bool.false_eq_true,if_false,lw] at lo lt
  rw [hlA_eq]
  unfold W
  congr 1
  omega

variable {nx : Nat}

theorem heads_update (h : Heads s F nx (j+1)) (jlt : j < F.length)
    (bound : F.length ≤ 10260) (limit : nx ≤ 20520)
    (hx : (F.getD j default).li < nx)
    (write : ∀ p, t.getMem p =
      if p = W (headPad+8*((F.getD j default).li+1)) then W (j+1) else
      if p = W (links+8*j) then s.getMem (W (headPad+8*((F.getD j default).li+1)))
      else s.getMem p) :
    Heads t F nx j ∧ MemEqOutside (headWrites nx F.length) s t := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  constructor
  · intro x hl
    have old := h x hl
    have tail : BatchMarkLinks t links (s.getMem (W (headPad+8*(x+1)))).toNat (wl F x (j+1)) := by
      apply links_keep old
      intro k hk
      obtain ⟨le,lt⟩ := mem_wl hk
      unfold W at write ⊢
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_neg (ne' (by omega) (by omega) (by omega))]
    rw [wl_step jlt]
    split_ifs with eq
    · subst x
      rw [write,if_pos rfl]
      refine ⟨tn (by omega),?_⟩
      unfold W at write
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_pos rfl]
      exact tail
    · unfold W at write ⊢
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_neg (ne' (by omega) (by omega) (by omega))]
      exact tail
  · intro p out
    simp only [headWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out
    rw [write,if_neg,if_neg]
    all_goals
      rintro rfl
      unfold W at out
      rw [tn (by omega)] at out
      omega

theorem heads_loop (hc : CodeAt im pc headsCode)
    (ea : eb%8 = 0) (endF : eb+24*F.length ≤ headPad)
    (bound : F.length ≤ 10260) (limit : nx ≤ 20520)
    (valid : ∀ k < F.length, (F.getD k default).li < nx)
    (j : Nat) (hj : j ≤ F.length) (hp : s.pc = pc)
    (r5 : s.getReg .x5 = W j) (r6 : s.getReg .x6 = W (eb+24*j))
    (r30 : s.getReg .x30 = W (links+8*j)) (r31 : s.getReg .x31 = W headPad)
    (data : Marked s eb (F.mapIdx (record false))) (h : Heads s F nx j) :
    ∃ t, Steps im s (12*j+1) (12*j+1) t ∧ t.pc = pc+48 ∧ RegsPreserved headRegs s t ∧
      MemEqOutside (headWrites nx F.length) s t ∧ Heads t F nx 0 := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  induction j generalizing s with
  | zero =>
    obtain ⟨t,run,pt,gt,mt⟩ := heads_gate hc hp
    rw [if_pos r5] at pt
    refine ⟨t,run,pt,gt.mono (by decide),fun p _ => mt p,?_⟩
    intro x hx
    rw [mt]
    exact links_keep (h x hx) (fun _ _ => mt _)
  | succ j ih =>
    obtain ⟨u,gate,pu,gu,mu⟩ := heads_gate hc hp
    have ne : s.getReg .x5 ≠ 0#64 := by
      rw [r5]; exact ne' (y := 0) (by omega) (by omega) (by omega)
    rw [if_neg ne] at pu
    have hx := valid j hj
    have a6 : u.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (eb+24*j+16) := by
      rw [gu _ (by decide),r6,show eb+24*(j+1) = eb+24*j+16+8 by omega]
      exact sub8 _ (by decide)
    have a30 : u.getReg .x30 + 18446744073709551608#64 = BitVec.ofNat 64 (links+8*j) := by
      rw [gu _ (by decide),r30,show links+8*(j+1) = links+8*j+8 by omega]
      exact sub8 _ (by decide)
    obtain ⟨v,run,pv,gv,v5,v6,v30,mv⟩ := heads_step hc pu
      (value := s.getMem (W (eb+24*j+16))) (addr := W (headPad+8*((F.getD j default).li+1)))
      (by rw [a6,mu])
      (by rw [gu _ (by decide),r31,head_read data hj]; exact bv_ofNat_add _ _)
      (by rw [a6]; exact ok (by omega) (by omega))
      (ok (by omega) (by omega)) (by rw [a30]; exact ok (by omega) (by omega))
    rw [a30,gu _ (by decide),r5] at mv
    obtain ⟨heads,mem⟩ := heads_update (t := v) h hj bound limit hx
      (fun p => by rw [mv,mu,mu])
    have copy : Eqr s v eb (eb+24*F.length) :=
      Eqr.of_out mem (by omega) (by simp [headWrites]; omega)
    obtain ⟨t,rest,pt,gt,mt,done⟩ := ih (by omega) pv
      (by rw [v5,gu _ (by decide),r5]; exact sub8 _ (by decide))
      (by rw [v6,gu _ (by decide),r6,show eb+24*(j+1) = eb+24*j+24 by omega]; exact sub8 _ (by decide))
      (by rw [v30,a30]) (by rw [gv _ (by decide),gu _ (by decide),r31])
      (data.move (by rwa [List.length_mapIdx])) heads
    have regs : RegsPreserved headRegs s v := gu.trans gv (by decide) (fun _ h => h)
    rw [show 12*(j+1)+1 = 1+11+(12*j+1) by omega]
    exact ⟨t,(gate.trans run).trans rest,pt,regs.trans gt (fun _ h => h) (fun _ h => h),
      mem.trans mt,done⟩

def markPad : Nat := 0xf3e000


def tablesCode : List (BitVec 32) := [
  0x00741993#32,0x012989b3#32,0x0189e383#32,0x00f00337#32,
  0x00339393#32,0x006383b3#32,0x00838393#32] ++ clearCode ++ [
  0x0589e383#32,0x00f3e337#32,0x00339393#32,0x006383b3#32,0x00838393#32] ++ clearCode ++ [
  0x0184e283#32,0x0084e303#32,0x00329393#32,0x00f29f37#32,0x007f0f33#32,
  0x00730333#32,0x00139393#32,0x00730333#32,0x00f00fb7#32] ++ headsCode

theorem tables_length : tablesCode.length = 39 := rfl
shrincs_block tableCursor := symRun {} (tablesCode.take 2) 0x1000#64 2
shrincs_block headSpan := symRun {} ((tablesCode.drop 2).take 5) 0x1000#64 5
shrincs_block markSpan := symRun {} ((tablesCode.drop 10).take 5) 0x1000#64 5
shrincs_block linkSpan := symRun {} ((tablesCode.drop 18).take 9) 0x1000#64 9

theorem table_cursor (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (h : Here s i) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x19] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x19 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (tablesCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc tableCursor rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [h.id,h.base,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem table_stop (v : Word) (pad : Nat) (hv : v = W n) :
    (v <<< 3)+W (pad+8) = W (pad+8*(n+1)) := by
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem head_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+8)
    (hi : i < 412) (row : s.getReg .x19 = W (stateAddr (2*i)))
    (cnt : countAt s (stateAddr (2*i)) = n) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x6 = W headPad ∧
      t.getReg .x7 = W (headPad+8*(n+1)) := by
  have run := symRun_reloc headSpan rfl (CodeAt.sub hc 2 5 (by decide)) s hp (by
    simp only [Result.obligs,headSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 8 4116 28 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,rfl,?_⟩
  simp only [SymState.toState_getReg,headSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
  refine table_stop ((extractWord32 (s.getMem (s.getReg .x19+24#64)) 0).zeroExtend 64) headPad (n := n) ?_
  rw [row,W,bv_ofNat_add (stateAddr (2*i)) 24,← cnt,countAt]
  apply BitVec.eq_of_toNat_eq
  simp

theorem mark_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+40)
    (hi : i < 412) (row : s.getReg .x19 = W (stateAddr (2*i)))
    (cnt : countAt s (stateAddr (2*i+1)) = n) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+60 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x6 = W markPad ∧
      t.getReg .x7 = W (markPad+8*(n+1)) := by
  have run := symRun_reloc markSpan rfl (CodeAt.sub hc 10 5 (by decide)) s hp (by
    simp only [Result.obligs,markSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 40 4116 60 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,rfl,?_⟩
  simp only [SymState.toState_getReg,markSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
  refine table_stop ((extractWord32 (s.getMem (s.getReg .x19+88#64)) 0).zeroExtend 64) markPad (n := n) ?_
  rw [row,W,bv_ofNat_add (stateAddr (2*i)) 88,← cnt,countAt,
    show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp

def tableRegs := [Reg.x19,.x31] ++ headRegs

theorem link_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+72)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (cnt : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+108 ∧ RegsPreserved tableRegs s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x5 = W n ∧
      t.getReg .x6 = W (eb+24*n) ∧ t.getReg .x30 = W (links+8*n) ∧
      t.getReg .x31 = W headPad := by
  have run := symRun_reloc linkSpan rfl (CodeAt.sub hc 18 9 (by decide)) s hp (by
    simp only [Result.obligs,linkSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have size : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+24#64)) = W n := by
    rw [row,W,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  have addr : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+8#64)) = W eb := by
    rw [row,W,bv_ofNat_add (stateAddr i) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W,UnOp.eval,LoadKind.fromWord]
  have sh (a : Nat) : W a <<< 3 = W (8*a) := by
    apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
  have twice (a : Nat) : W a <<< 1 = W (2*a) := by
    apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
  refine ⟨_,run,bv_reloc_off pc 72 4132 108 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,size,?_,?_,rfl⟩
  all_goals
    simp only [SymState.toState_getReg,linkSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),size,addr]
  · rw [sh,twice,W,bv_ofNat_add,bv_ofNat_add]
    congr 1; omega
  · rw [sh,BitVec.add_comm]
    exact bv_ofNat_add links (8*n)

def tableWrites (nx ny : Nat) :=
  [(headPad,headPad+8*(nx+1)),(markPad,markPad+8*(ny+1))]

theorem clear_tables (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (hi : i < 412) (h : Here s i) (cl : countAt s (stateAddr (2*i)) = nl)
    (cr : countAt s (stateAddr (2*i+1)) = nr) (ll : nl ≤ 20520) (lr : nr ≤ 20520) :
    ∃ t, Steps im s (18+3*(nl+nr)) (18+3*(nl+nr)) t ∧ t.pc = pc+72 ∧
      RegsPreserved tableRegs s t ∧ MemEqOutside (tableWrites nl nr) s t ∧
      Wds t headPad (nl+1) (fun _ => 0) ∧ Wds t markPad (nr+1) (fun _ => 0) := by
  have ha : headPad = 0xf00000 := rfl
  have ma : markPad = 0xf3e000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,prep,pu,gu,mu,ptr⟩ := table_cursor hc hp h
  obtain ⟨v,left,pv,gv,mv,va,vb⟩ := head_span hc pu hi ptr
    (n := nl) (by unfold countAt; rw [mu]; exact cl)
  have ch : CodeAt im (pc+28) clearCode := CodeAt.sub hc 7 3 (by decide)
  obtain ⟨w,lh,pw,_,gw,zero,mw⟩ := clear_run ch (nl+1) (by omega) headPad _ (by decide)
    (by omega) rfl v pv va vb
  rw [BitVec.add_assoc] at pw
  have size : countAt w (stateAddr (2*i+1)) = nr := by
    unfold countAt
    rw [mw,mv,mu]; exact cr
    simp only [List.mem_singleton,forall_eq]
    rw [tn (by unfold stateAddr; omega)]
    unfold stateAddr; omega
  obtain ⟨z,right,pz,gz,mz,za,zb⟩ := mark_span hc pw hi
    ((gw _ (by decide)).trans ((gv _ (by decide)).trans ptr)) size
  have cm : CodeAt im (pc+60) clearCode := CodeAt.sub hc 15 3 (by decide)
  obtain ⟨t,rh,pt,_,gt,marks,mt⟩ := clear_run cm (nr+1) (by omega) markPad _ (by decide)
    (by omega) rfl z pz za zb
  rw [BitVec.add_assoc] at pt
  have g : RegsPreserved tableRegs s w :=
    (gu.trans gv (by decide) (by decide) : RegsPreserved tableRegs s v).trans gw
      (fun _ h => h) (by decide)
  have g' : RegsPreserved tableRegs w t := gz.trans gt (by decide) (by decide)
  rw [show 18+3*(nl+nr) = 2+5+3*(nl+1)+5+3*(nr+1) by omega]
  refine ⟨t,(((prep.trans left).trans lh).trans right).trans rh,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,?_,marks⟩
  · intro p out
    rw [mt,mz,mw,mv,mu]
    all_goals simp only [tableWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    all_goals tauto
  · intro j hj
    rw [mt,mz]; exact zero j hj
    simp only [List.mem_singleton,forall_eq]
    rw [tn (by omega)]; omega

theorem Heads.read (h : Heads s F nl 0) (hx : x < nl) :
    s.getMem (W (headPad+8+8*x)) = W (hd1 (withL F x)) ∧
    BatchMarkLinks s links (hd1 (withL F x)) (withL F x) := by
  have a := h x hx
  rw [wl_zero,show headPad+8*(x+1) = headPad+8+8*x by omega] at a
  have eq : (s.getMem (W (headPad+8+8*x))).toNat = hd1 (withL F x) := by
    cases e : withL F x <;> rw [e] at a
    · exact a
    · exact a.1
  rw [eq] at a
  exact ⟨by rw [← eq]; simp [W],a⟩

theorem tables_run (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (hi : i < 412) (h : Here s i) (cl : countAt s (stateAddr (2*i)) = nl)
    (cr : countAt s (stateAddr (2*i+1)) = nr) (ll : nl ≤ 20520) (lr : nr ≤ 20520)
    (slab : Slab s i eb cap false F) (bound : F.length ≤ 10260)
    (room : eb+24*F.length ≤ headPad)
    (valid : ∀ k < F.length, (F.getD k default).li < nl) :
    let cost := 28+3*(nl+nr)+12*F.length
    ∃ t, Steps im s cost cost t ∧ t.pc = pc+156 ∧ RegsPreserved tableRegs s t ∧
      MemEqOutside [(headPad,markPad+8*(nr+1))] s t ∧
      Heads t F nl 0 ∧ Wds t markPad (nr+1) (fun _ => 0) := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have ma : markPad = 0xf3e000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,prep,pu,gu,mu,zl,zr⟩ := clear_tables hc hp hi h cl cr ll lr
  have eq : Eqr s u 0 headPad := Eqr.of_out mu (by omega) (by simp [tableWrites]; omega)
  obtain ⟨v,setup,pv,gv,mv,v5,v6,v30,v31⟩ := link_span hc pu hi
    ((gu _ (by decide)).trans h.row) (n := F.length) (eb := eb)
    (by unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact slab.count)
    (by rw [W,eq _ (by omega) (by unfold stateAddr; omega)]; exact slab.ptr)
  have link : CodeAt im (pc+108) headsCode := CodeAt.sub hc 27 12 (by decide)
  have data := slab.data.move (t := v) (by
    rw [List.length_mapIdx]; exact fun p _ h => (mv _).trans (eq p (by omega) (by omega)))
  have init : Heads v F nl F.length := by
    intro x hx
    rw [wl_end,mv,W,zl (x+1) (by omega)]
    rfl
  obtain ⟨t,run,pt,gt,mt,done⟩ :=
    heads_loop link slab.align room bound ll valid _ le_rfl pv v5 v6 v30 v31 data init
  rw [BitVec.add_assoc] at pt
  have gs : RegsPreserved tableRegs s v := gu.trans gv (fun _ h => h) (fun _ h => h)
  dsimp only
  rw [show 28+3*(nl+nr)+12*F.length = 18+3*(nl+nr)+9+(12*F.length+1) by omega]
  refine ⟨t,(prep.trans setup).trans run,pt,gs.trans gt (fun _ h => h) (by decide),?_,done,?_⟩
  · intro p out
    rw [mt,mv,mu]
    all_goals
      simp only [headWrites,tableWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega
  · intro j hj
    rw [mt,mv]; exact zr j hj
    simp only [headWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    rw [tn (by omega)]; omega

theorem Queued.after_tables (h : Queued s i m tl tr a b) (g : RegsPreserved tableRegs s t)
    (mem : MemEqOutside [(headPad,markPad+8*(nr+1))] s t) : Queued t i m tl tr a b := by
  have hi := h.bounds.high
  have stop := h.bounds.stop
  have last := h.bounds.last
  have sep := h.bounds.sep
  have root := Setup.top_bounds.1
  have low := h.bounds.above
  have same : Eqr s t 0 headPad := Eqr.of_out mem (by decide) (by simp)
  have ha : headPad = 0xf00000 := rfl
  refine ⟨h.bounds,⟨(g _ (by decide)).trans h.here.id,(g _ (by decide)).trans h.here.row,
    (g _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),h.right.congr ?_,h.valid,
    (g _ (by decide)).trans h.slab,(g _ (by decide)).trans h.base,(g _ (by decide)).trans h.head,?_⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  intro x hx
  have read (z : Nat) (hz : z ≤ 2) :
      t.getHalfword (W (Packed.slot (d3.bucket i) x 1+z)) =
        s.getHalfword (W (Packed.slot (d3.bucket i) x 1+z)) := by
    rw [MachineState.getHalfword,MachineState.getHalfword,mem]
    simp only [List.mem_singleton,forall_eq,W,Packed.slot]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (h.buckets x hx).1,
    (congrArg BitVec.toNat (read 2 (by decide))).trans (h.buckets x hx).2.1,
    Chain.congr ?_ (h.buckets x hx).2.2⟩
  intro j hj
  exact fld_congr (n := b.1.es.length) (fun p _ h => same p (by omega) (by omega))
    (h.valid j (List.mem_filter.mp hj).1)

def tableBill (a b : Top.Child) (F : List PEnt) := 28+3*(a.1.es.length+b.1.es.length)+12*F.length

def tableArea (b : Top.Child) := [(headPad,markPad+8*(b.1.es.length+1))]

structure Indexed (s : MachineState) (i m cap start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop extends ForMarks s i m cap start F a b where
  heads : Heads s F a.1.es.length 0
  marks : Wds s markPad (b.1.es.length+1) (fun _ => 0)
  distinct : (F.map ixs).Nodup
  valid : ∀ j < F.length, (F.getD j default).ri < b.1.es.length

theorem ForMarks.tables (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (h : ForMarks s i m cap n F a b)
    (cl : countAt s (stateAddr (2*i)) = a.1.es.length)
    (cr : countAt s (stateAddr (2*i+1)) = b.1.es.length)
    (bound : cap ≤ 10260) (ll : a.1.es.length ≤ 20520) (lr : b.1.es.length ≤ 20520)
    (pairs : MoreI cap a.1.es.length b.1.es.length F st []) :
    ∃ t, Steps im s (tableBill a b F) (tableBill a b F) t ∧ t.pc = pc+156 ∧
      RegsPreserved tableRegs s t ∧ MemEqOutside (tableArea b) s t ∧
      Indexed t i m cap n F a b := by
  obtain ⟨tl,tr,q⟩ := h.queued
  have hi := q.bounds.high
  have sep := q.bounds.sep
  have last := q.bounds.last
  have root := Setup.top_bounds.1
  have room := h.room
  have ha : headPad = 0xf00000 := rfl
  have len := pairs.len
  have ok (j : Nat) (hj : j < F.length) :
      (F.getD j default).li < a.1.es.length ∧ (F.getD j default).ri < b.1.es.length :=
    (pairs.rng _ (List.mem_append_left _ (List.mem_map_of_mem (f := ixs) (getD_mem hj)))).2
  obtain ⟨t,run,pt,gt,mem,heads,marks⟩ :=
    tables_run hc hp hi q.here cl cr ll lr h.slab (by omega) (by omega) (fun j hj => (ok j hj).1)
  have eq : Eqr s t 0 headPad := Eqr.of_out mem (by decide) (by simp)
  refine ⟨t,run,pt,gt,mem,⟨⟨tl,tr,q.after_tables gt mem⟩,h.slab.below (by decide) (by omega) eq,
    h.fresh.move (fun p _ h => eq p (by omega) (by omega)),h.room,
    (eq 0x1008 (by decide) (by decide)).trans h.tree⟩,heads,marks,?_,fun j hj => (ok j hj).2⟩
  simpa using pairs.nodup

def indexedCode (leave root : BitVec 32) := childQueueCode leave root ++ tablesCode

theorem indexed_length (leave root : BitVec 32) : (indexedCode leave root).length = 405 := rfl

theorem indexed_link (hc : CodeAt im pc (indexedCode leave w)) :
    CodeAt im pc (childQueueCode leave w) ∧ CodeAt im (pc+1464) tablesCode :=
  Survive.Fold91.split_code hc

theorem Filled.index_tagged (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1620 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_link hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_tagged child sa hp il rows fit lc rc wf left right
  have eq := q.bounds.preserved mu
  have lo := q.bounds.first
  have cntL : countAt u (stateAddr (2*i)) = a.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact left.count
  have cntR : countAt u (stateAddr (2*i+1)) = b.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact right.count
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  obtain ⟨step,post⟩ := h.post
  obtain ⟨t,run,pt,gt,mt,done⟩ := marks.tables table pu cntL cntR bound
    (by have := left.room; omega) (by have := right.room; omega) (post.pairs.mono smallL smallR)
  rw [BitVec.add_assoc] at pt
  exact ⟨t,_,_,first.trans run,by omega,by omega,pt,
    gu.trans gt (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun p out => (mt p (fun _ h => out _ (List.mem_append_right _ h))).trans
      (mu p (fun _ h => out _ (List.mem_append_left _ h))),done,q.after_tables gt mt⟩

theorem Filled.index (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1620 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.index_tagged hc sa hp il rows fit smallL smallR room wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

end Heads
end Arrange

section RowsLoop
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt}
variable {y : Nat} {U J : List Nat} {remaining : Nat}

def rowArgs : List (BitVec 32) := [
  0x0084e583#32,0x00f29837#32,0x00f00337#32,0x00361293#32,
  0x005302b3#32,0x0002b283#32,0x00f3ecb7#32]

def rowMarks (on : Bool) :=
  rowArgs ++ [(if on then 0xfff00d93#32 else 0x00000d93#32)] ++ batchRowMarkCode

shrincs_block rowArgsB := symRun {} rowArgs 0x1000#64 7
shrincs_block rowOnB := symRun {} [0xfff00d93#32] 0x1000#64 1
shrincs_block rowOffB := symRun {} [0x00000d93#32] 0x1000#64 1

theorem row_args (hc : CodeAt im pc rowArgs) (hp : s.pc = pc)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+28 ∧
      RegsPreserved [.x5,.x6,.x11,.x16,.x25] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x11 = W eb ∧ t.getReg .x16 = W links ∧ t.getReg .x25 = W markPad ∧
      t.getReg .x5 = s.getMem (W (headPad+8+8*y)) := by
  have addr : (s.getReg .x12 <<< 3) + 0xf00000#64 = W (headPad+8+8*y) := by
    rw [idx,BitVec.add_comm]
    have shift : W (y+1) <<< 3 = W (8*(y+1)) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    rw [shift,show 0xf00000#64 = W headPad from rfl,W,bv_ofNat_add]
    congr 1; omega
  have run := symRun_reloc rowArgsB rfl hc s hp (by
    simp only [Result.obligs,rowArgsB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      evL _ 3 (by decide),addr,row,W,headPad,stateAddr,accessValid,rangeValid,MEMORY_BYTES,
      Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 28,SymState.regsPreserved rfl s _,fun _ => rfl,?_,rfl,rfl,?_⟩
  · change (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+8#64)) = _
    rw [row,W,bv_ofNat_add (stateAddr i) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W,UnOp.eval,LoadKind.fromWord]
  · simp only [SymState.toState_getReg,rowArgsB.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
    rw [addr]

theorem row_mode (on : Bool)
    (hc : CodeAt im pc [(if on then 0xfff00d93#32 else 0x00000d93#32)]) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ RegsPreserved [.x27] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x27 = (if on then -1#64 else 0#64) := by
  cases on
  · exact ⟨_,symRun_reloc rowOffB rfl hc s hp trivial,bv_reloc_pc0 pc 4,
      SymState.regsPreserved rfl s _,fun _ => rfl,rfl⟩
  · exact ⟨_,symRun_reloc rowOnB rfl hc s hp trivial,bv_reloc_pc0 pc 4,
      SymState.regsPreserved rfl s _,fun _ => rfl,rfl⟩

def markArea (n : Nat) := [(markPad,markPad+8*(n+1))]
def markRegs := [Reg.x5,.x6,.x7,.x11,.x16,.x25,.x27,.x28]

theorem row_marks (on : Bool) (hc : CodeAt im pc (rowMarks on)) (hp : s.pc = pc)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (space : BatchMarkSpace eb links markPad F.length (n+1))
    (right : ∀ j < F.length, (F.getD j default).ri < n) (distinct : (F.map ixs).Nodup)
    (head : s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)))
    (chain : BatchMarkLinks s links (hd1 (withL F y)) (withL F y))
    (data : Lws s eb (storedPairs F))
    (old : Wds s markPad (n+1) (if on then fun _ => 0 else mark (storedPairs F) (y+1))) :
    let c := 9+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc+104 ∧ RegsPreserved markRegs s t ∧
      MemEqOutside (markArea n) s t ∧ t.getReg .x25 = W markPad ∧
      Wds t markPad (n+1) (if on then mark (storedPairs F) (y+1) else fun _ => 0) := by
  have link : CodeAt im pc rowArgs := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 7 (by change _ ≤ 26; decide)
  obtain ⟨u,pre,pu,gu,mu,ue,ul,ub,uh⟩ := row_args link hp hi hy row idx ptr
  obtain ⟨v,set,pv,gv,mv,mask⟩ := row_mode on (CodeAt.sub hc 7 1 (by change _ ≤ 26; decide)) pu
  have eq (p : Word) : v.getMem p = s.getMem p := (mv p).trans (mu p)
  have st : BatchMarkAt v eb links markPad (storedPairs F) (withL (storedPairs F) (y+1)) on := by
    rw [stored_row]
    refine ⟨(gv _ (by decide)).trans (uh.trans head),(gv _ (by decide)).trans ue,
      (gv _ (by decide)).trans ul,(gv _ (by decide)).trans ub,mask,?_,links_keep chain (fun _ _ => eq _)⟩
    intro j hj
    unfold lw
    rw [eq]
    exact data j hj
  have len : (storedPairs F).length = F.length := List.length_map _
  have ok : ∀ j < (storedPairs F).length, ((storedPairs F).getD j default).ri < n+1 := by
    rw [len]
    intro j hj
    rw [stored_get hj]
    exact Nat.succ_lt_succ (right j hj)
  have link' : CodeAt im (pc+32) batchRowMarkCode := CodeAt.sub hc 8 18 (by change _ ≤ 26; decide)
  obtain ⟨t,run,pt,gt,_,words,mem⟩ := batch_row_marks link' (by rw [len]; exact space)
    ok (stored_distinct distinct) v (pv.trans (BitVec.add_assoc ..)) st
    (fun j hj => (eq _).trans (old j hj))
  rw [stored_row] at run
  have cost : 7+1+(18*(withL F y).length+1) = 9+18*(withL F y).length := by omega
  have all := (pre.trans set).trans run
  rw [cost] at all
  exact ⟨t,all,pt.trans (BitVec.add_assoc ..),(gu.trans gv (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h)).trans gt (by decide) (by decide),
    fun p h => (mem p h).trans (eq p),(gt _ (by decide)).trans st.base,words⟩

def rowsCode := batchLeftGateCode ++ [0x0080006f#32,0x2780006f#32] ++
  rowMarks true ++ [0x008c8c93#32] ++ batchLeftPrepareCode ++ batchLookupUseCode ++
  rowMarks false ++ batchLeftReloadCode ++ batchLeftAdvanceCode ++ [0xe71ff06f#32] ++
  batchUseMarkCode ++ batchFreshCode

theorem rows_length : rowsCode.length = 161 := rfl
shrincs_block skipExit := symRun {} [0x0080006f#32] 0x1000#64 1
shrincs_block leaveRows := symRun {} [0x2780006f#32] 0x1000#64 1
shrincs_block markInc := symRun {} [0x008c8c93#32] 0x1000#64 1

theorem row_enter (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+8) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+16 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc skipExit rfl (CodeAt.sub hc 2 1 (by decide)) s hp trivial,
    bv_reloc_off pc 8 4104 16 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_exit (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+12) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+644 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc leaveRows rfl (CodeAt.sub hc 3 1 (by decide)) s hp trivial,
    bv_reloc_off pc 12 4728 644 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_prepare (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+120)
    (addr : s.getReg .x25 = W markPad) (align : eb%8 = 0)
    (bound : eb+24*L.es.length ≤ MEMORY_BYTES) (valid : y < L.es.length)
    (base : s.getReg .x10 = W eb) (idx : s.getReg .x12 = W (y+1))
    (ents : EntsAt s eb (L.es.mapIdx (record tl))) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+156 ∧ t.getReg .x4 = W (eb+24*y) ∧
      t.getReg .x13 = nodeLo0 (L.at' y) ∧ t.getReg .x14 = nodeLo1 (L.at' y) ∧
      t.getReg .x25 = W (markPad+8) ∧ RegsPreserved [.x4,.x13,.x14,.x15,.x16,.x25] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have inc := symRun_reloc markInc rfl (CodeAt.sub hc 30 1 (by decide)) s hp trivial
  let v := markInc.res.st.toState s (markInc.res.pc.eval s + ((pc+120)-4096#64))
  have gv : RegsPreserved [.x25] s v := SymState.regsPreserved rfl s _
  have pv : v.pc = pc+124 := bv_reloc_off pc 120 4100 124 rfl
  let stored := PSt.tip (L.es.mapIdx (record tl))
  have len : stored.es.length = L.es.length := by simp [stored,PSt.es]
  have val : stored.at' y = L.at' y := by
    change ((L.es.mapIdx (record tl)).getD y default).v = (L.es.getD y default).v
    simp [List.getD_eq_getElem?_getD,valid,record]
  have call : CodeAt im (pc+124) batchLeftPrepareCode := CodeAt.sub hc 31 8 (by decide)
  obtain ⟨t,run,pt,a,b,c,g,m⟩ := batch_left_prepare_run call v pv stored align
    (by rw [len]; exact bound) (by rw [len]; exact valid) base idx ents
  rw [val] at b c
  refine ⟨t,inc.trans run,pt.trans (BitVec.add_assoc ..),a,b,c,?_,gv.trans g (by decide) (by decide),m⟩
  rw [g _ (by decide)]
  change s.getReg .x25+8#64 = _
  rw [addr]; rfl

theorem row_resume (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+372)
    (align : eb%8 = 0) (bound : eb+24*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = W eb) (idx : s.getReg .x12 = W (y+1))
    (chain : Chain 32 s eb (y::U)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc ∧
      t.getReg .x10 = W eb ∧ t.getReg .x12 = W (hd1 U) ∧
      Chain 32 t eb U ∧ RegsPreserved [.x10,.x12,.x15,.x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  refine batch_left_resume_run (entry := pc+372) (w := 0xe71ff06f)
    (off := BitVec.ofInt 21 (-400)) (CodeAt.sub hc 93 1 (by decide)) ?_ ?_ rfl ?_
    s hp U align bound base idx chain
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 94 6 (by decide)
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 100 1 (by decide)
  · rw [BitVec.add_assoc,BitVec.add_assoc]; exact BitVec.add_zero _

def plan (i k x cap : Nat) (a b : Top.Child) (F : List PEnt) (y : Nat) : FreshPlan :=
  ⟨i,k,x,y,d3.entry (2*i)+24*y,d3.entry (2*i+1),d3.entry i,candidates (d3.entry i),
    cap,markPad+8,a.1,b.1,F⟩

def rowArea (i cap : Nat) (F : List PEnt) (b : Top.Child) :=
  [(0x1000,0x1008),(0x1010,0x1060),(d3.entry i+24*F.length,d3.entry i+48*cap),
    (candidates (d3.entry i),candidates (d3.entry i)+8*cap)] ++ markArea b.1.es.length

structure RowInputs (orig : MachineState) (i m cap k x start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop extends Indexed orig i m cap start F a b where
  low : 2 ≤ i
  small : cap ≤ 10260
  leftSize : a.1.es.length ≤ 20520
  rightSize : b.1.es.length ≤ 20520
  join : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x)
  hdr : orig.getMem (W (stateAddr i+16)) = packHdr0 0 KIND_H_HT 3 x (k-1) 0 0
  merkle : ∀ j < a.1.es.length, InMerkle (a.1.at' j)

theorem RowInputs.geometry (h : RowInputs orig i m cap k x n F a b) :
    Bounds i m a b ∧ d3.entry i+48*cap ≤ 0x98ec00 ∧
      (candidates (d3.entry i)%8 = 0 ∧ 0xdb0000 ≤ candidates (d3.entry i) ∧
      candidates (d3.entry i)+8*cap ≤ 0xf00000) := by
  obtain ⟨_,_,u⟩ := h.queued
  have := u.bounds.sep
  have := u.bounds.last
  have := h.room
  have := Setup.top_bounds.1
  exact ⟨u.bounds,by omega,candidates_space h.slab.lo (by omega)⟩

theorem RowInputs.safe (h : RowInputs orig i m cap k x n F a b) (hy : y < a.1.es.length) :
    (plan i k x cap a b F y).Valid := by
  obtain ⟨g,bound,_,dst,last⟩ := h.geometry
  have := h.low
  have := h.leftSize
  have := h.rightSize
  have := h.slab.len
  have := h.slab.lo
  have := h.room
  have := g.first
  have := g.sep
  have := g.last
  have := g.left
  have := Setup.top_bounds.1
  refine ⟨g.high,by simp only [plan]; omega,h.join,?_,?_,?_,?_,⟨h.slab.align,h.slab.lo,?_⟩,?_,?_⟩
  all_goals
    simp only [plan,FreshPlan.free,FreshPlan.stop,FreshPlan.destEnd,MEMORY_BYTES,markPad]
  all_goals first | exact ⟨g.right,by omega⟩ | omega

theorem RowInputs.space (h : RowInputs orig i m cap k x n F a b) :
    BatchMarkSpace (d3.entry i) links markPad F.length (b.1.es.length+1) := by
  have := h.geometry.2.1
  have := h.small
  have := h.slab.len
  have := h.rightSize
  refine ⟨h.slab.align,by decide,by decide,?_,?_,?_,?_,?_⟩
  all_goals simp only [MEMORY_BYTES,links,markPad]; omega

structure RowReads (s : MachineState) (i m k x : Nat) (F : List PEnt) (a b : Top.Child) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : ∃ tl, LeftList s (2*i) tl a
  right : ∀ j < b.1.es.length, Val s (d3.entry (2*i+1)+24*j) (b.1.at' j)
  buckets : BatchBuckets s (d3.bucket i) m (d3.entry (2*i+1)) b.1 b.2.2
  tree : s.getMem 0x1008 = 0
  hdr : s.getMem (W (stateAddr i+16)) = packHdr0 0 KIND_H_HT 3 x (k-1) 0 0
  data : Lws s (d3.entry i) (storedPairs F)
  heads : ∀ y < a.1.es.length, s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)) ∧
    BatchMarkLinks s links (hd1 (withL F y)) (withL F y)

theorem stored_value (data : EntsAt s eb (L.es.mapIdx (record tl))) (hy : y < L.es.length) :
    Val s (eb+24*y) (L.at' y) := by
  have val := (data y (by simpa using hy)).1
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hy,record,PSt.at'] using val

theorem stored_fields (data : Marked s eb (F.mapIdx (record false))) :
    Lws s eb (storedPairs F) := by
  have e : F.mapIdx (record false) = storedPairs F := by
    apply List.ext_getElem
    · simp [storedPairs]
    · intros
      simp [storedPairs,record]
  rw [← e]
  exact data.1.lws

theorem RowInputs.regions (h : RowInputs orig i m cap k x n F a b)
    (mem : MemEqOutside (rowArea i cap F b) orig s) :
    Eqr orig s 0x40000 0x60000 ∧ Eqr orig s (d3.entry i) (d3.entry i+24*F.length) ∧
    Eqr orig s (d3.entry (2*i)) 0xdb0000 ∧ Eqr orig s headPad markPad ∧
    s.getMem 0x1008 = 0 := by
  obtain ⟨g,bound,_,dst,last⟩ := h.geometry
  have := h.slab.lo
  have := h.slab.len
  have := h.room
  have := g.first
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by unfold MEMORY_BYTES; omega)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad,headPad]; omega
  · rw [mem,h.tree]
    simp [rowArea,markArea,markPad]; omega

theorem RowInputs.read (h : RowInputs orig i m cap k x n F a b)
    (mem : MemEqOutside (rowArea i cap F b) orig s) : RowReads s i m k x F a b := by
  obtain ⟨tl,tr,d⟩ := h.queued
  obtain ⟨rows,old,lists,tables,tree⟩ := h.regions mem
  have hi := d.bounds.high
  have sep := d.bounds.sep
  have last := d.bounds.last
  have root := Setup.top_bounds.1
  have left := d.left.move (t := s) (fun p l r => lists p l (by omega))
  have right := d.right.congr (t := s) (by
    rw [List.length_mapIdx]; exact fun p l h => lists p (by omega) (by omega))
  refine ⟨?_,row_move hi d.row rows,⟨tl,left⟩,fun j hj => stored_value right hj,?_,tree,?_,
    stored_fields (h.slab.data.move (by rw [List.length_mapIdx]; exact old)),?_⟩
  · rw [rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact h.slab.ptr
  · intro j hj
    have low := d.bounds.above
    have stop := d.bounds.stop
    have read (z : Nat) (hz : z ≤ 2) :
        s.getHalfword (W (Packed.slot (d3.bucket i) j 1+z)) =
          orig.getHalfword (W (Packed.slot (d3.bucket i) j 1+z)) := by
      rw [MachineState.getHalfword,MachineState.getHalfword,mem]
      have := h.geometry.2.1
      have := h.geometry.2.2.2.1
      simp only [rowArea,markArea,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,List.cons_append,List.nil_append,W,Packed.slot,markPad]
      rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
      omega
    refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (d.buckets j hj).1,
      (congrArg BitVec.toNat (read 2 (by decide))).trans (d.buckets j hj).2.1,
      Chain.congr ?_ (d.buckets j hj).2.2⟩
    intro z hz
    exact fld_congr (n := b.1.es.length) (fun p l r => lists p (by omega) (by omega))
      (d.valid z (List.mem_filter.mp hz).1)
  · rw [rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact h.hdr
  · intro y hy
    obtain ⟨hd,chain⟩ := h.heads.read hy
    have := h.leftSize
    have := h.small
    have := h.slab.len
    simp only [headPad,markPad] at tables ⊢
    refine ⟨(tables _ (by omega) (by omega)).trans hd,links_keep chain ?_⟩
    intro j hj
    have := (mem_withL.mp hj).1
    exact tables (0xf29000+8*j) (by omega) (by omega)

structure RowLive (orig : MachineState) (pc : Word) (i cap : Nat) (F : List PEnt)
    (b : Top.Child) (s : MachineState) (remaining : Nat) (es : List PEnt) (J : List Nat) : Prop where
  here : Here s i
  stack : s.getReg .x2 = orig.getReg .x2
  left : s.getReg .x3 = W (d3.entry (2*i))
  right : s.getReg .x19 = W (d3.entry (2*i+1))
  side : s.getReg .x17 = 0
  radix : s.getReg .x23 = 135
  branch : s.getReg .x30 &&& ~~~1#64 = pc+436
  target : s.getReg .x31 &&& ~~~1#64 = pc+404
  room : J.length+remaining ≤ cap
  size : es.length ≤ F.length+J.length
  pre : F <+: es
  data : Marked s (d3.entry i) (es.mapIdx (record false))
  count : s.getReg .x20 = W es.length
  next : s.getReg .x21 = W (d3.entry i+24*es.length)
  dst : s.getReg .x22 = W (candidates (d3.entry i)+8*J.length)
  arr : Arr s (candidates (d3.entry i)) J
  mem : MemEqOutside (rowArea i cap F b) orig s

structure RowGate (orig : MachineState) (pc : Word) (i cap : Nat) (F : List PEnt)
    (a b : Top.Child) (s : MachineState) (U : List Nat) (remaining : Nat) (es : List PEnt)
    (J : List Nat) : Prop extends RowLive orig pc i cap F b s remaining es J where
  tail : U <:+ a.2.2
  base : s.getReg .x10 = W (d3.entry (2*i))
  zero : Wds s markPad (b.1.es.length+1) (fun _ => 0)

def rowTemp := [Reg.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x25,.x27,.x28,.x29]

theorem RowLive.move (h : RowLive orig pc i cap F b s remaining es J)
    (d : RowInputs orig i m cap k x n F a b) {rs : List Reg}
    (g : RegsPreserved rs s t) (sub : rs ⊆ rowTemp)
    (mem : MemEqOutside (markArea b.1.es.length) s t) :
    RowLive orig pc i cap F b t remaining es J := by
  have keep : RegsPreserved rowTemp s t := fun r hr => g _ (fun h => hr (sub h))
  have := h.room
  have := h.size
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨h.here.keep keep (by decide),(keep _ (by decide)).trans h.stack,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,
    (keep _ (by decide)).trans h.side,(keep _ (by decide)).trans h.radix,
    by rw [keep _ (by decide),h.branch],by rw [keep _ (by decide),h.target],
    h.room,h.size,h.pre,h.data.move ?_,(keep _ (by decide)).trans h.count,
    (keep _ (by decide)).trans h.next,(keep _ (by decide)).trans h.dst,?_,?_⟩
  · rw [List.length_mapIdx]
    apply Eqr.of_out mem (by omega)
    simp [markArea,markPad]; omega
  · exact h.arr.out mem (by omega) (.inl (by unfold markPad; omega))
  · exact fun p hp => (mem p (fun _ hx => hp _ (List.mem_append_right _ hx))).trans (h.mem p hp)

theorem RowGate.same (d : RowInputs orig i m cap k x n F a b)
    (g : RegsPreserved [] s t) (mem : ∀ p, t.getMem p = s.getMem p)
    (h : RowGate orig pc i cap F a b s U remaining es J) :
    RowGate orig pc i cap F a b t U remaining es J :=
  ⟨h.toRowLive.move d g (by decide) (fun p _ => mem p),h.tail,(g _ (by decide)).trans h.base,
    fun j hj => (mem _).trans (h.zero j hj)⟩

theorem suffix_chain (chain : Chain 32 s eb J) (tail : U <:+ J) : Chain 32 s eb U := by
  obtain ⟨xs,rfl⟩ := tail
  induction xs with
  | nil => exact chain
  | cons _ _ ih => exact ih chain.2

def enabled (s : MachineState) (F : List PEnt) (b : Top.Child) (y : Nat) :=
  Wds s markPad (b.1.es.length+1) (mark (storedPairs F) (y+1))

theorem RowGate.prepare (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+8)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowGate orig pc i cap F a b s (y::U) remaining es J)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) :
    let c := 19+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc+156 ∧ RowLive orig pc i cap F b t remaining es J ∧
      t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W remaining ∧ t.getReg .x4 = W (d3.entry (2*i)+24*y) ∧
      t.getReg .x13 = nodeLo0 (a.1.at' y) ∧ t.getReg .x14 = nodeLo1 (a.1.at' y) ∧
      t.getReg .x25 = W (markPad+8) ∧ enabled t F b y := by
  obtain ⟨u,go,pu,gu,mu⟩ := row_enter hc hp
  have hu := RowGate.same d gu mu h
  have hidx := (gu _ (by decide : Reg.x12 ∉ ([] : List Reg))).trans idx
  have read := d.read hu.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (hu.tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have on : CodeAt im (pc+16) (rowMarks true) := CodeAt.sub hc 4 26 (by decide)
  obtain ⟨v,set,pv,gv,mv,addr,words⟩ := row_marks true on pu g.high (by omega)
    hu.here.row hidx read.ptr d.space d.valid d.distinct hd chain read.data hu.zero
  have hv := hu.toRowLive.move d gv (by decide) mv
  obtain ⟨tl',left'⟩ := (d.read hv.mem).left
  have bound : d3.entry (2*i)+24*a.1.es.length ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  have vi := (gv _ (by decide)).trans hidx
  obtain ⟨t,load,pt,base,lo,hi,pad,gt,mt⟩ := row_prepare hc (pv.trans (BitVec.add_assoc ..))
    addr g.left bound valid ((gv _ (by decide)).trans hu.base) vi left'.data
  have all := (go.trans set).trans load
  rw [show 1+(9+18*(withL F y).length)+9 = 19+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,hv.move d gt (by decide) (fun p _ => mt p),(gt _ (by decide)).trans vi,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ((gu _ (by decide)).trans quota)),
    base,lo,hi,pad,fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.resume (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+268)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) (old : enabled s F b y) :
    let c := 17+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc ∧ BatchLeftAt (RowGate orig pc i cap F a b) t U remaining es J := by
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have off : CodeAt im (pc+268) (rowMarks false) := CodeAt.sub hc 67 26 (by decide)
  obtain ⟨u,set,pu,gu,mu,_,words⟩ := row_marks false off hp g.high (by omega)
    h.here.row idx read.ptr d.space d.valid d.distinct hd chain read.data old
  have hu := h.move d gu (by decide) mu
  obtain ⟨tl',left'⟩ := (d.read hu.mem).left
  have bound : d3.entry (2*i)+24*(y+1) ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  obtain ⟨t,go,pt,base,head,_,gt,mt⟩ := row_resume hc (pu.trans (BitVec.add_assoc ..)) g.left
    bound hu.left ((gu _ (by decide)).trans idx) (suffix_chain left'.chain tail)
  have all := set.trans go
  rw [show 9+18*(withL F y).length+8 = 17+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,head,(gt _ (by decide)).trans ((gu _ (by decide)).trans quota),
    hu.move d gt (by decide) (fun p _ => mt p),(List.suffix_cons _ _).trans tail,base,
    fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.advance (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pc i cap F b s remaining es J) (old : enabled s F b y)
    {es' : List PEnt} {J' Y : List Nat} {remaining' : Nat}
    (room : J'.length+remaining' ≤ cap) (size : es'.length ≤ F.length+J'.length)
    (p : Growing (plan i k x cap a b F y) s t es')
    (cur : BatchUseAt (pc+404) (candidates (d3.entry i)) (d3.entry (2*i+1)) y remaining' J' Y t) :
    RowLive orig pc i cap F b t remaining' es' J' ∧ enabled t F b y := by
  have g := p.regs
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have := d.rightSize
  have len : es'.length ≤ F.length+cap := p.len
  refine ⟨⟨h.here.keep g (by decide),(g _ (by decide)).trans h.stack,(g _ (by decide)).trans h.left,
    cur.slab,(g _ (by decide)).trans h.side,(g _ (by decide)).trans h.radix,
    by rw [g _ (by decide),h.branch],cur.target,room,size,p.prefixList,p.data,p.count,p.next,
    cur.cursor,cur.array,?_⟩,?_⟩
  · intro j out
    refine (p.mem j ?_).trans (h.mem j out)
    simp only [rowArea,markArea,List.cons_append,List.nil_append,useArea,plan,
      FreshPlan.destEnd,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out ⊢
    omega
  · intro j hj
    refine (p.mem _ ?_).trans (old j hj)
    unfold markPad
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [useArea,plan,FreshPlan.destEnd,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    omega

theorem RowLive.scan_counted (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+156)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (lo : s.getReg .x13 = nodeLo0 (a.1.at' y)) (hi : s.getReg .x14 = nodeLo1 (a.1.at' y))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (29+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc+268 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pc i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  obtain ⟨_,_,u⟩ := d.queued
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  let D := plan i k x cap a b F y
  have source : D.Source s (pc+436) := by
    refine ⟨h.here,read.tree,read.hdr,base,h.radix,stored_value left.data valid,
      read.right,pad,h.branch,?_⟩
    intro j hj
    change s.getMem (W (markPad+8+8*j)) = W (mark F y j)
    rw [show markPad+8+8*j = markPad+8*(j+1) by omega,← stored_mark F y j]
    exact old (j+1) (Nat.succ_lt_succ hj)
  have init : Growing D s s es :=
    ⟨h.pre,show es.length ≤ F.length+cap by have := h.room; have := h.size; omega,
      h.count,h.next,h.data,fun _ _ => rfl,fun _ _ => rfl⟩
  have lookup : CodeAt im (pc+156) batchLookupUseCode := CodeAt.sub hc 39 28 (by decide)
  have marks : CodeAt im (pc+404) batchUseMarkCode := CodeAt.sub hc 101 8 (by decide)
  have fresh : CodeAt im (pc+436) batchFreshCode := CodeAt.sub hc 109 52 (by decide)
  have even : (pc+156+72) &&& ~~~1#64 = pc+156+72 := by
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.add_assoc,BitVec.toNat_add]
    change (pc.toNat+228)%2^64%2 = 0; omega
  have g := u.bounds
  have bound : d3.bucket i+8*m ≤ MEMORY_BYTES := by have := g.stop; unfold MEMORY_BYTES; omega
  have run := scan_run_counted lookup marks fresh even (d.safe valid) source ends (by change (markPad+8)%8 = 0; decide)
    d.geometry.2.2.1 g.positive g.le g.align bound b.2.2 u.valid remaining J es hp h.room h.size read.row
    h.side read.buckets (.inl (d.merkle y valid)) lo hi h.dst h.right idx quota h.target h.arr init
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only [plan] at run
  refine run.mono (by omega) ?_
  rintro t z c calls _ ⟨paid,pt,size,grow,len,cur⟩
  change z.2.length = J.length+min remaining Y.length at len
  rw [show remaining-min remaining Y.length = remaining-Y.length by omega] at cur
  obtain ⟨live,keep⟩ := h.advance d old (by have := h.room; omega) size grow cur
  exact ⟨paid,pt.trans (BitVec.add_assoc ..),len,live,cur.left,cur.count,keep⟩

theorem RowLive.scan (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+156)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (lo : s.getReg .x13 = nodeLo0 (a.1.at' y)) (hi : s.getReg .x14 = nodeLo1 (a.1.at' y))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (29+74*min remaining Y.length) fun t z _ _ =>
        t.pc = pc+268 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pc i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  exact (h.scan_counted hc hp d ends tail idx quota base lo hi pad old).mono le_rfl
    (fun _ _ _ _ _ p => p.2)

theorem RowGate.step_counted (hc : CodeAt im pc rowsCode)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pc i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (65+36*(withL F y).length+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pc i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  obtain ⟨u,pre,pu,live,idx,quota,base,lo,hi,pad,old⟩ :=
    h.state.prepare hc hp d h.head h.quota
  have run := live.scan_counted hc pu d ends h.state.tail idx quota base lo hi pad old
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only
  rw [show 65+36*(withL F y).length+74*min remaining Y.length =
    (19+18*(withL F y).length)+(29+74*min remaining Y.length+(17+18*(withL F y).length)) by omega]
  apply Amt.steps pre le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,len,done,vx,vq,words⟩
  obtain ⟨t,post,pt,next⟩ := done.resume hc pv d h.state.tail vx vq words
  change c ≤ 29+74*min remaining Y.length at cost
  rw [show 29+74*min remaining Y.length+(17+18*(withL F y).length)-c =
    (17+18*(withL F y).length)+(29+74*min remaining Y.length-c) by omega]
  exact Amt.steps post le_rfl le_rfl (Amt.pure ⟨paid,pt,len,next⟩)

theorem RowGate.step (hc : CodeAt im pc rowsCode)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pc i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (65+36*(withL F y).length+74*min remaining Y.length) fun t z _ _ =>
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pc i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  exact (RowGate.step_counted hc d ends hp h).mono le_rfl (fun _ _ _ _ _ p => p.2)

def rowsBill (a : Top.Child) (cap : Nat) (F : List PEnt) :=
  3+67*a.2.2.length+36*F.length+74*cap

theorem rows_run_counted (hc : CodeAt im pc rowsCode) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pc i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBill a cap F)
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+644 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pc i cap F b t quota z.1 z.2 := by
  obtain ⟨_,_,u⟩ := d.queued
  have gate : CodeAt im pc batchLeftGateCode := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 2 (by decide)
  have run := batchLeftMeter (htCtx 3 0 ends) k x m a.1 b.1 F b.2.2
    (fun y => 65+36*(withL F y).length) 74 (RowGate orig pc i cap F a b)
    (fun _ _ _ _ _ _ => RowGate.same d)
    true (fun _ _ _ _ _ _ _ => RowGate.step_counted hc d ends) gate a.2.2
    (fun y hy => by have := u.left.valid y hy; have := d.leftSize; omega)
    cap (by have := d.small; omega) F [] s hp h
  have budget := batch_left_budget (F := F) u.left.distinct 65 36 74 cap
    (pairsP m a.1 b.1 a.2.2 b.2.2).length
  simp only [← Nat.add_assoc] at run
  have inv := batch_use_indices (htCtx 3 0 ends) k x m cap a.1 b.1 a.2.2 b.2.2 F
    d.distinct u.left.distinct nd
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  unfold rowsBill
  refine Amt.bind (Wk.Amt.inv run inv) (by omega) ?_
  rintro v z c calls cost ⟨⟨paid,pv,_,tail,_,gate⟩,distinct,valid,_⟩
  obtain ⟨t,exit,pt,gt,mt⟩ := row_exit hc pv
  have done := RowGate.same d gt mt gate.state
  have le : 1 ≤ 3+67*a.2.2.length+36*F.length+74*cap-c := by omega
  rw [show 3+67*a.2.2.length+36*F.length+74*cap-c =
    1+(3+67*a.2.2.length+36*F.length+74*cap-c-1) by omega]
  exact Amt.steps exit le_rfl le_rfl (Amt.pure ⟨paid.trans (min_le_left ..),pt,distinct,valid,_,done.toRowLive⟩)

theorem rows_run (hc : CodeAt im pc rowsCode) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pc i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBill a cap F)
      fun t z _ _ => t.pc = pc+644 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pc i cap F b t quota z.1 z.2 := by
  exact (rows_run_counted hc hp d ends h nd).mono le_rfl (fun _ _ _ _ _ p => p.2)

def rowsSetup : List (BitVec 32) := [
  0x000a8193#32,0x00050993#32,0x000a8513#32,0x000c0613#32,0x00000893#32,
  0x08700b93#32,0x0004ed03#32,0x0184ea03#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30b37#32,0x006b0b33#32,
  0x001a1313#32,0x01430333#32,0x00331313#32,0x006a8ab3#32,
  0x00400fef#32,0x1bcf8f13#32,0x19cf8f93#32]


shrincs_block rowLoad := symRun {} (rowsSetup.take 9) 0x1000#64 9
shrincs_block rowPtrs := symRun {} ((rowsSetup.drop 9).take 8) 0x1000#64 8
shrincs_block rowTargets := symRun {} (rowsSetup.drop 18) 0x1000#64 2

theorem row_load (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap)
    (count : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧
      RegsPreserved [.x3,.x10,.x12,.x17,.x19,.x20,.x21,.x23,.x26] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x3 = s.getReg .x21 ∧
      t.getReg .x19 = s.getReg .x10 ∧ t.getReg .x10 = s.getReg .x21 ∧
      t.getReg .x12 = s.getReg .x24 ∧ t.getReg .x17 = 0 ∧ t.getReg .x23 = 135 ∧
      t.getReg .x26 = W cap ∧ t.getReg .x20 = W n ∧ t.getReg .x21 = W eb := by
  have link : CodeAt im pc (rowsSetup.take 9) := by simpa using CodeAt.sub hc 0 9 (by decide)
  have run := symRun_reloc rowLoad rfl link s hp (by
    simp only [Result.obligs,rowLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,fun _ => rfl,
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,rowLoad.res,RegFile.get,E.eval,BinOp.eval,
    row,W,bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24]
  all_goals
    first | rw [← limit] | rw [← count,countAt] | rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem row_ptrs (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc+36)
    (count : s.getReg .x20 = W n) (ptr : s.getReg .x21 = W eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+68 ∧ RegsPreserved [.x6,.x21,.x22] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x22 = W (candidates eb) ∧
      t.getReg .x21 = W (eb+24*n) := by
  have run := symRun_reloc rowPtrs rfl (CodeAt.sub hc 9 8 (by decide)) s hp trivial
  refine ⟨_,run,bv_reloc_off pc 36 4128 68 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · refine Eq.trans ?_ (candidate_index _ ptr bound)
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,BinOp.eval]
    exact BitVec.add_comm _ _
  · have sh (a : Nat) : W a <<< 3 = W (8*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    have twice (a : Nat) : W a <<< 1 = W (2*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),count,ptr,twice]
    rw [show W (2*n) + W n = W (2*n+n) from bv_ofNat_add _ _,sh,W,bv_ofNat_add]
    congr 1; omega

theorem row_targets (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc+68) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+80 ∧ RegsPreserved [.x30,.x31] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x30 &&& ~~~1#64 = pc+80+436 ∧
      t.getReg .x31 &&& ~~~1#64 = pc+80+404 := by
  let v := (s.setReg .x31 (s.pc+4)).setPC (pc+72)
  have hf : fetch im s = some (.base (.JAL .x31 4)) := (CodeAt.fetch_at hc 17 _ rfl s hp).trans rfl
  have step : ordinaryStep s (.base (.JAL .x31 4)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,hp,BitVec.add_assoc]
    rfl
  have go : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have gv : RegsPreserved [.x31] s v :=
    setReg_regsPreserved (clob := [.x31]) (rd := .x31) (by decide) s (s.pc+4)
  have run := symRun_reloc rowTargets rfl (CodeAt.sub hc 18 2 (by decide)) v rfl trivial
  have g : RegsPreserved [.x30,.x31] v
      (rowTargets.res.st.toState v (rowTargets.res.pc.eval v + ((pc+72)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,go.trans run,bv_reloc_off pc 72 4104 80 rfl,gv.trans g (by decide) (fun _ x => x),
    fun _ => rfl,?_,?_⟩
  · change (s.pc+4+444#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+516)%2^64%2=0; omega
  · change (s.pc+4+412#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+484)%2^64%2=0; omega

theorem RowInputs.setup (hc : CodeAt im pc rowsSetup) (hp : orig.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) :
    ∃ t, Steps im orig 20 20 t ∧ t.pc = pc+80 ∧
      BatchLeftAt (RowGate orig (pc+80) i cap F a b) t a.2.2 cap F [] := by
  obtain ⟨_,_,u⟩ := d.queued
  obtain ⟨w,load,pw,gw,mw,left,right,base,idx,side,rad,quota,count,ptr⟩ :=
    row_load hc hp u.bounds.high u.here.row d.slab.limit d.slab.count d.slab.ptr
  have bound : d3.entry i < MEMORY_BYTES := by
    have := d.geometry.2.1
    unfold MEMORY_BYTES; omega
  obtain ⟨v,ptrs,pv,gv,mv,dst,next⟩ := row_ptrs hc pw count ptr bound
  obtain ⟨t,targets,pt,gt,mt,branch,target⟩ := row_targets hc pv
  have same (j : Word) : t.getMem j = orig.getMem j := (mt j).trans ((mv j).trans (mw j))
  have g : RegsPreserved [.x6,.x21,.x22,.x30,.x31] w t := gv.trans gt (by decide) (by decide)
  refine ⟨t,(load.trans ptrs).trans targets,pt,(g _ (by decide)).trans (idx.trans u.head),
    (g _ (by decide)).trans quota,⟨(u.here.keep gw (by decide)).keep g (by decide),
    (g _ (by decide)).trans (gw _ (by decide)),(g _ (by decide)).trans (left.trans u.base),
    (g _ (by decide)).trans (right.trans u.slab),(g _ (by decide)).trans side,
    (g _ (by decide)).trans rad,branch,target,by simp,by simp,List.prefix_rfl,
    d.slab.data.move (fun _ _ _ => same _),(g _ (by decide)).trans count,
    (gt _ (by decide)).trans next,(gt _ (by decide)).trans dst,?_,fun p _ => same p⟩,
    List.suffix_refl _,(g _ (by decide)).trans (base.trans u.base),
    fun j hj => (same _).trans (d.marks j hj)⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero _ hj)

def rowResult (i : Nat) := [(stateAddr i+24,stateAddr i+40)]

def publishCode : List (BitVec 32) :=
  [0x0184e303#32,0x02031313#32,0x01430333#32,0x0064bc23#32,0x0364b023#32]

def fullCount (s : MachineState) (i : Nat) :=
  (extractWord32 (s.getMem (W (stateAddr i+24))) 1).toNat

shrincs_block publishB := symRun {} publishCode 0x1000#64 5

theorem packed_counts (hn : n < 65536) (hm : m < 65536) :
    (extractWord32 ((W m <<< 32)+W n) 0).toNat = n ∧
    (extractWord32 ((W m <<< 32)+W n) 1).toNat = m := by
  simp [extractWord32,W,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem publish_counts (hc : CodeAt im pc publishCode) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (prefixLen : countAt s (stateAddr i) = m) (short : m < 65536)
    (count : s.getReg .x20 = W n) (small : n < 65536) (dst : s.getReg .x22 = W j) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ RegsPreserved [.x6] s t ∧
      MemEqOutside (rowResult i) s t ∧ countAt t (stateAddr i) = n ∧
      fullCount t i = m ∧ t.getMem (W (stateAddr i+32)) = W j := by
  have run := symRun_reloc publishB rfl hc s hp (by
    simp only [Result.obligs,publishB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := publishB.res.st.toState s (publishB.res.pc.eval s + (pc-4096#64))
  have sz : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+24#64)) = W m := by
    rw [row,W,bv_ofNat_add (stateAddr i) 24,← prefixLen,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  have mem (p : Word) : t.getMem p =
      if p = W (stateAddr i+32) then W j else if p = W (stateAddr i+24) then
        (W m <<< 32)+W n else s.getMem p := by
    simp only [t,SymState.toState_getMem,publishB.res,memEval,Addr.eval,E.eval,evA,
      evL _ 32 (by decide),sz,count,dst]
    rw [row,W,bv_ofNat_add (stateAddr i) 32,bv_ofNat_add (stateAddr i) 24]
  have ne : W (stateAddr i+24) ≠ W (stateAddr i+32) := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp only [W,BitVec.toNat_ofNat,stateAddr] at z; omega
  refine ⟨t,run,bv_reloc_pc0 pc 20,SymState.regsPreserved rfl s _,?_,?_,?_,by rw [mem,if_pos rfl]⟩
  · intro p out
    simp only [rowResult,List.mem_singleton,forall_eq] at out
    rw [mem]
    split_ifs <;> first | rfl | (subst p; unfold W at out; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at out; omega)
  · rw [countAt,mem,if_neg ne,if_pos rfl]
    exact (packed_counts small short).1
  · rw [fullCount,mem,if_neg ne,if_pos rfl]
    exact (packed_counts small short).2

def useCode := rowsSetup ++ rowsCode ++ publishCode
theorem use_length : useCode.length = 186 := rfl

def useWrites (i cap : Nat) (F : List PEnt) (b : Top.Child) :=
  rowArea i cap F b ++ rowResult i

structure RowDone (orig t : MachineState) (i cap start : Nat) (F : List PEnt)
    (b : Top.Child) (es : List PEnt) (J : List Nat) : Prop where
  stack : t.getReg .x2 = orig.getReg .x2
  here : Here t i
  full : fullCount t i = F.length
  pre : F <+: es
  links : clearFrom t (d3.entry i) start F.length
  waiting : Waiting t i cap false es (loneP es J)
  mem : MemEqOutside (useWrites i cap F b) orig t

theorem RowLive.finish {base : Word} (hc : CodeAt im base publishCode) (hp : s.pc = base)
    (d : RowInputs orig i m cap k x n F a b) (h : RowLive orig pc i cap F b s remaining es J)
    (nd : J.Nodup) (valid : ∀ j ∈ J, j < es.length) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = base+20 ∧ RowDone orig t i cap n F b es J := by
  have := d.slab.len
  have := d.small
  have := h.room
  have := h.size
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have hi := g.high
  have lo := d.slab.lo
  have hm : MEMORY_BYTES = 2^24 := rfl
  have before : countAt s (stateAddr i) = F.length := by
    unfold countAt
    rw [(d.regions h.mem).1 _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
    exact d.slab.count
  obtain ⟨t,run,pt,gt,mem,cnt,full,endJ⟩ :=
    publish_counts hc hp hi h.here.row before (by omega) h.count (by omega) h.dst
  have read := d.read h.mem
  have eq : Eqr s t 0x700000 0xf00000 :=
    Eqr.of_out mem (by decide) (by simp [rowResult,stateAddr]; omega)
  have old := (d.regions h.mem).2.1
  refine ⟨t,run,pt,(gt _ (by decide)).trans h.stack,h.here.keep gt (by decide),full,h.pre,
    d.fresh.move ?_,⟨?_,cnt,h.data.move ?_,?_,by omega,
      J,nd,valid,by omega,rfl,?_,endJ⟩,?_⟩
  · intro j l r
    exact (eq j (by omega) (by omega)).trans (old j l r)
  · rw [mem]; exact read.ptr
    simp only [rowResult,List.mem_singleton,forall_eq,W]
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    omega
  · rw [List.length_mapIdx]
    exact fun j l r => eq j (by omega) (by omega)
  · rw [Setup.top_bounds.1]; omega
  · exact fun j hj => (eq _ (by omega) (by omega)).trans (h.arr j hj)
  · exact fun p out => (mem p (fun _ z => out _ (List.mem_append_right _ z))).trans
      (h.mem p (fun _ z => out _ (List.mem_append_left _ z)))

theorem use_run_counted (hc : CodeAt im pc useCode) (hp : s.pc = pc)
    (d : RowInputs s i m cap k x n F a b) (ends : List (List Node)) (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (20+(rowsBill a cap F+5))
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+744 ∧ RowDone s t i cap n F b z.1 z.2 := by
  have setup : CodeAt im pc rowsSetup := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 20 (by decide)
  have body : CodeAt im (pc+80) rowsCode := CodeAt.sub hc 20 161 (by decide)
  have stores : CodeAt im (pc+724) publishCode := CodeAt.sub hc 181 5 (by decide)
  obtain ⟨u,go,pu,gate⟩ := d.setup setup hp
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind (rows_run_counted body pu d ends gate nd) (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,distinct,valid,quota,h⟩
  obtain ⟨t,save,pt,done⟩ := h.finish stores (pv.trans (BitVec.add_assoc ..)) d distinct valid
  rw [show rowsBill a cap F+5-c = 5+(rowsBill a cap F-c) by omega]
  exact Amt.steps save le_rfl le_rfl (Amt.pure ⟨paid,pt.trans (BitVec.add_assoc ..),done⟩)

theorem use_run (hc : CodeAt im pc useCode) (hp : s.pc = pc)
    (d : RowInputs s i m cap k x n F a b) (ends : List (List Node)) (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (20+(rowsBill a cap F+5))
      fun t z _ _ => t.pc = pc+744 ∧ RowDone s t i cap n F b z.1 z.2 := by
  exact (use_run_counted hc hp d ends nd).mono le_rfl (fun _ _ _ _ _ p => p.2)

/-! ### K6R/K13R: one shared keygen row-mark body and one shared left-entry load/reduce body (idea: RKursatV,
submission 0ba8e4cd, #6 and #13)
The keygen copy of the rows code calls one body (`rowArgs`, the mark loop, `jalr x0,0(x1)`) from two sites; the
shared `RowLive`/`RowGate` keep their offsets through a virtual base 172 bytes below the rows code.  K13R: the
rows and the bucket build call `leftBodyK` (`batchLeftPrepareCode ++ indexCode ++ jalr`) at the schedule's end. -/
variable {pq : Word}

theorem bvK1 {a b c : Word} (base : Word) (h : a + b = c) : base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

theorem even_offK {code : List (BitVec 32)} (hc : CodeAt im pc code) (c : Nat) (h : c % 4 = 0)
    (_lt : c < 2^32) : (pc + BitVec.ofNat 64 c) &&& ~~~1#64 = pc + BitVec.ofNat 64 c := by
  apply bv_and_not_one_of_even
  have := hc.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section LeftBodyK
variable {image : Image}

theorem batch_alignedK (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    alignToDword (BitVec.ofNat 64 (a+d)) = BitVec.ofNat 64 a ∧
      byteOffset (BitVec.ofNat 64 (a+d)) = d := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have h₀ := bv_ofNat_toNat_of_lt (show a < 2^64 by omega)
  have h₁ := bv_ofNat_toNat_of_lt (show a+d < 2^64 by omega)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, h₀, h₁]
    omega
  · rw [byteOffset_eq,h₁]
    omega

theorem batch_halfK (s : MachineState) (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    (s.getHalfword (BitVec.ofNat 64 (a+d))).toNat =
      (s.getMem (BitVec.ofNat 64 a)).toNat / 2^(16*(d/2)) % 65536 := by
  obtain ⟨al,off⟩ := batch_alignedK a d ha hd hb
  rw [MachineState.getHalfword, al, off]
  simp [extractHalfword, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem batch_upperK (w : Word) (v : BitVec 32) :
    (replaceWord32 w 1 v).toNat = w.toNat % 2^32 + 2^32 * v.toNat := by
  have h : w &&& 4294967295#64 = BitVec.ofNat 64 (w.toNat % 2^32) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (4294967295#64 : Word) = BitVec.ofNat 64 (2^32-1) by rfl,
      BitVec.toNat_and, bv_ofNat_toNat_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (by omega)]
  change (w &&& 4294967295#64 ||| v.zeroExtend 64 <<< 32).toNat = _
  rw [h, show v.zeroExtend 64 = BitVec.ofNat 64 v.toNat by
    apply BitVec.eq_of_toNat_eq; simp,
    two_halves (Nat.mod_lt _ (by decide)) v.isLt,
    bv_ofNat_toNat_of_lt (by have := v.isLt; omega)]

def prependLinkCodeK : List (BitVec 32) :=
  [0x004e6303#32, 0x03031393#32, 0x0303d393#32, 0x0077aa23#32]

def prependSlotCodeK : List (BitVec 32) :=
  [0x01035313#32, 0x0013be93#32, 0x40660f33#32, 0x03df0f33#32,
    0x01e30333#32, 0x01031313#32, 0x00c36333#32, 0x006e2223#32]


set_option maxHeartbeats 800000 in
theorem prepend_linkK (hc : CodeAt image pc prependLinkCodeK)
    (s : MachineState) (hp : s.pc = pc) (a e : Nat)
    (aa : a%8 = 0) (ea : e%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (eb : e+8 ≤ MEMORY_BYTES)
    (slotReg : s.getReg .x28 = BitVec.ofNat 64 a)
    (entryReg : s.getReg .x15 = BitVec.ofNat 64 (e-16)) (el : 16 ≤ e) :
    let w := (s.getMem (BitVec.ofNat 64 a)).toNat / 2^32
    ∃ t, Steps image s 4 4 t ∧ t.pc = pc+16 ∧ RegsPreserved [.x6,.x7] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 w ∧ t.getReg .x7 = BitVec.ofNat 64 (w % 65536) ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 e then
        replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 (w % 65536)) else s.getMem p := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  have wa : e-16+16 = e := by omega
  set w := (s.getMem (BitVec.ofNat 64 a)).toNat / 2^32
  have hw : w < 2^32 := by have := (s.getMem (BitVec.ofNat 64 a)).isLt; omega
  have v : (extractWord32 (s.getMem (BitVec.ofNat 64 a)) 1).zeroExtend 64 = BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    simp [extractWord32,Nat.shiftRight_eq_div_pow]
    change w % 2^32 % 2^64 = w % 2^64
    rw [Nat.mod_eq_of_lt hw]
  have h : (BitVec.ofNat 64 w <<< 48) >>> 48 = BitVec.ofNat 64 (w % 65536) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,symRun_reloc prependLinkBlock rfl hc s hp ?_,bv_reloc_pc0 pc 16,
    SymState.regsPreserved rfl s _,?_,?_,?_⟩
  · simp only [Result.obligs,prependLinkBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slotReg,entryReg,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · simp only [SymState.toState_getReg,prependLinkBlock.res,RegFile.get,E.eval,
      UnOp.eval,LoadKind.fromWord,slotReg,v]
  · simp only [SymState.toState_getReg,prependLinkBlock.res,RegFile.get,E.eval,BinOp.eval,
      UnOp.eval,LoadKind.fromWord,slotReg,v]
    exact h
  · intro j
    simp only [SymState.toState_getMem,prependLinkBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      UnOp.eval,LoadKind.fromWord,StoreKind.merge,slotReg,entryReg,bv_ofNat_add,wa,v]
    have hh : BitVec.ofNat 64 w <<< ((48#64).toNat % 64) >>> ((48#64).toNat % 64) =
        BitVec.ofNat 64 (w%65536) := h
    rw [hh]
    split <;> rename_i eq
    · subst j
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl

set_option maxHeartbeats 800000 in
theorem prepend_slotK (hc : CodeAt image pc prependSlotCodeK)
    (s : MachineState) (hp : s.pc = pc) (a w j : Nat)
    (aa : a%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (hw : w < 2^32) (hj : j+1 < 65536)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 a)
    (slotReg : s.getReg .x6 = BitVec.ofNat 64 w) (headReg : s.getReg .x7 = BitVec.ofNat 64 (w % 65536))
    (index : s.getReg .x12 = BitVec.ofNat 64 (j+1)) :
    let z := j+1 + 65536*(if w % 65536 = 0 then j+1 else w/65536)
    ∃ t, Steps image s 8 11 t ∧ t.pc = pc+32 ∧ RegsPreserved [.x6,.x29,.x30] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 a then
        replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 z) else s.getMem p := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  let old := BitVec.ofNat 64 (w/65536)
  let new := BitVec.ofNat 64 (j+1)
  have sh : BitVec.ofNat 64 w >>> 16 = old := by
    apply BitVec.eq_of_toNat_eq
    simp [old, Nat.shiftRight_eq_div_pow]
    omega
  have eq : BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 = true ↔ w % 65536 = 0 := by
    simp [BitVec.ult,bv_ofNat_toNat_of_lt (by omega : w % 65536 < 2^64)]
  have select : old + (new - old) * (if BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 then 1 else 0) =
      BitVec.ofNat 64 (if w % 65536 = 0 then j+1 else w/65536) := by
    by_cases h : w % 65536 = 0
    · rw [if_pos (eq.mpr h),if_pos h]
      change old + (new - old) * 1#64 = new
      rw [BitVec.mul_one,BitVec.add_comm,BitVec.sub_add_cancel]
    · rw [if_neg (eq.not.mpr h),if_neg h]
      change old + (new - old) * 0#64 = old
      rw [BitVec.mul_zero,BitVec.add_zero]
  set tail := if w % 65536 = 0 then j+1 else w/65536
  have ht : tail < 65536 := by unfold tail; split <;> omega
  have pack : (BitVec.ofNat 64 tail <<< 16) ||| new = BitVec.ofNat 64 (j+1 + 65536*tail) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, new,
      bv_ofNat_toNat_of_lt (show tail < 2^64 by omega), bv_ofNat_toNat_of_lt (show j+1 < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show j+1+65536*tail < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm tail,
      ← Nat.two_pow_add_eq_or_of_lt (show j+1 < 2^16 by omega), Nat.add_comm]
  refine ⟨_,symRun_reloc prependSlotBlock rfl hc s hp ?_,bv_reloc_pc0 pc 32,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,prependSlotBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      ptr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · intro q
    simp only [SymState.toState_getMem,prependSlotBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      StoreKind.merge,BitVec.add_zero,ptr,slotReg,headReg,index]
    have sh' : BitVec.ofNat 64 w >>> ((16#64).toNat % 64) = old := sh
    rw [sh']
    change (if q = BitVec.ofNat 64 a then replaceWord32 (s.getMem (BitVec.ofNat 64 a)) 1
      (((old + (new-old) * (if BitVec.ult (BitVec.ofNat 64 (w%65536)) 1#64 then 1 else 0)) <<< 16 ||| new).truncate 32)
      else s.getMem q) = _
    rw [select,pack]
    split <;> rename_i h
    · subst q
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl


theorem left_entry_addressK (s : MachineState)
    {eb x : Nat} (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) =
      BitVec.ofNat 64 (eb + 24*x) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr : s.getReg .x10 + ((((s.getReg .x12 + (-1 : Word)) <<< 1) +
      (s.getReg .x12 + (-1 : Word))) <<< 3) = BitVec.ofNat 64 (eb + 24*x) := by
    rw [base, idx, ← bv_ofNat_add x 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1 : Word) = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64))]
  exact addr

theorem root_loadK (hc : CodeAt image pc batchLeftLoadCode) (s : MachineState) (hp : s.pc = pc)
    {eb x : Nat} (ha : eb % 8 = 0) (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    let a := BitVec.ofNat 64 (eb + 24*x)
    ∃ t, Steps image s 7 7 t ∧ t.pc = pc + 28 ∧ t.getReg .x15 = a ∧
      t.getReg .x13 = s.getMem a ∧ t.getReg .x14 = s.getMem (a + 8) ∧
      RegsPreserved [.x13,.x14,.x15,.x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr' := left_entry_addressK s hb base idx
  have run := symRun_reloc rootLoadBlock rfl hc s hp (by
    simp only [Result.obligs, rootLoadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [addr']
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := rootLoadBlock.res.st.toState s (rootLoadBlock.res.pc.eval s + (pc-4096#64))
  refine ⟨t,run,bv_reloc_pc0 pc 28,?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals
    simp only [t, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]
    rw [addr'] <;> rfl


/-- K13R: one left-entry load/reduce body (`batchLeftPrepareCode ++ indexCode ++ jalr x0,0(x1)`), shared by the
bucket build and the rows (idea: RKursatV, submission 0ba8e4cd, #13). -/
def leftBodyK := batchLeftPrepareCode ++ indexCode ++ [0x00008067#32]

theorem left_body_lengthK : leftBodyK.length = 23 := rfl

theorem left_callK {site body : Word} {cw : BitVec 32} {off : BitVec 21}
    (hs : CodeAt image site [cw]) (dec : decodeInstruction cw = some (.base (.JAL .x1 off)))
    (target : site+signExtend21 off = body) (even : (site+4) &&& ~~~1#64 = site+4)
    (hb : CodeAt image body leftBodyK) (s : MachineState) (hp : s.pc = site)
    {eb x a m b side : Nat} (r : PSt) (ea : eb%8 = 0) (bound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (hx : x < r.es.length) (slab : s.getReg .x10 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) (ents : EntsAt s eb r.es)
    (hm : 0 < m) (hu : m ≤ 2^20) (hs2 : side < 2) (row : Packed.RowAt s a m b)
    (base : s.getReg .x9 = BitVec.ofNat 64 a) (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (hv : InMerkle (r.at' x) ∨ m = 1) :
    ∃ t, Steps image s 24 36 t ∧ t.pc = site+4 ∧
      t.getReg .x15 = BitVec.ofNat 64 (eb+24*x) ∧ t.getReg .x4 = BitVec.ofNat 64 (eb+24*x) ∧
      t.getReg .x6 = BitVec.ofNat 64 (Packed.slot b ((r.at' x).toNat % m) (1-side)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (Packed.slot b ((r.at' x).toNat % m) side) ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) :=
    (CodeAt.fetch_at hs 0 cw rfl s (by simpa using hp)).trans dec
  let u := (s.setReg .x1 (s.pc+4#64)).setPC (s.pc+signExtend21 off)
  have call : Steps image s 1 1 u := Steps.of_jal_ra hf
  have pu : u.pc = body := by change s.pc+signExtend21 off = body; rw [hp]; exact target
  have gu : RegsPreserved [.x1] s u := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) s _
  have ra : u.getReg .x1 = site+4 := by
    change (s.setReg .x1 (s.pc+4#64)).getReg .x1 = _
    rw [MachineState.getReg_setReg_eq (by decide),hp]; rfl
  have mu (q : Word) : u.getMem q = s.getMem q := rfl
  have cl : CodeAt image body batchLeftLoadCode := by
    have h := CodeAt.sub hb 0 7 (by decide)
    rwa [show body + BitVec.ofNat 64 (4*0) = body from BitVec.add_zero body] at h
  obtain ⟨v,rv,pv,ptr,lo,hi,gv,mv⟩ := root_loadK cl u pu ea (by omega)
    ((gu _ (by decide)).trans slab) ((gu _ (by decide)).trans idx)
  have ent := (ents x hx).1
  have lo' : v.getReg .x13 = nodeLo0 (r.at' x) := lo.trans ((mu _).trans ent.1)
  have hi' : v.getReg .x14 = nodeLo1 (r.at' x) := by
    rw [hi]
    change u.getMem (BitVec.ofNat 64 (eb+24*x) + 8#64) = _
    rw [bv_ofNat_add (eb+24*x) 8,mu]
    exact ent.2.1
  have next : CodeAt image (body+28) ((leftBodyK.drop 7).take 1) := CodeAt.sub hb 7 1 (by decide)
  have sel := symRun_reloc leftSelectBlock rfl next v pv trivial
  let w := leftSelectBlock.res.st.toState v (leftSelectBlock.res.pc.eval v + ((body+28)-4096#64))
  have pw : w.pc = body+32 := (bv_reloc_pc0 (body+28) 4).trans (BitVec.add_assoc ..)
  have gw : RegsPreserved [.x4] v w := SymState.regsPreserved rfl v _
  have w4 : w.getReg .x4 = v.getReg .x15 := rfl
  have g1 : RegsPreserved [.x1,.x4,.x13,.x14,.x15,.x16] s w :=
    (gu.trans gv (c := [.x1,.x4,.x13,.x14,.x15,.x16]) (by decide) (by decide)).trans gw (by decide) (by decide)
  have memw (q : Word) : w.getMem q = s.getMem q := (mv q).trans (mu q)
  have roww : Packed.RowAt w a m b := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [memw]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have ci : CodeAt image (body+32) indexCode := CodeAt.sub hb 8 14 (by decide)
  obtain ⟨y,ry,py,own,opp,gy,my⟩ := index_run ci w pw a m b side hm hu hs2 roww
    ((g1 _ (by decide)).trans base) ((g1 _ (by decide)).trans par) (r.at' x) hv
    ((gw _ (by decide)).trans lo') ((gw _ (by decide)).trans hi')
  have ret := Steps.of_ret hb 22 rfl y (py.trans (bvK1 body rfl))
  have x1 : y.getReg .x1 = site+4 := (gy _ (by decide)).trans ((gw _ (by decide)).trans ((gv _ (by decide)).trans ra))
  have g2 : RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28] s y :=
    g1.trans gy (by decide) (by decide)
  refine ⟨_,(((call.trans rv).trans sel).trans ry).trans ret,
    by change (y.getReg .x1 &&& ~~~1#64) = _; rw [x1]; exact even,
    (gy _ (by decide)).trans ((gw _ (by decide)).trans ptr),
    (gy _ (by decide)).trans (w4.trans ptr),own,opp,fun q hq => g2 q hq,fun q => (my q).trans (memw q)⟩

def batchPrependCodeK := [0x3ec000ef#32,0x00030e13#32] ++ prependLinkCodeK ++ prependSlotCodeK

set_option maxHeartbeats 800000 in
theorem batch_prepend_runK (hc : CodeAt image pc batchPrependCodeK)
    (hb : CodeAt image (pc+1004) leftBodyK)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (R : List Nat) (j : Nat)
    (room : eb+24*r.es.length ≤ b) (hj : j < r.es.length) (hj' : j+1 < 65536)
    (hr : ∀ k ∈ R, k < r.es.length) (fresh : j ∉ R)
    (row : Packed.RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (j+1))
    (ents : EntsAt s eb r.es) (hv : InMerkle (r.at' j) ∨ m=1)
    (buckets : BatchBuckets s b m eb r R) :
    let z := (r.at' j).toNat % m
    ∃ t, Steps image s 37 52 t ∧ t.pc = pc+56 ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb+24*j+16,eb+24*(j+1)),(b+8*z,b+8*(z+1))] s t ∧
      Payload s t eb r.es.length ∧ fld 48 t eb j = 0 ∧
      BatchBuckets t b m eb r (j :: R) := by
  let z := (r.at' j).toNat % m
  let e := eb+24*j+16
  let p := b+8*z
  have hb' : MEMORY_BYTES = 2^24 := rfl
  have hz : z < m := Nat.mod_lt _ hm
  have pe : e+8 ≤ b := by dsimp [e]; omega
  have pb : p+8 ≤ MEMORY_BYTES := by dsimp [p]; omega
  have pa : p%8 = 0 := by dsimp [p]; omega
  have cs : CodeAt image pc [0x3ec000ef#32] := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cb : CodeAt image (pc+4) ((batchPrependCodeK.drop 1).take 1) := CodeAt.sub hc 1 1 (by decide)
  have ce : CodeAt image (pc+8) prependLinkCodeK := CodeAt.sub hc 2 4 (by decide)
  have cp : CodeAt image (pc+24) prependSlotCodeK := CodeAt.sub hc 6 8 (by decide)
  have even : (pc+4) &&& ~~~1#64 = pc+4 := even_offK hc 4 rfl (by decide)
  obtain ⟨v,rv,pv,ptr,_,opposite,_,gv,mv⟩ := left_callK cs (off := 1004#21) rfl rfl even hb s hp r ea (by omega) hj
    slab idx ents hm hu (by decide) row base side hv
  let w := bucketBaseBlock.res.st.toState v (bucketBaseBlock.res.pc.eval v + ((pc+4)-4096#64))
  have moveRun : Steps image v 1 1 w := symRun_reloc bucketBaseBlock rfl cb v pv trivial
  have pw : w.pc = pc+8 := by
    change (4096#64 + 4#64) + ((pc+4)-4096#64) = _
    exact (bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc pc 4 4)
  have gw : RegsPreserved [.x28] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28] s w :=
    gv.trans gw (by decide) (by decide)
  have memw (q : Word) : w.getMem q = s.getMem q := mv q
  have w28 : w.getReg .x28 = BitVec.ofNat 64 p := by
    simp only [w,SymState.toState_getReg,bucketBaseBlock.res,RegFile.get,E.eval,opposite]
    rfl
  have w15 : w.getReg .x15 = BitVec.ofNat 64 (e-16) := by
    rw [gw _ (by decide),ptr]
    simp [e]
  obtain ⟨y,ry,py,gy,y6,y7,my⟩ :=
    prepend_linkK ce w pw p e pa (by dsimp [e]; omega) pb (by omega) w28 w15 (by unfold e; omega)
  rw [BitVec.add_assoc] at py
  set old := (s.getMem (BitVec.ofNat 64 p)).toNat / 2^32
  have oldlt : old < 2^32 := by have := (s.getMem (BitVec.ofNat 64 p)).isLt; omega
  rw [memw] at y6 y7
  obtain ⟨t,rt,pt,gt,mt⟩ := prepend_slotK cp y py p old j pa pb oldlt hj'
    ((gy _ (by decide)).trans w28) y6 y7 ((gy _ (by decide)).trans ((g _ (by decide)).trans idx))
  let tail := if old % 65536 = 0 then j+1 else old/65536
  have tailLt : tail < 65536 := by unfold tail; split <;> omega
  have pNe : BitVec.ofNat 64 p ≠ BitVec.ofNat 64 e := by
    rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    unfold p
    omega
  have writes (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 p then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (j+1+65536*tail))
      else if q = BitVec.ofNat 64 e then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (old%65536))
      else s.getMem q := by
    rw [mt,my,memw]
    by_cases h : q = BitVec.ofNat 64 p
    · subst q
      simp only [if_neg pNe,tail]
    · simp only [if_neg h,memw,old]
  have atP : (t.getMem (BitVec.ofNat 64 p)).toNat =
      (s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail) := by
    rw [writes,if_pos rfl,batch_upperK,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1+65536*tail < 2^32)]
  have atE : (t.getMem (BitVec.ofNat 64 e)).toNat =
      (s.getMem (BitVec.ofNat 64 e)).toNat%2^32 + 2^32*(old%65536) := by
    rw [writes,if_neg (Ne.symm pNe),if_pos rfl,batch_upperK,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : old%65536 < 2^32)]
  have frame : MemEqOutside [(e,e+8),(p,p+8)] s t := by
    intro q hq
    have ne (d : Nat) (hd : d+8 ≤ MEMORY_BYTES) (hf : q.toNat < d ∨ d+8 ≤ q.toNat) :
        q ≠ BitVec.ofNat 64 d := by
      rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [writes,if_neg (ne p pb (hq (p,p+8) (by simp))),if_neg (ne e (by omega) (hq (e,e+8) (by simp)))]
  have same (d : Nat) (hde : d+8 ≤ e ∨ e+8 ≤ d) (hdp : d+8 ≤ p ∨ p+8 ≤ d)
      (hd : d < MEMORY_BYTES) : t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    apply frame
    intro rng hrng
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
    rcases hrng with rfl | rfl <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have headAt (u : MachineState) (d : Nat) (hd : d < 4) :
      (u.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1+d))).toNat =
        (u.getMem (BitVec.ofNat 64 p)).toNat / 2^(16*((4+d)/2)) % 65536 := by
    have h : Packed.slot b z 1+d = p+(4+d) := by simp [Packed.slot,p,Nat.add_assoc]
    rw [h,batch_halfK _ _ _ pa (by omega) pb]
  have links (k : Nat) (hk : k < r.es.length) (ne : k ≠ j) :
      lw t eb k = lw s eb k := by
    unfold lw
    rw [same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega)]
  have queues : BatchBuckets t b m eb r (j::R) := by
    apply BatchBuckets.prepend buckets hm
    · change (t.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1))).toNat = j+1
      rw [← Nat.add_zero (Packed.slot b z 1),headAt t 0 (by decide),atP]
      omega
    · change (t.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1+2))).toNat =
        if (s.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1))).toNat = 0 then j+1
        else (s.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1+2))).toNat
      have oldHead : (s.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1))).toNat = old%65536 :=
        headAt s 0 (by decide)
      have oldTail : (s.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1+2))).toNat = old/65536 := by
        rw [headAt s 2 (by decide)]
        change (s.getMem (BitVec.ofNat 64 p)).toNat / 2^48 % 65536 = old/65536
        omega
      have newTail : (t.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1+2))).toNat = tail := by
        rw [headAt t 2 (by decide),atP]
        change ((s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail)) / 2^48 % 65536 = tail
        omega
      rw [oldHead,oldTail,newTail]
    · change fld 32 t eb j = (s.getHalfword (BitVec.ofNat 64 (Packed.slot b z 1))).toNat
      rw [← Nat.add_zero (Packed.slot b z 1),headAt s 0 (by decide)]
      unfold fld lw
      change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^32 % 2^16 = _
      rw [atE]
      omega
    · intro k hk ne d hd
      have dd : d=0 ∨ d=2 := by simpa using hd
      have coord : Packed.slot b k 1+d = b+8*k+(4+d) := by simp [Packed.slot,Nat.add_assoc]
      rw [coord,MachineState.getHalfword,MachineState.getHalfword,
        (batch_alignedK (b+8*k) (4+d) (by omega) (by omega) (by omega)).1,
        same _ (by omega) (by dsimp [p]; omega) (by omega)]
    · intro k hk
      unfold fld
      rw [links k (hr k hk) (fun h => fresh (h ▸ hk))]
  refine ⟨t,(((rv.trans moveRun).trans ry).trans rt),?_,
    (g.trans gy (c := [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28]) (by decide) (by decide)).trans gt
      (by decide) (by decide),?_,?_,?_,queues⟩
  · rw [pt,BitVec.add_assoc]; rfl
  · change MemEqOutside [(e,e+8),(p,p+8)] s t at frame
    simpa only [e,p,show eb+24*j+16+8 = eb+24*(j+1) by omega,
      show b+8*z+8 = b+8*(z+1) by omega] using frame
  · intro k hk
    refine ⟨same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),
      same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),?_,?_⟩
    · by_cases h : k = j
      · subst k
        change (t.getMem (BitVec.ofNat 64 e)).toNat % 2^32 = _
        rw [atE]
        unfold lw
        change _ = (s.getMem (BitVec.ofNat 64 e)).toNat % 2^32
        omega
      · rw [links k hk h]
    · by_cases h : k = j
      · subst k
        intro _
        unfold fld lw
        change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
        rw [atE]
        omega
      · unfold fld; rw [links k hk h]; exact id
  · unfold fld lw
    change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
    rw [atE]
    omega


def buildGateCodeK : List (BitVec 32) := [0x05458463#32]
def buildAdvanceCodeK : List (BitVec 32) := [0x00258593#32, 0xfbdff06f#32]

def batchBuildCodeK := buildGateCodeK ++ [0x0005d603#32] ++ batchPrependCodeK ++ buildAdvanceCodeK

shrincs_block buildGateBlockK := symRun {} buildGateCodeK 0x1000#64 1
shrincs_block buildAdvanceBlockK := symRun {} buildAdvanceCodeK 0x1000#64 2

theorem build_gateK (hc : CodeAt image pc buildGateCodeK) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x11 = s.getReg .x20 then pc+72 else pc+4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildGateBlockK rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x11 == s.getReg .x20 then 4168#64 else 4100#64) + (pc-4096#64) = _
  by_cases h : s.getReg .x11 = s.getReg .x20
  · simpa [h] using bv_reloc_pc0 pc 72
  · simpa [h] using bv_reloc_pc0 pc 4

theorem build_loadK (hc : CodeAt image pc [0x0005d603#32]) (s : MachineState) (hp : s.pc = pc)
    (a j : Nat) (al : a%2 = 0) (ab : a+2 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x11 = BitVec.ofNat 64 a)
    (read : (s.getHalfword (BitVec.ofNat 64 a)).toNat = j+1) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x12 = BitVec.ofNat 64 (j+1) ∧
      RegsPreserved [.x12] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hfetch : fetch image s = some (.base (.LHU .x12 .x11 0)) := by
    exact (CodeAt.fetch_at hc 0 0x0005d603#32 rfl s (by simpa using hp)).trans rfl
  have hv : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let value := (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64
  let t := (s.setReg .x12 value).setPC (pc+4)
  have st : ordinaryStep s (.base (.LHU .x12 .x11 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ptr,hv,t,value,hp,
      show signExtend12 0#12 = 0#64 by rfl]
  refine ⟨t,Steps.step hfetch st (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change value = _
    apply BitVec.eq_of_toNat_eq
    simp [value,read]
  · intro r hr
    exact MachineState.getReg_setReg_ne s .x12 r _ (fun h => hr (by simp [h]))

theorem build_advanceK (hc : CodeAt image (pc+64) buildAdvanceCodeK)
    (s : MachineState) (hp : s.pc = pc+64) (a : Nat) (ptr : s.getReg .x11 = BitVec.ofNat 64 a) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc ∧ t.getReg .x11 = BitVec.ofNat 64 (a+2) ∧
      RegsPreserved [.x11] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildAdvanceBlockK rfl hc s hp trivial,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    dsimp only [buildAdvanceBlockK.res,E.eval]
    exact bv_reloc_off pc 64 4032 0 rfl |>.trans (BitVec.add_zero pc)
  · change s.getReg .x11 + 2#64 = _
    rw [ptr,bv_ofNat_add a 2]

set_option maxHeartbeats 800000 in
theorem batch_build_runK (hc : CodeAt image pc batchBuildCodeK) (hb : CodeAt image (pc+1012) leftBodyK) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (room : eb+24*r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a+56 ≤ eb)
    (todo done : List Nat) (distinct : (todo.reverse ++ done).Nodup)
    (valid : ∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m=1))
    (old : ∀ j ∈ done, j < r.es.length)
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start%2 = 0) (sz : start+2*todo.length = stop)
    (bound : stop ≤ MEMORY_BYTES) (sep : stop ≤ eb ∨ b+8*m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < todo.length,
      (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat = todo.getD j 0+1)
    (row : Packed.RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (ents : EntsAt s eb r.es) (buckets : BatchBuckets s b m eb r done) :
    ∃ t, Steps image s (41*todo.length+1) (56*todo.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s t ∧ Payload s t eb r.es.length ∧
      t.getReg .x11 = BitVec.ofNat 64 stop ∧ BatchBuckets t b m eb r (todo.reverse ++ done) := by
  have cg : CodeAt image pc buildGateCodeK := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cl : CodeAt image (pc+4) [0x0005d603#32] := CodeAt.sub hc 1 1 (by decide)
  have cp : CodeAt image (pc+8) batchPrependCodeK := CodeAt.sub hc 2 14 (by decide)
  have cb : CodeAt image (pc+8+1004) leftBodyK := by rw [bvK1 pc (show (8:Word)+1004 = 1012 from rfl)]; exact hb
  have ca : CodeAt image (pc+64) buildAdvanceCodeK := CodeAt.sub hc 16 2 (by decide)
  have hmem : MEMORY_BYTES = 2^24 := rfl
  induction todo generalizing s done start with
  | nil =>
    obtain ⟨t,run,pt,g,mem⟩ := build_gateK cg s hp
    have eq : start = stop := by simpa using sz
    rw [scan,last,eq,if_pos rfl] at pt
    have keepBuckets : BatchBuckets t b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    exact ⟨t,run,pt,g.mono (by decide),fun q _ => mem q,payload_of_mem (fun _ _ _ => mem _),
      (g _ (by decide)).trans (scan.trans (congrArg (BitVec.ofNat 64) eq)),keepBuckets⟩
  | cons j todo ih =>
    have len : start+2*(todo.length+1) = stop := sz
    have h₀ := valid j (by simp)
    have distinct' : (todo.reverse ++ j::done).Nodup := by simpa using distinct
    have fresh : j ∉ done := (List.nodup_cons.mp (List.nodup_append.mp distinct').2.1).1
    obtain ⟨u,gate,pu,gu,mu⟩ := build_gateK cg s hp
    rw [if_neg (by rw [scan,last,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega)] at pu
    have jIdx : (u.getHalfword (BitVec.ofNat 64 start)).toNat = j+1 := by
      simpa only [MachineState.getHalfword,mu,Nat.mul_zero,Nat.add_zero,List.getD_cons_zero] using indices 0 (by simp)
    obtain ⟨v,read,pv,idx,gv,mv⟩ :=
      build_loadK cl u pu start j al (by omega) ((gu _ (by decide)).trans scan) jIdx
    have gr : RegsPreserved [.x12] s v := gu.trans gv (by decide) (by decide)
    have mem (q : Word) : v.getMem q = s.getMem q := (mv q).trans (mu q)
    have rowv : Packed.RowAt v a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mem]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have entv : EntsAt v eb r.es := by
      intro k hk
      simpa only [EntAt,Val,lw,mem] using ents k hk
    have bv : BatchBuckets v b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    rw [BitVec.add_assoc] at pv
    obtain ⟨w,put,pw,gw,frame,payload,_,bw⟩ := batch_prepend_runK cp cb v pv hm hu ba be ea r done j
      room h₀.1 (by omega) old fresh rowv ((gr _ (by decide)).trans base)
      ((gr _ (by decide)).trans slab) ((gr _ (by decide)).trans side) idx entv h₀.2 bv
    rw [BitVec.add_assoc] at pw
    obtain ⟨x,advance,px,x11,gx,mx⟩ := build_advanceK ca w pw start
      ((gw _ (by decide)).trans ((gr _ (by decide)).trans scan))
    have gp : RegsPreserved [.x1,.x4,.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s w :=
      gr.trans gw (by decide) (by decide)
    have g : RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s x :=
      gp.trans gx (by decide) (by decide)
    have fr : MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s x := by
      intro q hq
      have lo := hq (eb,eb+24*r.es.length) (by simp)
      have hi := hq (b,b+8*m) (by simp)
      change q.toNat < eb ∨ eb+24*r.es.length ≤ q.toNat at lo
      change q.toNat < b ∨ b+8*m ≤ q.toNat at hi
      have hz := Nat.mod_lt (r.at' j).toNat hm
      rw [mx,frame,mem]
      intro rng hrng
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · change q.toNat < eb+24*j+16 ∨ eb+24*(j+1) ≤ q.toNat
        omega
      · change q.toNat < b+8*((r.at' j).toNat % m) ∨ b+8*((r.at' j).toNat % m+1) ≤ q.toNat
        omega
    have entry : Payload s x eb r.es.length := (payload_of_mem (fun _ _ _ => mem _)).trans
      (payload.trans (payload_of_mem (fun _ _ _ => mx _)))
    have entx : EntsAt x eb r.es := by
      intro k hk
      obtain ⟨e0,e1,e2,_⟩ := entry k hk
      simpa only [EntAt,Val,e0,e1,e2] using ents k hk
    have bx : BatchBuckets x b m eb r (j::done) := by
      intro k hk
      obtain ⟨h,q,l⟩ := bw k hk
      exact ⟨by simpa only [MachineState.getHalfword,mx] using h,
        by simpa only [MachineState.getHalfword,mx] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mx]) l⟩
    have before (d : Nat) (hd : d < eb) : x.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
      apply fr
      intro rng hrng
      have ha := bv_ofNat_toNat_of_lt (show d < 2^64 by omega)
      rw [ha]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · exact Or.inl hd
      · exact Or.inl (by omega : d < b)
    have rowx : Packed.RowAt x a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [before _ (by omega)]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have nextIndices (k : Nat) (hk : k < todo.length) :
        (x.getHalfword (BitVec.ofNat 64 (start+2+2*k))).toNat = todo.getD k 0+1 := by
      have eq : start+2+2*k = start+2*(k+1) := by omega
      have at_ : (BitVec.ofNat 64 (start+2+2*k)).toNat = start+2+2*k :=
        bv_ofNat_toNat_of_lt (by omega)
      have hh := indices (k+1) (by simp; omega)
      rw [MachineState.getHalfword, fr]
      · rw [eq]
        exact hh
      · intro rng hrng
        rw [alignToDword_toNat,at_]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
        rcases hrng with rfl | rfl
        · change _ < eb ∨ eb+24*r.es.length ≤ _
          omega
        · change _ < b ∨ b+8*m ≤ _
          omega
    obtain ⟨out,rest,pout,keep,mout,data,lastOut,qs⟩ :=
      ih (j::done) distinct' (fun k hk => valid k (by simp [hk]))
        (fun k hk => by
          rcases List.mem_cons.mp hk with rfl | h
          · exact h₀.1
          · exact old k h)
        x px (start+2) (by omega) (by omega) (by omega) x11 ((g _ (by decide)).trans last)
        nextIndices rowx ((g _ (by decide)).trans base) ((g _ (by decide)).trans slab)
        ((g _ (by decide)).trans side) entx bx
    have run := ((((gate.trans read).trans put).trans advance).trans rest)
    rw [List.length_cons]
    refine ⟨out,?_,pout,g.trans keep (by decide) (by decide),fr.trans mout,entry.trans data,lastOut,?_⟩
    · convert run using 1 <;> omega
    · simpa using qs

end LeftBodyK

def rowBodyK := rowArgs ++ batchRowMarkCode ++ [0x00008067#32]

theorem row_body_lengthK : rowBodyK.length = 26 := rfl

def rowTempK := Reg.x1 :: rowTemp

theorem RowLive.moveK (h : RowLive orig pc i cap F b s remaining es J)
    (d : RowInputs orig i m cap k x n F a b) {rs : List Reg}
    (g : RegsPreserved rs s t) (sub : rs ⊆ rowTempK)
    (mem : MemEqOutside (markArea b.1.es.length) s t) :
    RowLive orig pc i cap F b t remaining es J := by
  have keep : RegsPreserved rowTempK s t := fun r hr => g _ (fun h => hr (sub h))
  have := h.room
  have := h.size
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨h.here.keep keep (by decide),(keep _ (by decide)).trans h.stack,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,
    (keep _ (by decide)).trans h.side,(keep _ (by decide)).trans h.radix,
    by rw [keep _ (by decide),h.branch],by rw [keep _ (by decide),h.target],
    h.room,h.size,h.pre,h.data.move ?_,(keep _ (by decide)).trans h.count,
    (keep _ (by decide)).trans h.next,(keep _ (by decide)).trans h.dst,?_,?_⟩
  · rw [List.length_mapIdx]
    apply Eqr.of_out mem (by omega)
    simp [markArea,markPad]; omega
  · exact h.arr.out mem (by omega) (.inl (by unfold markPad; omega))
  · exact fun p hp => (mem p (fun _ hx => hp _ (List.mem_append_right _ hx))).trans (h.mem p hp)

theorem row_marks_callK (on : Bool) {body site : Word} {cw : BitVec 32} {off : BitVec 21}
    (hb : CodeAt im body rowBodyK)
    (hs : CodeAt im site [(if on then 0xfff00d93#32 else 0x00000d93#32),cw])
    (dec : decodeInstruction cw = some (.base (.JAL .x1 off)))
    (target : site+4+signExtend21 off = body) (even : (site+8) &&& ~~~1#64 = site+8)
    (hp : s.pc = site)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (space : BatchMarkSpace eb links markPad F.length (n+1))
    (right : ∀ j < F.length, (F.getD j default).ri < n) (distinct : (F.map ixs).Nodup)
    (head : s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)))
    (chain : BatchMarkLinks s links (hd1 (withL F y)) (withL F y))
    (data : Lws s eb (storedPairs F))
    (old : Wds s markPad (n+1) (if on then fun _ => 0 else mark (storedPairs F) (y+1))) :
    let c := 11+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = site+8 ∧ RegsPreserved (.x1 :: markRegs) s t ∧
      MemEqOutside (markArea n) s t ∧ t.getReg .x25 = W markPad ∧
      Wds t markPad (n+1) (if on then mark (storedPairs F) (y+1) else fun _ => 0) := by
  obtain ⟨v,set,pv,gv,mv,mask⟩ := row_mode on (by
    rw [← BitVec.add_zero site]; exact CodeAt.sub hs 0 1 (by simp)) hp
  have hf : fetch im v = some (.base (.JAL .x1 off)) := (CodeAt.fetch_at hs 1 cw rfl v pv).trans dec
  let u := (v.setReg .x1 (v.pc+4#64)).setPC (v.pc+signExtend21 off)
  have call : Steps im v 1 1 u := Steps.of_jal_ra hf
  have pu : u.pc = body := by change v.pc+signExtend21 off = body; rw [pv]; exact target
  have gu : RegsPreserved [.x1] v u := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) v _
  have ra : u.getReg .x1 = site+8 := by
    change (v.setReg .x1 (v.pc+4#64)).getReg .x1 = _
    rw [MachineState.getReg_setReg_eq (by decide),pv]; exact bvK1 site rfl
  have mu (p : Word) : u.getMem p = s.getMem p := mv p
  have link : CodeAt im body rowArgs := by
    rw [← BitVec.add_zero body]; exact CodeAt.sub hb 0 7 (by decide)
  have ptr' : (extractWord32 (u.getMem (W (stateAddr i+8))) 0).toNat = eb := by rw [mu]; exact ptr
  obtain ⟨w1,pre,pw,gw,mw,we,wl,wb,wh⟩ := row_args link pu hi hy
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans row))
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans idx)) ptr'
  have eq (p : Word) : w1.getMem p = s.getMem p := (mw p).trans (mu p)
  have st : BatchMarkAt w1 eb links markPad (storedPairs F) (withL (storedPairs F) (y+1)) on := by
    rw [stored_row]
    refine ⟨wh.trans ((mu _).trans head),we,wl,wb,
      (gw _ (by decide)).trans ((gu _ (by decide)).trans mask),?_,links_keep chain (fun _ _ => eq _)⟩
    intro j hj
    unfold lw
    rw [eq]
    exact data j hj
  have len : (storedPairs F).length = F.length := List.length_map _
  have ok : ∀ j < (storedPairs F).length, ((storedPairs F).getD j default).ri < n+1 := by
    rw [len]
    intro j hj
    rw [stored_get hj]
    exact Nat.succ_lt_succ (right j hj)
  have link' : CodeAt im (body+28) batchRowMarkCode := CodeAt.sub hb 7 18 (by decide)
  obtain ⟨t,run,pt,gt,_,words,mem⟩ := batch_row_marks link' (by rw [len]; exact space)
    ok (stored_distinct distinct) w1 pw st (fun j hj => (eq _).trans (old j hj))
  rw [stored_row] at run
  have ret := Steps.of_ret hb 25 rfl t (pt.trans (bvK1 body rfl))
  have x1 : t.getReg .x1 = site+8 :=
    (gt _ (by decide)).trans ((gw _ (by decide)).trans ra)
  have all := (((set.trans call).trans pre).trans run).trans ret
  have cost : 1+1+7+(18*(withL F y).length+1)+1 = 11+18*(withL F y).length := by omega
  rw [cost] at all
  have g1 : RegsPreserved (.x1 :: markRegs) s u := gv.trans gu (by decide) (by decide)
  have g2 : RegsPreserved (.x1 :: markRegs) s w1 := g1.trans gw (fun _ h => h) (by decide)
  have g3 : RegsPreserved (.x1 :: markRegs) s t := g2.trans gt (fun _ h => h) (by decide)
  refine ⟨_,all,by change (t.getReg .x1 &&& ~~~1#64) = _; rw [x1]; exact even,
    fun r hr => g3 r hr,fun p h => (mem p h).trans (eq p),(gt _ (by decide)).trans st.base,words⟩

def rowsCodeK := batchLeftGateCode ++ [0x0700006f#32,0x1cc0006f#32] ++ rowBodyK ++
  [0xfff00d93#32,0xf95ff0ef#32,0x008c8c93#32,0x23c000ef#32] ++ batchLookupUseCodeK ++
  [0x00000d93#32,0xf4dff0ef#32] ++ batchLeftReloadCode ++ batchLeftAdvanceCode ++ [0xf1dff06f#32] ++
  batchUseMarkCode ++ batchFreshCode

theorem rows_lengthK : rowsCodeK.length = 118 := rfl
shrincs_block skipExitK := symRun {} [0x0700006f#32] 0x1000#64 1
shrincs_block leaveRowsK := symRun {} [0x1cc0006f#32] 0x1000#64 1

theorem row_enterK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+8) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+120 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc skipExitK rfl (CodeAt.sub hc 2 1 (by decide)) s hp trivial,
    bv_reloc_off pc 8 4208 120 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_exitK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+12) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+472 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc leaveRowsK rfl (CodeAt.sub hc 3 1 (by decide)) s hp trivial,
    bv_reloc_off pc 12 4556 472 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_prepareK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK) (hp : s.pc = pc+128)
    (addr : s.getReg .x25 = W markPad) (align : eb%8 = 0)
    (bound : eb+24*L.es.length ≤ MEMORY_BYTES) (valid : y < L.es.length)
    (base : s.getReg .x10 = W eb) (idx : s.getReg .x12 = W (y+1))
    (ents : EntsAt s eb (L.es.mapIdx (record tl)))
    {ra mm bb : Nat} (hm : 0 < mm) (hu : mm ≤ 2^20) (row : Packed.RowAt s ra mm bb)
    (rbase : s.getReg .x9 = W ra) (side : s.getReg .x17 = 0) (hv : InMerkle (L.at' y) ∨ mm = 1) :
    ∃ t, Steps im s 25 37 t ∧ t.pc = pc+136 ∧ t.getReg .x4 = W (eb+24*y) ∧
      t.getReg .x6 = W (Packed.slot bb ((L.at' y).toNat % mm) 1) ∧
      t.getReg .x25 = W (markPad+8) ∧ RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x25,.x28] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have inc := symRun_reloc markInc rfl (CodeAt.sub hc 32 1 (by decide)) s hp trivial
  let v := markInc.res.st.toState s (markInc.res.pc.eval s + ((pc+128)-4096#64))
  have gv : RegsPreserved [.x25] s v := SymState.regsPreserved rfl s _
  have pv : v.pc = pc+132 := bv_reloc_off pc 128 4100 132 rfl
  have mv : ∀ p, v.getMem p = s.getMem p := SymState.memEq_of_nil rfl s _
  let stored := PSt.tip (L.es.mapIdx (record tl))
  have len : stored.es.length = L.es.length := by simp [stored,PSt.es]
  have val : stored.at' y = L.at' y := by
    change ((L.es.mapIdx (record tl)).getD y default).v = (L.es.getD y default).v
    simp [List.getD_eq_getElem?_getD,valid,record]
  have site : CodeAt im (pc+132) [0x23c000ef#32] := CodeAt.sub hc 33 1 (by decide)
  have rowv : Packed.RowAt v ra mm bb := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mv]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have entsv : EntsAt v eb (L.es.mapIdx (record tl)) := by
    intro k hk
    simpa only [EntAt,Val,lw,mv] using ents k hk
  obtain ⟨t,run,pt,_,x4,x6,_,gt,mt⟩ := left_callK site (off := 572#21) rfl (bvK1 pc rfl)
    (by rw [bvK1 pc (show (132:Word)+4 = 136 from rfl)]; exact even_offK hc 136 rfl (by decide))
    lb v pv stored align (by rw [len]; exact bound) (by rw [len]; exact valid)
    ((gv _ (by decide)).trans base) ((gv _ (by decide)).trans idx) entsv hm hu (by decide) rowv
    ((gv _ (by decide)).trans rbase) ((gv _ (by decide)).trans side) (by rw [val]; exact hv)
  rw [val] at x6
  refine ⟨t,inc.trans run,pt.trans (bvK1 pc rfl),x4,x6,?_,gv.trans gt (by decide) (by decide),
    fun p => (mt p).trans (mv p)⟩
  rw [gt _ (by decide)]
  change s.getReg .x25+8#64 = _
  rw [addr]; rfl

theorem row_resumeK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+200)
    (align : eb%8 = 0) (bound : eb+24*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = W eb) (idx : s.getReg .x12 = W (y+1))
    (chain : Chain 32 s eb (y::U)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc ∧
      t.getReg .x10 = W eb ∧ t.getReg .x12 = W (hd1 U) ∧
      Chain 32 t eb U ∧ RegsPreserved [.x10,.x12,.x15,.x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  refine batch_left_resume_run (entry := pc+200) (w := 0xf1dff06f)
    (off := BitVec.ofInt 21 (-228)) (CodeAt.sub hc 50 1 (by decide)) ?_ ?_ rfl ?_
    s hp U align bound base idx chain
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 51 6 (by decide)
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 57 1 (by decide)
  · rw [BitVec.add_assoc,BitVec.add_assoc]; exact BitVec.add_zero _

theorem RowGate.prepareK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK) (hp : s.pc = pc+8)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowGate orig pq i cap F a b s (y::U) remaining es J)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) :
    ∃ t, Steps im s (37+18*(withL F y).length) (49+18*(withL F y).length) t ∧ t.pc = pc+136 ∧
      RowLive orig pq i cap F b t remaining es J ∧
      t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W remaining ∧ t.getReg .x4 = W (d3.entry (2*i)+24*y) ∧
      t.getReg .x6 = W (Packed.slot (d3.bucket i) ((a.1.at' y).toNat % m) 1) ∧
      t.getReg .x25 = W (markPad+8) ∧ enabled t F b y := by
  obtain ⟨u,go,pu,gu,mu⟩ := row_enterK hc hp
  have hu := RowGate.same d gu mu h
  have hidx := (gu _ (by decide : Reg.x12 ∉ ([] : List Reg))).trans idx
  have read := d.read hu.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (hu.tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have body : CodeAt im (pc+16) rowBodyK := CodeAt.sub hc 4 26 (by decide)
  have site : CodeAt im (pc+120) [(if true then 0xfff00d93#32 else 0x00000d93#32),0xf95ff0ef#32] :=
    CodeAt.sub hc 30 2 (by decide)
  obtain ⟨v,set,pv,gv,mv,addr,words⟩ := row_marks_callK true body site (off := 2097044#21) rfl
    (by rw [bvK1 pc (show (120:Word)+4 = 124 from rfl)]; exact bvK1 pc rfl)
    (by rw [bvK1 pc (show (120:Word)+8 = 128 from rfl)]; exact even_offK hc 128 rfl (by decide)) pu
    g.high (by omega) hu.here.row hidx read.ptr d.space d.valid d.distinct hd chain read.data hu.zero
  have hv := hu.toRowLive.moveK d gv (by decide) mv
  have rv := d.read hv.mem
  obtain ⟨tl',left'⟩ := rv.left
  have bound : d3.entry (2*i)+24*a.1.es.length ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  have vi := (gv _ (by decide)).trans hidx
  obtain ⟨_,_,uq⟩ := d.queued
  obtain ⟨t,load,pt,base,slot6,pad,gt,mt⟩ := row_prepareK hc lb (pv.trans (bvK1 pc rfl))
    addr g.left bound valid ((gv _ (by decide)).trans hu.base) vi left'.data uq.bounds.positive uq.bounds.le
    rv.row hv.here.row hv.side (.inl (d.merkle y valid))
  have all := (go.trans set).trans load
  rw [show 1+(11+18*(withL F y).length)+25 = 37+18*(withL F y).length by omega,
    show 1+(11+18*(withL F y).length)+37 = 49+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,hv.moveK d gt (by decide) (fun p _ => mt p),(gt _ (by decide)).trans vi,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ((gu _ (by decide)).trans quota)),
    base,slot6,pad,fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.resumeK (hc : CodeAt im pc rowsCodeK) (hp : s.pc = pc+192)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pq i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) (old : enabled s F b y) :
    let c := 19+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc ∧ BatchLeftAt (RowGate orig pq i cap F a b) t U remaining es J := by
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have body : CodeAt im (pc+16) rowBodyK := CodeAt.sub hc 4 26 (by decide)
  have site : CodeAt im (pc+192) [(if false then 0xfff00d93#32 else 0x00000d93#32),0xf4dff0ef#32] :=
    CodeAt.sub hc 48 2 (by decide)
  obtain ⟨u,set,pu,gu,mu,_,words⟩ := row_marks_callK false body site (off := 2096972#21) rfl
    (by rw [bvK1 pc (show (192:Word)+4 = 196 from rfl)]; exact bvK1 pc rfl)
    (by rw [bvK1 pc (show (192:Word)+8 = 200 from rfl)]; exact even_offK hc 200 rfl (by decide)) hp
    g.high (by omega) h.here.row idx read.ptr d.space d.valid d.distinct hd chain read.data old
  have hu := h.moveK d gu (by decide) mu
  obtain ⟨tl',left'⟩ := (d.read hu.mem).left
  have bound : d3.entry (2*i)+24*(y+1) ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  obtain ⟨t,go,pt,base,head,_,gt,mt⟩ := row_resumeK hc (pu.trans (bvK1 pc rfl)) g.left
    bound hu.left ((gu _ (by decide)).trans idx) (suffix_chain left'.chain tail)
  have all := set.trans go
  rw [show 11+18*(withL F y).length+8 = 19+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,head,(gt _ (by decide)).trans ((gu _ (by decide)).trans quota),
    hu.moveK d gt (by decide) (fun p _ => mt p),(List.suffix_cons _ _).trans tail,base,
    fun j hj => (mt _).trans (words j hj)⟩

theorem scan_run_countedK {d : FreshPlan} {fresh entry : Word} (hc : CodeAt im pc batchLookupUseCodeK)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (even : (pc+16) &&& ~~~1#64 = pc+16)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (buckets : BatchBuckets s b m d.R d.r R)
    (addr : s.getReg .x6 = BitVec.ofNat 64 (Packed.slot b ((d.l.at' d.x).toNat % m) 1))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (1+(74*min q Y.length+2)) fun t z _ calls => calls ≤ min q Y.length ∧
        t.pc = pc+56 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  have bound := hd.output.2.1
  have sep := hd.right.2.2.2.2.2
  unfold FreshPlan.destEnd at bound sep
  have run := batchLookupUseWithinK true hc
    _ _ _ _ _ _ _ (reuse_pair_counted markCode joinCode even hd src ends ma)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g mem hd)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g (fun p _ => mem p) hd)
    hm ba be da hd.right.1 hd.right.2.2.2.1 R valid q out es s hp (by omega) room size
    (by omega) buckets addr dstReg slab left quota target array parent
  exact (Wk.Amt.inv run (use_size _ _ _ _ _ _ _ _ _ size)).mono le_rfl
    fun _ _ _ _ _ ⟨⟨paid,pt,res⟩,le⟩ => ⟨paid,pt,le,res⟩

theorem RowLive.scan_countedK (hc : CodeAt im pc rowsCodeK) (hq : pq+172 = pc) (hp : s.pc = pc+136)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pq i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (addr : s.getReg .x6 = W (Packed.slot (d3.bucket i) ((a.1.at' y).toNat % m) 1))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (3+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc+192 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pq i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  obtain ⟨_,_,u⟩ := d.queued
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  let D := plan i k x cap a b F y
  have source : D.Source s (pq+436) := by
    refine ⟨h.here,read.tree,read.hdr,base,h.radix,stored_value left.data valid,
      read.right,pad,h.branch,?_⟩
    intro j hj
    change s.getMem (W (markPad+8+8*j)) = W (mark F y j)
    rw [show markPad+8+8*j = markPad+8*(j+1) by omega,← stored_mark F y j]
    exact old (j+1) (Nat.succ_lt_succ hj)
  have init : Growing D s s es :=
    ⟨h.pre,show es.length ≤ F.length+cap by have := h.room; have := h.size; omega,
      h.count,h.next,h.data,fun _ _ => rfl,fun _ _ => rfl⟩
  have lookup : CodeAt im (pc+136) batchLookupUseCodeK := CodeAt.sub hc 34 14 (by decide)
  have em : pc+232 = pq+404 := by rw [← hq]; exact bvK1 pq rfl
  have ef : pc+264 = pq+436 := by rw [← hq]; exact bvK1 pq rfl
  have marks : CodeAt im (pq+404) batchUseMarkCode := by
    rw [← em]; exact CodeAt.sub hc 58 8 (by decide)
  have fresh : CodeAt im (pq+436) batchFreshCode := by
    rw [← ef]; exact CodeAt.sub hc 66 52 (by decide)
  have even : (pc+136+16) &&& ~~~1#64 = pc+136+16 := by
    rw [bvK1 pc (show (136:Word)+16 = 152 from rfl)]; exact even_offK hc 152 rfl (by decide)
  have g := u.bounds
  have bound : d3.bucket i+8*m ≤ MEMORY_BYTES := by have := g.stop; unfold MEMORY_BYTES; omega
  have run := scan_run_countedK lookup marks fresh even (d.safe valid) source ends (by change (markPad+8)%8 = 0; decide)
    d.geometry.2.2.1 g.positive g.align bound b.2.2 u.valid remaining J es hp h.room h.size
    read.buckets addr h.dst h.right idx quota h.target h.arr init
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only [plan] at run
  refine run.mono (by omega) ?_
  rintro t z c calls _ ⟨paid,pt,size,grow,len,cur⟩
  change z.2.length = J.length+min remaining Y.length at len
  rw [show remaining-min remaining Y.length = remaining-Y.length by omega] at cur
  obtain ⟨live,keep⟩ := h.advance d old (by have := h.room; omega) size grow cur
  exact ⟨paid,pt.trans (bvK1 pc rfl),len,live,cur.left,cur.count,keep⟩

theorem RowGate.step_countedK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK)
    (hq : pq+172 = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pq i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (71+36*(withL F y).length+74*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pq i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  obtain ⟨u,pre,pu,live,idx,quota,base,slot6,pad,old⟩ :=
    h.state.prepareK hc lb hp d h.head h.quota
  have run := live.scan_countedK hc hq pu d ends h.state.tail idx quota base slot6 pad old
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only
  rw [show 71+36*(withL F y).length+74*min remaining Y.length =
    (49+18*(withL F y).length)+(3+74*min remaining Y.length+(19+18*(withL F y).length)) by omega]
  apply Amt.steps pre (by omega) le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,len,done,vx,vq,words⟩
  obtain ⟨t,post,pt,next⟩ := done.resumeK hc pv d h.state.tail vx vq words
  change c ≤ 3+74*min remaining Y.length at cost
  rw [show 3+74*min remaining Y.length+(19+18*(withL F y).length)-c =
    (19+18*(withL F y).length)+(3+74*min remaining Y.length-c) by omega]
  exact Amt.steps post le_rfl le_rfl (Amt.pure ⟨paid,pt,len,next⟩)

def rowsBillK (a : Top.Child) (cap : Nat) (F : List PEnt) :=
  3+73*a.2.2.length+36*F.length+74*cap

theorem rows_run_countedK (hc : CodeAt im pc rowsCodeK) (lb : CodeAt im (pc+704) leftBodyK)
    (hq : pq+172 = pc) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pq i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBillK a cap F)
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+472 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pq i cap F b t quota z.1 z.2 := by
  obtain ⟨_,_,u⟩ := d.queued
  have gate : CodeAt im pc batchLeftGateCode := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 2 (by decide)
  have run := batchLeftMeter (htCtx 3 0 ends) k x m a.1 b.1 F b.2.2
    (fun y => 71+36*(withL F y).length) 74 (RowGate orig pq i cap F a b)
    (fun _ _ _ _ _ _ => RowGate.same d)
    true (fun _ _ _ _ _ _ _ => RowGate.step_countedK hc lb hq d ends) gate a.2.2
    (fun y hy => by have := u.left.valid y hy; have := d.leftSize; omega)
    cap (by have := d.small; omega) F [] s hp h
  have budget := batch_left_budget (F := F) u.left.distinct 71 36 74 cap
    (pairsP m a.1 b.1 a.2.2 b.2.2).length
  simp only [← Nat.add_assoc] at run
  have inv := batch_use_indices (htCtx 3 0 ends) k x m cap a.1 b.1 a.2.2 b.2.2 F
    d.distinct u.left.distinct nd
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  unfold rowsBillK
  refine Amt.bind (Wk.Amt.inv run inv) (by omega) ?_
  rintro v z c calls cost ⟨⟨paid,pv,_,tail,_,gate⟩,distinct,valid,_⟩
  obtain ⟨t,exit,pt,gt,mt⟩ := row_exitK hc pv
  have done := RowGate.same d gt mt gate.state
  have le : 1 ≤ 3+73*a.2.2.length+36*F.length+74*cap-c := by omega
  rw [show 3+73*a.2.2.length+36*F.length+74*cap-c =
    1+(3+73*a.2.2.length+36*F.length+74*cap-c-1) by omega]
  exact Amt.steps exit le_rfl le_rfl (Amt.pure ⟨paid.trans (min_le_left ..),pt,distinct,valid,_,done.toRowLive⟩)

def rowsSetupK : List (BitVec 32) := rowsSetup.take 18 ++ [0x110f8f13#32,0x0f0f8f93#32]

shrincs_block rowTargetsK := symRun {} (rowsSetupK.drop 18) 0x1000#64 2

theorem row_loadK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap)
    (count : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧
      RegsPreserved [.x3,.x10,.x12,.x17,.x19,.x20,.x21,.x23,.x26] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x3 = s.getReg .x21 ∧
      t.getReg .x19 = s.getReg .x10 ∧ t.getReg .x10 = s.getReg .x21 ∧
      t.getReg .x12 = s.getReg .x24 ∧ t.getReg .x17 = 0 ∧ t.getReg .x23 = 135 ∧
      t.getReg .x26 = W cap ∧ t.getReg .x20 = W n ∧ t.getReg .x21 = W eb := by
  have link : CodeAt im pc (rowsSetup.take 9) := by
    have h := CodeAt.sub hc 0 9 (by decide)
    rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
    exact h
  have run := symRun_reloc rowLoad rfl link s hp (by
    simp only [Result.obligs,rowLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,fun _ => rfl,
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,rowLoad.res,RegFile.get,E.eval,BinOp.eval,
    row,W,bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24]
  all_goals
    first | rw [← limit] | rw [← count,countAt] | rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem row_ptrsK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc+36)
    (count : s.getReg .x20 = W n) (ptr : s.getReg .x21 = W eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+68 ∧ RegsPreserved [.x6,.x21,.x22] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x22 = W (candidates eb) ∧
      t.getReg .x21 = W (eb+24*n) := by
  have run := symRun_reloc rowPtrs rfl (CodeAt.sub hc 9 8 (by decide)) s hp trivial
  refine ⟨_,run,bv_reloc_off pc 36 4128 68 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · refine Eq.trans ?_ (candidate_index _ ptr bound)
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,BinOp.eval]
    exact BitVec.add_comm _ _
  · have sh (a : Nat) : W a <<< 3 = W (8*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    have twice (a : Nat) : W a <<< 1 = W (2*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),count,ptr,twice]
    rw [show W (2*n) + W n = W (2*n+n) from bv_ofNat_add _ _,sh,W,bv_ofNat_add]
    congr 1; omega

theorem row_targetsK (hc : CodeAt im pc rowsSetupK) (hp : s.pc = pc+68) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+80 ∧ RegsPreserved [.x30,.x31] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x30 &&& ~~~1#64 = pc+80+264 ∧
      t.getReg .x31 &&& ~~~1#64 = pc+80+232 := by
  let v := (s.setReg .x31 (s.pc+4)).setPC (pc+72)
  have hf : fetch im s = some (.base (.JAL .x31 4)) := (CodeAt.fetch_at hc 17 _ rfl s hp).trans rfl
  have step : ordinaryStep s (.base (.JAL .x31 4)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,hp,BitVec.add_assoc]
    rfl
  have go : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have gv : RegsPreserved [.x31] s v :=
    setReg_regsPreserved (clob := [.x31]) (rd := .x31) (by decide) s (s.pc+4)
  have run := symRun_reloc rowTargetsK rfl (CodeAt.sub hc 18 2 (by decide)) v rfl trivial
  have g : RegsPreserved [.x30,.x31] v
      (rowTargetsK.res.st.toState v (rowTargetsK.res.pc.eval v + ((pc+72)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,go.trans run,bv_reloc_off pc 72 4104 80 rfl,gv.trans g (by decide) (fun _ x => x),
    fun _ => rfl,?_,?_⟩
  · change (s.pc+4+272#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+344)%2^64%2=0; omega
  · change (s.pc+4+240#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+312)%2^64%2=0; omega

def rowBaseK (pc : Word) : Word := pc+0xffffffffffffffa4#64

theorem row_baseK (pc : Word) : rowBaseK pc+172 = pc+80 := bvK1 pc rfl

theorem RowInputs.setupK (hc : CodeAt im pc rowsSetupK) (hp : orig.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) :
    ∃ t, Steps im orig 20 20 t ∧ t.pc = pc+80 ∧
      BatchLeftAt (RowGate orig (rowBaseK pc) i cap F a b) t a.2.2 cap F [] := by
  obtain ⟨_,_,u⟩ := d.queued
  obtain ⟨w,load,pw,gw,mw,left,right,base,idx,side,rad,quota,count,ptr⟩ :=
    row_loadK hc hp u.bounds.high u.here.row d.slab.limit d.slab.count d.slab.ptr
  have bound : d3.entry i < MEMORY_BYTES := by
    have := d.geometry.2.1
    unfold MEMORY_BYTES; omega
  obtain ⟨v,ptrs,pv,gv,mv,dst,next⟩ := row_ptrsK hc pw count ptr bound
  obtain ⟨t,targets,pt,gt,mt,branch,target⟩ := row_targetsK hc pv
  have same (j : Word) : t.getMem j = orig.getMem j := (mt j).trans ((mv j).trans (mw j))
  have g : RegsPreserved [.x6,.x21,.x22,.x30,.x31] w t := gv.trans gt (by decide) (by decide)
  have eb : pc+80+264 = rowBaseK pc+436 :=
    (bvK1 pc (show (80:Word)+264 = 344 from rfl)).trans (bvK1 pc (show (0xffffffffffffffa4:Word)+436 = 344 from rfl)).symm
  have et : pc+80+232 = rowBaseK pc+404 :=
    (bvK1 pc (show (80:Word)+232 = 312 from rfl)).trans (bvK1 pc (show (0xffffffffffffffa4:Word)+404 = 312 from rfl)).symm
  refine ⟨t,(load.trans ptrs).trans targets,pt,(g _ (by decide)).trans (idx.trans u.head),
    (g _ (by decide)).trans quota,⟨(u.here.keep gw (by decide)).keep g (by decide),
    (g _ (by decide)).trans (gw _ (by decide)),(g _ (by decide)).trans (left.trans u.base),
    (g _ (by decide)).trans (right.trans u.slab),(g _ (by decide)).trans side,
    (g _ (by decide)).trans rad,branch.trans eb,target.trans et,by simp,by simp,List.prefix_rfl,
    d.slab.data.move (fun _ _ _ => same _),(g _ (by decide)).trans count,
    (gt _ (by decide)).trans next,(gt _ (by decide)).trans dst,?_,fun p _ => same p⟩,
    List.suffix_refl _,(g _ (by decide)).trans (base.trans u.base),
    fun j hj => (same _).trans (d.marks j hj)⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero _ hj)

def useCodeK := rowsSetupK ++ rowsCodeK ++ publishCode
theorem use_lengthK : useCodeK.length = 143 := rfl

theorem use_run_countedK (hc : CodeAt im pc useCodeK) (lb : CodeAt im (pc+784) leftBodyK) (hp : s.pc = pc)
    (d : RowInputs s i m cap k x n F a b) (ends : List (List Node)) (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (20+(rowsBillK a cap F+5))
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+572 ∧ RowDone s t i cap n F b z.1 z.2 := by
  have setup : CodeAt im pc rowsSetupK := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 20 (by decide)
  have body : CodeAt im (pc+80) rowsCodeK := CodeAt.sub hc 20 118 (by decide)
  have stores : CodeAt im (pc+552) publishCode := CodeAt.sub hc 138 5 (by decide)
  have lb' : CodeAt im (pc+80+704) leftBodyK := by
    rw [bvK1 pc (show (80:Word)+704 = 784 from rfl)]; exact lb
  obtain ⟨u,go,pu,gate⟩ := d.setupK setup hp
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind (rows_run_countedK body lb' (row_baseK pc) pu d ends gate nd) (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,distinct,valid,quota,h⟩
  obtain ⟨t,save,pt,done⟩ := h.finish stores (pv.trans (bvK1 pc rfl)) d distinct valid
  rw [show rowsBillK a cap F+5-c = 5+(rowsBillK a cap F-c) by omega]
  exact Amt.steps save le_rfl le_rfl (Amt.pure ⟨paid,pt.trans (bvK1 pc rfl),done⟩)

theorem RowDone.completed (h : RowDone orig t i cap n F b es J) {A : PSt} {B : PSt}
    {old : PSt} {pairs : List (Nat × Nat)}
    (hi : i < 412) (size : d3.capacity i = cap) (len : F.length ≤ cap)
    (pre : old.es <+: F) (start : old.es.length = n) :
    Completed t i old (.join es A B st pairs,F.length,loneP es J) := by
  rw [← size] at h len
  have wait := h.waiting
  exact ⟨pre.trans h.pre,pre.length_le,h.pre.length_le,len,
    by rw [if_pos hi]; exact wait.room,by rw [start]; exact h.links,false,wait⟩

def isLeaf : Tr → Bool
  | .tip _ => true
  | .join .. => false

theorem batch_entries (h : Batch s l i L) :
    EntsAt s (d3.entry i) (L.es.mapIdx (record (isLeaf l))) := by
  cases l <;> cases L
  · exact h.2.2.2.2.data
  · exact h.elim
  · exact h.elim
  · exact h.2.2.2.1.data

theorem batch_relocate (h : Batch s l i L) (il : 2 ≤ i)
    (desc : d3.top.Descriptors t ys)
    (top : EntsAt t (d3.entry i) (L.es.mapIdx (record (isLeaf l))))
    (rest : ∀ j, 2*i ≤ j → j < 824 → Eqr s t (d3.entry j) (d3.bucket 1)) :
    Batch t l i L := by
  induction l generalizing i L with
  | tip =>
    cases L with
    | join => exact h.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := h
      exact ⟨hi,cap,lo,end',(desc.2 i il hi).2,read.high,top,by simp⟩
  | join m n l r hl hr =>
    cases L with
    | tip => exact h.elim
    | join es A B _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := h
      change i < 412 at hi
      have move {j : Nat} {C : PSt} {tr : Tr} (lo : 2*i ≤ j) (x : Batch s tr j C) :
          EntsAt t (d3.entry j) (C.es.mapIdx (record (isLeaf tr))) := by
        have b : j < 824 ∧ d3.entry j+24*C.es.length ≤ d3.bucket 1 := by
          cases tr <;> cases C
          · exact ⟨x.1,x.2.2.2.1⟩
          · exact x.elim
          · exact x.elim
          · have : j < 412 := x.1
            exact ⟨by omega,x.2.2.1⟩
        apply (batch_entries x).congr
        rw [List.length_mapIdx]
        exact fun p lp up => rest j lo b.1 p lp (up.trans_le b.2)
      exact ⟨hi,cap,end',⟨(desc.2 i il (by change i < 824; omega)).2,read.high,top,by simp⟩,
        hl left (by omega) (move le_rfl left) (fun j hj => rest j (by omega)),
        hr right (by omega) (move (by omega) right) (fun j hj => rest j (by omega))⟩

theorem Waiting.from_batch (h : Waiting t i cap tl L.es J)
    (data : Batch s l i L) (p : Payload s t (d3.entry i) L.es.length) :
    Waiting t i cap (isLeaf l) L.es J := by
  apply h.retag
  intro j hj
  obtain ⟨a,b,c,_⟩ := p j (by simpa using hj)
  simp only [EntAt,Val,a,b,c]
  exact batch_entries data j hj

theorem Waiting.indices (h : Waiting s i cap tl es U) : U.Nodup ∧ U.length ≤ cap := by
  obtain ⟨J,nd,_,le,rfl,_⟩ := h.list
  exact ⟨nd.filter _,(List.length_filter_le _ _).trans le⟩

def joinedCode (leave root : BitVec 32) := indexedCode leave root ++ useCode

theorem joined_length (leave root : BitVec 32) : (joinedCode leave root).length = 591 := rfl

theorem joined_link (hc : CodeAt im pc (joinedCode leave w)) :
    CodeAt im pc (indexedCode leave w) ∧ CodeAt im (pc+1620) useCode :=
  Survive.Fold91.split_code hc

def joinWrites (i m cap start : Nat) (a b : Top.Child) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+40),
   (d3.entry i+24*start,d3.entry i+48*cap),
   (candidates (d3.entry i),candidates (d3.entry i)+8*cap),
   (d3.bucket i,d3.bucket i+8*m),(d3.entry (2*i),d3.entry (2*i)+24*a.1.es.length),
   (d3.entry (2*i+1),d3.entry (2*i+1)+24*b.1.es.length),(0xf00000,0xf68000)]

def indexWrites (i m : Nat) (a b : Top.Child) :=
  arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b

theorem join_writes (d : RowInputs u i m cap k x n F a b)
    (len : n ≤ F.length)
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (pre : MemEqOutside (moreArea i m cap n a.2.1 b.2.1) orig s)
    (mid : MemEqOutside (indexWrites i m a b) s u)
    (last : MemEqOutside (useWrites i cap F b) u t) :
    MemEqOutside (joinWrites i m cap n a b) orig t := by
  intro p out
  have := d.rightSize
  have := d.slab.len
  rw [last,mid,pre]
  all_goals
    simp only [joinWrites,indexWrites,useWrites,moreArea,linksArea,rowArea,markArea,rowResult,
      tableArea,arrangeWrites,pairWrites,headPad,markPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out ⊢
    omega

theorem RowInputs.frame (d : RowInputs u i m cap k x n F a b)
    (h : MemEqOutside (joinWrites i m cap n a b) orig t) :
    RowFrame d3.top orig t ∧
    ∀ j, 2*i+1 < j → j < 824 → d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry j →
      Eqr orig t (d3.entry j) (d3.bucket 1) := by
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have hi := g.high
  have := d.slab.lo
  have := d.room
  have := g.first
  have := g.above
  have := Setup.top_bounds.1
  have := g.sep
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj off ho side
    change j < 824 at hj
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro z lo up
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro j _ _ lower
    apply Eqr.of_out h (by unfold MEMORY_BYTES; omega)
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem after_right (il : 2 ≤ i)
    (fit : b.1.es.length ≤ (if 2*i+1 < 412 then 2 else 1)*d3.capacity (2*i+1))
    (lo : 2*i+1 < j) (hi : j < 824) :
    d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have first : d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry (2*i+1+1) := by
    rw [slab_next (i := 2*i+1) (by omega) (by omega)]
    split_ifs at fit ⊢ <;> omega
  rcases eq_or_lt_of_le (show 2*i+1+1 ≤ j from lo) with e|lt
  · exact e ▸ first
  exact first.trans ((Nat.le_add_right ..).trans (WalkPlan.slab_before v (by omega) lt hi))

theorem Filled.ready (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort) (hp : s.pc = pc+708)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1620 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_tagged hc sa hp il rows fit smallL smallR room wr
      (left.from_batch ba post.keep.ldata) (right.from_batch bb post.keep.rdata)
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  refine ⟨t,n,c,run,le,price,pt,(gt _ (by decide)).trans (post.keep.regs _ (by decide)),mem,
    ⟨index,il,bound,by have := left.room; omega,by have := right.room; omega,loc.join.2.1,
      ?_,fun j hj => node_at wl hj⟩,queued⟩
  have frame := post.keep.inputs il hi
  have hdr : orig.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
    rows.2.2.2.2.2.2.1 (by omega)
  have := loc.1
  have := loc.2.1
  have := queued.bounds.first
  have := queued.bounds.sep
  have := queued.bounds.above
  have := Setup.top_bounds.1
  unfold W at hdr ⊢
  rw [mem,frame.row i (by change i < 824; omega) 16 (by decide) (by decide),hdr]
  · simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  · rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [arrangeWrites,pairWrites,tableArea,stateAddr,headPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem RowDone.slabs (h : RowDone u t i cap n F b es J)
    (d : RowInputs u i m cap k x n F a b) :
    Eqr u t (d3.entry (2*i)) (d3.bucket 1) := by
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have := g.first
  have := g.high
  have := d.room
  have := Setup.top_bounds.1
  apply Eqr.of_out h.mem (by unfold MEMORY_BYTES; omega)
  simp only [useWrites,rowArea,markArea,rowResult,stateAddr,markPad,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem RowDone.batch {pairs : List (Nat × Nat)}
    (h : RowDone u t i cap n F b es J)
    (d : RowInputs u i m cap k x n F a b) (data : Queued u i m (isLeaf l) (isLeaf r) a b)
    (size : d3.capacity i = cap) (desc : d3.top.Descriptors orig ys)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1)
    (fit : b.1.es.length ≤ (if 2*i+1 < 412 then 2 else 1)*d3.capacity (2*i+1))
    (mem : MemEqOutside (joinWrites i m cap n a b) orig t) :
    d3.top.Descriptors t ys ∧ Batch t (.join m cap l r) i (.join es a.1 b.1 st pairs) := by
  obtain ⟨frame,rest⟩ := d.frame mem
  have hd := frame.descriptors desc
  have same := h.slabs d
  have il := d.low
  have g := data.bounds
  have high := h.waiting.space
  have sep := g.sep
  have last := g.last
  have below (j : Nat) (lo : 2*i+1 < j) (hi : j < 824) :=
    rest j lo hi (after_right il fit lo hi)
  have left := data.left.data.congr (t := t) (by
    rw [List.length_mapIdx]; exact fun p lo hi => same p lo (by omega))
  have right := data.right.congr (t := t) (by
    rw [List.length_mapIdx]; exact fun p lo hi => same p (by omega) (by omega))
  refine ⟨hd,g.high,size,high,⟨h.waiting.ptr,?_,h.waiting.data.1,by simp⟩,
    batch_relocate ba (by omega) hd left (fun j lo => below j (by omega)),
    batch_relocate bb (by omega) hd right (fun j lo => below j (by omega))⟩
  rw [List.length_mapIdx]
  exact high.trans (by decide)

def joinBill (i m cap start st : Nat) (a b : Top.Child) :=
  77*(cap-start)+167*(a.2.1+b.2.1-st)+16 +
  (arrangeBill i m+53*b.2.2.length+7+28+3*(a.1.es.length+b.1.es.length)+12*cap) +
  (20+(3+67*a.2.2.length+36*cap+74*cap+5))

noncomputable def joinBody (c : Ctx) (m cap k x : Nat) (a b : Top.Child) (es : List PEnt)
    (st : Nat) (pairs : List (Nat × Nat)) := do
  let F ← moreP c m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
    (cap+a.2.1+b.2.1) es st pairs
  let (out,indices) ← useP c k x a.1 b.1 F ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []
  pure (PSt.join out a.1 b.1 st pairs,F.length,loneP out indices)

theorem batchP_join (c : Ctx) (m cap k x : Nat) (l r : Tr) (es : List PEnt)
    (A B : PSt) (st : Nat) (pairs : List (Nat × Nat)) :
    batchP c (.join m cap l r) k x (.join es A B st pairs) =
      (batchP c l (k-1) (2*x) A >>= fun a =>
        batchP c r (k-1) (2*x+1) B >>= fun b =>
          joinBody c m cap k x a b es st pairs) := by
  rw [batchP]
  rfl

theorem join_child_counted {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBill i m cap es.length st a b) fun t z _ calls =>
        calls+es.length ≤ 2*cap ∧ (∃ out, z.1 = .join out a.1 b.1 st pairs) ∧
        t.pc = pc+2364 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  obtain ⟨indexed,scan⟩ := joined_link hc
  have pre := child_completion (child_queue_link (indexed_link indexed).1).1
  have more := join_from_children pre il loc wl wr hp id cur index total left right
    ca cb queues even rows slab mi
  unfold joinBody joinBill
  refine Amt.bind more (by omega) ?_
  rintro v F cost calls price ⟨pv,len,filled⟩
  obtain ⟨u,n,c,sort,le,fee,pu,stack,mem,d,data⟩ :=
    filled.ready indexed sa pv il rows loc ca.fit ca.upper cb.upper room wl wr ba bb
  obtain ⟨_,post⟩ := filled.post
  obtain ⟨_,wait⟩ := filled.right
  have run := use_run_counted scan pu d ys wait.indices.1
  have bill := d.slab.len
  unfold rowsBill at run
  unfold tableBill at fee
  refine (Amt.steps (k1 := c) (K := (20+(3+67*a.2.2.length+36*F.length+74*cap+5)))
    sort le le_rfl ?_).mono (by omega) (fun _ _ _ _ _ z => z)
  refine Amt.bind run le_rfl ?_
  rintro t ⟨out,J⟩ used hashes bound ⟨paid,pt,res⟩
  have writes := join_writes d filled.pre.length_le ca.upper cb.upper post.keep.mem mem res.mem
  have size : d3.capacity i = cap := rows.2.2.1
  obtain ⟨desc',batch⟩ := res.batch (st := st) (pairs := pairs) d data size desc ba bb cb.fit writes
  exact Amt.pure ⟨by omega,⟨out,rfl⟩,pt.trans (BitVec.add_assoc ..),res.stack.trans stack,res.here,desc',res.full,
    res.completed data.bounds.high size bill filled.pre rfl,batch,writes⟩

theorem join_child {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCode leave w)) (sa : CodeAt im (sortSiteS (pc+804+32)) CODE_sort)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBill i m cap es.length st a b) fun t z _ _ =>
        t.pc = pc+2364 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  exact (join_child_counted hc sa il loc wl wr hp id cur index total left right ca cb queues even rows slab
    mi desc room ba bb).mono le_rfl (fun _ _ _ _ _ p => p.2.2)

def downCode : List (BitVec 32) :=
  [0x00200413,0x00040937,0x19c00313,0x02647863,0x00741313,
   0x01230333,0x01836383,0x05836e03,0x01c383b3,0x00f70e37,
   0x00341313,0x01c30333,0x00733023,0x00141413,0xfcdff06f]

def upCode : List (BitVec 32) :=
  [0x00300313,0x04640c63,0x00147313,0x04030463,0x00145413,0x00040937,
   0x0ce00313,0x00647c63,0x00741313,0x01230333,0x01c36183,0x05c36203,
   0x00c0006f,0x00500193,0x00500213,0x00418ab3,0x00f70e37,0x00341313,
   0x01c30333,0x00033d03,0xe74ff06f,0x00140413,0xe34ff06f,0x00100413,
   0x00040937,0x985ff06f]

def schedule (root : BitVec 32) := downCode ++ joinedCode 0x61c0006f root ++ upCode
def keygenTail := schedule 0x981ff06f
def signerTail := schedule 0xf5cff06f

theorem schedule_length (root : BitVec 32) : (schedule root).length = 632 := rfl

theorem schedule_link (hc : CodeAt im pc (schedule w)) :
    CodeAt im pc downCode ∧ CodeAt im (pc+60) (joinedCode 0x61c0006f w) ∧
    CodeAt im (pc+2424) upCode := by
  obtain ⟨first,last⟩ := Survive.Fold91.split_code hc
  obtain ⟨a,b⟩ := Survive.Fold91.split_code first
  exact ⟨a,b,last⟩

theorem keygen_jump : MatchJump (0x1f54+864) (0x1c34+504) 0x981ff06f :=
  ⟨BitVec.ofInt 21 (-1664),rfl,rfl⟩

theorem signer_jump : MatchJump (0x39cc+864) (0x3488+504) 0xf5cff06f :=
  ⟨BitVec.ofInt 21 (-2212),rfl,rfl⟩

end RowsLoop

section Traversal
variable {w : BitVec 32} {a b : Top.Child} {pairs : List (Nat × Nat)}
  {base sp : Word} {v : MachineState}

def checkpoint (i : Nat) := 0xf70000+8*i

shrincs_block downFirst := symRun {} (downCode.take 1) 4096#64 1
shrincs_block downTest := symRun {} ((downCode.drop 1).take 3) 4096#64 3
shrincs_block downPtrs := symRun {} ((downCode.drop 4).take 2) 4096#64 2
shrincs_block downRead := symRun {} ((downCode.drop 6).take 6) 4096#64 6
shrincs_block downSave := symRun {} (downCode.drop 12) 4096#64 3

theorem schedule_start (hc : CodeAt im pc downCode) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W 2 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (downCode.take 1) := by simpa using CodeAt.sub hc 0 1 (by decide)
  exact ⟨_,symRun_reloc downFirst rfl link s hp trivial,bv_reloc_pc0 pc 4,rfl,rfl,fun _ => rfl⟩

theorem schedule_test (hc : CodeAt im pc downCode) (hp : s.pc = pc+4)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i < 412 then pc+16 else pc+60) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc downTest rfl (CodeAt.sub hc 1 3 (by decide)) s hp trivial,?_,
    id,rfl,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 4152#64 else 4108#64) + (pc+4-4096#64) = _
  have lt : (!(s.getReg .x8).ult 412#64) = true ↔ ¬ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 4 4108 16 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 4 4152 60 rfl

theorem child_ptr (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    (s.getReg .x8 <<< 7) + s.getReg .x18 = W (stateAddr (2*i)) := by
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem checkpoint_ptr (id : s.getReg .x8 = W i) :
    (s.getReg .x8 <<< 3) + 0xf70000#64 = W (checkpoint i) := by
  rw [id,BitVec.add_comm]
  unfold W checkpoint
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem read_length (row : s.getReg .x6 = W (stateAddr (2*i))) (e : Nat) :
    (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x6+W (64*e+24))) =
      W (countAt s (stateAddr (2*i+e))) := by
  rw [row,W,bv_ofNat_add]
  rw [show stateAddr (2*i)+(64*e+24) = stateAddr (2*i+e)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp [countAt,UnOp.eval,LoadKind.fromWord]

theorem descend_read (hc : CodeAt im pc downCode) (hp : s.pc = pc+16)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) (hi : i < 412) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+48 ∧ t.getReg .x8 = W i ∧
      t.getReg .x6 = W (checkpoint i) ∧
      t.getReg .x7 = W (countAt s (stateAddr (2*i))+countAt s (stateAddr (2*i+1))) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have first := symRun_reloc downPtrs rfl (CodeAt.sub hc 4 2 (by decide)) s hp trivial
  let v := downPtrs.res.st.toState s (downPtrs.res.pc.eval s + (pc+16-4096#64))
  have pv : v.pc = pc+24 := bv_reloc_off pc 16 4104 24 rfl
  have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id tbl
  have next := symRun_reloc downRead rfl (CodeAt.sub hc 6 6 (by decide)) v pv (by
    simp only [Result.obligs,downRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,first.trans next,bv_reloc_off pc 24 4120 48 rfl,id,checkpoint_ptr id,?_,rfl,fun _ => rfl⟩
  exact (congrArg₂ (· + ·) (read_length row 0) (read_length row 1)).trans (bv_ofNat_add ..)

theorem descend_run (hc : CodeAt im pc downCode) (hp : s.pc = pc+4)
    (id : s.getReg .x8 = W i) (hi : i < 412)
    (eq : countAt s (stateAddr (2*i))+countAt s (stateAddr (2*i+1)) = st) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getMem (W (checkpoint i)) = W st ∧
      ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,tbl,sv,mv⟩ := schedule_test hc hp id (by omega)
  rw [if_pos hi] at pv
  obtain ⟨u,b,pu,iu,addr,val,su,mu⟩ := descend_read hc pv iv tbl hi
  simp only [countAt,mv] at val
  unfold countAt at eq
  rw [eq] at val
  have link : CodeAt im (pc+48) (downCode.drop 12) := CodeAt.sub hc 12 3 (by decide)
  have last := symRun_reloc downSave rfl link u pu (by
    simp only [Result.obligs,downSave.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := downSave.res.st.toState u (downSave.res.pc.eval u + (pc+48-4096#64))
  have mem (p : Word) : t.getMem p = if p = W (checkpoint i) then W st else s.getMem p := by
    simp [t,SymState.toState_getMem,downSave.res,memEval,Addr.eval,E.eval,addr,val,mu,mv]
  refine ⟨t,(a.trans b).trans last,bv_reloc_off pc 48 4052 4 rfl,?_,su.trans sv,
    by rw [mem,if_pos rfl],fun p ne => by rw [mem,if_neg ne]⟩
  change u.getReg .x8 <<< 1 = _
  rw [iu]
  apply BitVec.eq_of_toNat_eq
  simp [W,Nat.shiftLeft_eq]; omega

shrincs_block upRootTest := symRun {} (upCode.take 2) 4096#64 2
shrincs_block upParity := symRun {} ((upCode.drop 2).take 2) 4096#64 2
shrincs_block upSibling := symRun {} ((upCode.drop 21).take 2) 4096#64 2
shrincs_block upRoot := symRun {} (upCode.drop 23) 4096#64 3

theorem up_test (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+92 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc upRootTest rfl link s hp trivial,?_,id,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4188#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 92
  · exact bv_reloc_pc0 pc 8

theorem up_test_side (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+84 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test hc hp id hi
  rw [if_neg ne] at pv
  refine ⟨_,run.trans (symRun_reloc upParity rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,sv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4172#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4172 84 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_run (hc : CodeAt im (pc+2424) upCode) (hp : s.pc = pc+2424)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test_side hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSibling rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2424 _]
    exact bv_reloc_off pc 2508 1592 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

theorem root_run (hc : CodeAt im (pc+2424) upCode) (hp : s.pc = pc+2424)
    (id : s.getReg .x8 = W 3) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+864 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,sv,mv⟩ := up_test hc hp id (by decide)
  rw [if_pos rfl] at pv
  refine ⟨_,run.trans (symRun_reloc upRoot rfl (CodeAt.sub hc 23 3 (by decide)) v pv trivial),
    ?_,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 2424 _]
  exact bv_reloc_off pc 2516 2444 864 rfl

shrincs_block upParent := symRun {} ((upCode.drop 4).take 4) 4096#64 4
shrincs_block upPtrs := symRun {} ((upCode.drop 8).take 2) 4096#64 2
shrincs_block upRead := symRun {} ((upCode.drop 10).take 3) 4096#64 3
shrincs_block upFive := symRun {} ((upCode.drop 13).take 2) 4096#64 2
shrincs_block upSum := symRun {} ((upCode.drop 15).take 4) 4096#64 4
shrincs_block upRestore := symRun {} ((upCode.drop 19).take 2) 4096#64 2

theorem parent_run (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if i < 206 then pc+32 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test_side hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_,run.trans (symRun_reloc upParent rfl (CodeAt.sub hc 4 4 (by decide)) v pv trivial),
    ?_,shift,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4112#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4112 32 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

def prefixCount (s : MachineState) (i : Nat) := if i < 412 then fullCount s i else 5

theorem read_prefix (row : s.getReg .x6 = W (stateAddr (2*i))) (e : Nat) :
    (UnOp.ld LoadKind.wu 4).eval (s.getMem (s.getReg .x6+W (64*e+24))) =
      W (fullCount s (2*i+e)) := by
  rw [row,W,bv_ofNat_add]
  rw [show stateAddr (2*i)+(64*e+24) = stateAddr (2*i+e)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp [fullCount,UnOp.eval,LoadKind.fromWord,W]

theorem read_both (hc : CodeAt im pc upCode)
    (hp : s.pc = if i < 206 then pc+32 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : s.getReg .x18 = 0x40000) (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 5 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrs rfl (CodeAt.sub hc 8 2 (by decide)) s hp trivial
    let v := upPtrs.res.st.toState s (upPtrs.res.pc.eval s + (pc+32-4096#64))
    have pv : v.pc = pc+40 := bv_reloc_off pc 32 4104 40 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id tbl
    have next := symRun_reloc upRead rfl (CodeAt.sub hc 10 3 (by decide)) v pv (by
      simp only [Result.obligs,upRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,le_rfl,bv_reloc_off pc 40 4116 60 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨_,_,symRun_reloc upFive rfl (CodeAt.sub hc 13 2 (by decide)) s hp trivial,
      by decide,bv_reloc_off pc 52 4104 60 rfl,id,rfl,rfl,rfl,fun _ => rfl⟩

theorem ascend_run (hc : CodeAt im (pc+2424) upCode) (hp : s.pc = pc+2424)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,tbl,sv,mv⟩ := parent_run hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_both hc pv iv tbl hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSum rfl (CodeAt.sub hc 15 4 (by decide)) u pu trivial
  let z := upSum.res.st.toState u (upSum.res.pc.eval u + (pc+2424+60-4096#64))
  have pz : z.pc = pc+2424+76 := bv_reloc_off (pc+2424) 60 4112 76 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestore rfl (CodeAt.sub hc 19 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 8+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2424 _]
    exact bv_reloc_off pc 2500 1656 60 rfl
  · simp only [SymState.toState_getReg,upRestore.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)

shrincs_block tipJump := symRun {} [0x61c0006f#32] 4096#64 1

theorem tip_leave (hc : CodeAt im pc (joinedCode 0x61c0006f w))
    (hp : s.pc = pc+792) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+2364 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_route (indexed_link (joined_link hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  have link : CodeAt im (pc+800) [0x61c0006f#32] := CodeAt.sub hc 200 1 (by change _ ≤ 591; decide)
  exact ⟨_,run.trans (symRun_reloc tipJump rfl link v pv trivial),bv_reloc_off pc 800 5660 2364 rfl,
    (gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

def slots (i : Nat) := (if i < 412 then 2 else 1)*d3.capacity i

theorem slot_before (il : 2 ≤ i) (lt : i < j) (hi : j < 824) :
    d3.entry i + 24*slots i ≤ d3.entry j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have step : d3.entry i + 24*slots i = d3.entry (i+1) := by
    rw [slab_next il (by omega),slots]; split <;> omega
  rw [step]
  rcases eq_or_lt_of_le (show i+1 ≤ j from lt) with e|h
  · rw [e]
  exact (Nat.le_add_right ..).trans (WalkPlan.slab_before v (by omega) h hi)

theorem bucket_before (il : 2 ≤ i) (lt : i < j) (hi : j < 412) :
    d3.bucket i + 8*d3.modulus i ≤ d3.bucket j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have step (k : Nat) (kl : 2 ≤ k) (kh : k+1 < 412) :
      d3.bucket k + 8*d3.modulus k ≤ d3.bucket (k+1) := by
    have h := (v.2 k (by omega) (by change k < 412; omega)).2.2.2
    rw [if_neg (by change k ≠ 411; omega)] at h
    exact h
  induction j, lt using Nat.le_induction with
  | base => exact step i il hi
  | succ k le ih => exact (ih (by omega)).trans ((Nat.le_add_right ..).trans (step k (by omega) hi))

structure Span (i : Nat) : Prop where
  low : 2 ≤ i
  high : i < 824
  lo : 0x700000 ≤ d3.entry i
  size : d3.capacity i ≤ slots i
  endAt : d3.entry i+24*slots i ≤ 0x98ec00
  dst : 0xdb0000 ≤ candidates (d3.entry i)
  last : candidates (d3.entry i)+8*d3.capacity i ≤ 0xf00000
  bucket : i < 412 → 0x98ec00 ≤ d3.bucket i ∧ d3.bucket i+8*d3.modulus i ≤ 0xdad2a0

theorem span_of (il : 2 ≤ i) (hi : i < 824) : Span i := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have size : d3.capacity i ≤ slots i := by unfold slots; split <;> omega
  have room : d3.entry i+24*d3.capacity i ≤ 0x98ec00 :=
    (WalkPlan.entry_room v il hi).trans_eq Setup.top_bounds.1
  have c := candidates_space lo room
  refine ⟨il,hi,lo,size,?_,c.2.1,c.2.2,fun h => ?_⟩
  · by_cases h : i < 412
    · have a := slot_before (j := i+1) il (by omega) (by omega)
      have b : d3.entry (i+1)+24*d3.capacity (i+1) ≤ 0x98ec00 :=
        (WalkPlan.entry_room v (by omega) (by change i+1 < 824; omega)).trans_eq Setup.top_bounds.1
      omega
    · simpa only [slots,if_neg h,one_mul] using room
  · have b := WalkPlan.bucket_room v (i := i) (by omega) h
    exact ⟨Setup.top_bounds.1.symm.trans_le b.1,b.2⟩

def owns (i z : Nat) :=
  (stateAddr i+24 ≤ z ∧ z < stateAddr i+40) ∨
  (d3.entry i ≤ z ∧ z < d3.entry i+24*slots i) ∨
  (i < 412 ∧ d3.bucket i ≤ z ∧ z < d3.bucket i+8*d3.modulus i) ∨
  (candidates (d3.entry i) ≤ z ∧ z < candidates (d3.entry i)+8*d3.capacity i) ∨
  z = checkpoint i

def sharedArea (z : Nat) := (0x1000 ≤ z ∧ z < 0x1060) ∨ (0xf00000 ≤ z ∧ z < 0xf68000)

variable {z : Nat}

theorem Span.limits (a : Span i) (h : owns i z) :
    ((0x40000 ≤ z ∧ z < 0x50000) ∨ (0x700000 ≤ z ∧ z < 0xf00000) ∨
      (0xf70000 ≤ z ∧ z < 0xf72000)) ∧ ¬sharedArea z := by
  have := a.lo
  have := a.high
  have := a.endAt
  have := a.dst
  have := a.last
  unfold sharedArea
  rcases h with h|h|h|h|h
  · unfold stateAddr at h; omega
  · omega
  · have := a.bucket h.1; omega
  · omega
  · unfold checkpoint at h; omega

theorem Span.unique (a : Span i) (b : Span j) (hi : owns i z) (hj : owns j z) : i = j := by
  suffices ∀ i j, Span i → Span j → i < j → owns i z → owns j z → False by
    rcases lt_trichotomy i j with h|h|h
    · exact (this i j a b h hi hj).elim
    · exact h
    · exact (this j i b a h hj hi).elim
  intro i j a b lt x y
  have sep := slot_before a.low lt b.high
  have c := candidates_before sep
  have d : j < 412 → d3.bucket i+8*d3.modulus i ≤ d3.bucket j := bucket_before a.low lt
  have := a.size
  obtain ⟨_,_,_,_,_,_,_,ba⟩ := a
  obtain ⟨_,_,_,_,_,_,_,bb⟩ := b
  rcases x with x|x|x|x|x <;> rcases y with y|y|y|y|y <;>
    (try simp only [stateAddr,checkpoint] at x y) <;>
    try have := ba x.1
  all_goals try have := bb y.1
  all_goals try have := d y.1
  all_goals omega

def Touch (i n z : Nat) := sharedArea z ∨
  ∃ j, Span j ∧ Sub i j ∧ owns j z ∧
    (j = i → z < d3.entry i ∨ d3.entry i+24*n ≤ z)

structure Foot (i n : Nat) (s t : MachineState) : Prop where
  stack : t.getReg .x2 = s.getReg .x2
  mem : ∀ p : Word, ¬Touch i n p.toNat → t.getMem p = s.getMem p

theorem Foot.same (sp : t.getReg .x2 = s.getReg .x2) (mem : ∀ p, t.getMem p = s.getMem p) :
    Foot i n s t := ⟨sp,fun p _ => mem p⟩

theorem Foot.trans (a : Foot i n s t) (b : Foot i n t u) : Foot i n s u :=
  ⟨b.stack.trans a.stack,fun p h => (b.mem p h).trans (a.mem p h)⟩

theorem Foot.up {e : Nat} (h : Foot (2*i+e) n s t) (il : 1 ≤ i) (he : e < 2) :
    Foot i j s t := by
  refine ⟨h.stack,fun p out => h.mem p (fun touch => out ?_)⟩
  rcases touch with a|⟨k,ak,sub,own,_⟩
  · exact Or.inl a
  exact Or.inr ⟨k,ak,sub.upZ he,own,by have := sub.geZ; omega⟩

theorem Touch.limits (h : Touch i n z) :
    (0x1000 ≤ z ∧ z < 0x1060) ∨ (0x40000 ≤ z ∧ z < 0x50000) ∨ (0x700000 ≤ z ∧ z < 0xfa0000) := by
  rcases h with h|⟨j,a,_,own,_⟩
  · unfold sharedArea at h; omega
  · have := (a.limits own).1; omega

theorem Foot.out (h : Foot i n s t) : MemEqOutside writes s t := by
  intro p out
  apply h.mem
  intro e
  have := e.limits
  simp [writes] at out
  omega

theorem Foot.rows (h : Foot i n s t) : RowFrame d3.top s t := by
  constructor
  · intro j hi off ho side
    change j < 824 at hi
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    rintro (a|⟨k,b,_,own,_⟩)
    · unfold sharedArea stateAddr at a; omega
    · have low := b.lo
      have dst := b.dst
      unfold owns stateAddr at own
      rcases own with h|h|h|h|h
      · omega
      · omega
      · have := b.bucket h.1; omega
      · omega
      · unfold checkpoint at h; omega
  · intro z lo hi
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    intro a; have := a.limits; omega

theorem Foot.keep (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j)
    (own : owns j z) : t.getMem (W z) = s.getMem (W z) := by
  have bound := a.limits own
  apply h.mem
  rw [W,bv_ofNat_toNat_of_lt (by omega)]
  rintro (temp|⟨k,b,desc,other,_⟩)
  · exact bound.2 temp
  · exact sub ((b.unique a other own) ▸ desc)

theorem Foot.original (h : Foot i n s t) (a : Span i) (size : n ≤ slots i) :
    Eqr s t (d3.entry i) (d3.entry i+24*n) := by
  intro z lo hi
  have own : owns i z := Or.inr (Or.inl ⟨lo,by omega⟩)
  have bound := a.limits own
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  rintro (temp|⟨k,b,_,other,rest⟩)
  · exact bound.2 temp
  · have := rest (b.unique a other own); omega

theorem Foot.saved (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    t.getMem (W (checkpoint j)) = s.getMem (W (checkpoint j)) :=
  h.keep a sub (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem Foot.before (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) {len : Nat}
    (size : len ≤ slots j) : Eqr s t (d3.entry j) (d3.entry j+24*len) :=
  fun _ lo hi => h.keep a sub (Or.inr (Or.inl ⟨lo,by omega⟩))

theorem Foot.header (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    Eqr s t (stateAddr j+24) (stateAddr j+40) :=
  fun _ lo hi => h.keep a sub (Or.inl ⟨lo,hi⟩)

theorem Foot.store (a : Span i) (size : n ≤ slots i) (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  rintro rfl
  have := a.high
  have := a.endAt
  rw [W,bv_ofNat_toNat_of_lt (by unfold checkpoint; omega)] at out
  exact out (Or.inr ⟨i,a,Sub.reflZ _,Or.inr (Or.inr (Or.inr (Or.inr rfl))),
    by unfold checkpoint; omega⟩)

theorem Foot.ofTip (a : Span i) (cap5 : d3.capacity i = 5) (size : n ≤ 5)
    (sp : t.getReg .x2 = s.getReg .x2) (mem : MemEqOutside (tipWrites i n) s t) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  have := a.lo
  have := a.high
  have := a.dst
  have := a.size
  have := a.endAt
  have local' : ¬(owns i p.toNat ∧ (p.toNat < d3.entry i ∨ d3.entry i+24*n ≤ p.toNat)) :=
    fun h => out (Or.inr ⟨i,a,Sub.reflZ _,h.1,fun _ => h.2⟩)
  have work : ¬sharedArea p.toNat := fun h => out (Or.inl h)
  simp only [tipWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold sharedArea at work
  unfold owns at local'
  unfold stateAddr at *
  omega

theorem Foot.join (a : Span i) (hi : i < 412) (size : n ≤ cap)
    (eq : d3.capacity i = cap) (modulus : d3.modulus i = m) {A B : Top.Child}
    (la : A.1.es.length ≤ slots (2*i)) (rb : B.1.es.length ≤ slots (2*i+1))
    (sp : t.getReg .x2 = s.getReg .x2) (mem : MemEqOutside (joinWrites i m cap n A B) s t) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  have il := a.low
  have loc : ¬(owns i p.toNat ∧ (p.toNat < d3.entry i ∨ d3.entry i+24*n ≤ p.toNat)) :=
    fun h => out (Or.inr ⟨i,a,Sub.reflZ _,h.1,fun _ => h.2⟩)
  have sub (e : Nat) (he : e < 2) (len : Nat) (le : len ≤ slots (2*i+e)) :
      p.toNat < d3.entry (2*i+e) ∨ d3.entry (2*i+e)+24*len ≤ p.toNat := by
    by_contra! h
    exact out (Or.inr ⟨_,span_of (by omega : 2 ≤ 2*i+e) (by omega),(Sub.reflZ _).upZ he,
      Or.inr (Or.inl ⟨h.1,by omega⟩),by omega⟩)
  have left := sub 0 (by decide) _ la
  rw [Nat.add_zero] at left
  have right := sub 1 (by decide) _ rb
  have work : ¬sharedArea p.toNat := fun h => out (Or.inl h)
  have := a.lo
  have := a.endAt
  have := a.dst
  have := a.bucket hi
  have span : slots i = 2*cap := by rw [slots,if_pos hi,eq]
  simp only [joinWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold sharedArea at work
  unfold owns at loc
  unfold stateAddr at *
  omega

def StableNode (i : Nat) (s t : MachineState) :=
  ∀ z, owns i z → z ≠ checkpoint i → t.getMem (W z) = s.getMem (W z)

theorem StableNode.trans (a : StableNode i s t) (b : StableNode i t u) : StableNode i s u :=
  fun z hz ne => (b z hz ne).trans (a z hz ne)

theorem StableNode.store (a : Span i)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    StableNode i s t := by
  intro z own ne
  have := a.limits own
  have := a.high
  apply mem
  intro e
  apply ne
  have eq := congrArg BitVec.toNat e
  simp only [W,BitVec.toNat_ofNat,checkpoint] at eq ⊢
  omega

theorem Foot.stable (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    StableNode j s t := fun _ own _ => h.keep a sub own

theorem StableNode.header (h : StableNode i s t) (a : Span i) :
    Eqr s t (stateAddr i+24) (stateAddr i+40) := by
  have := a.high
  exact fun z lo hi => h z (Or.inl ⟨lo,hi⟩) (by unfold stateAddr at hi; unfold checkpoint; omega)

theorem StableNode.entries (h : StableNode i s t) (a : Span i) (size : n ≤ slots i) :
    Eqr s t (d3.entry i) (d3.entry i+24*n) := by
  have := a.endAt
  exact fun z lo hi => h z (Or.inr (Or.inl ⟨lo,by omega⟩)) (by unfold checkpoint; omega)

theorem StableNode.pending (h : StableNode i s t) (a : Span i)
    (cur : Cursor d3 s i st pairs) (valid : ∀ p ∈ pairs, p.1 < L.es.length ∧ p.2 < R.es.length)
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    Cursor d3 t i st pairs := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := cur
  refine ⟨by rw [h.header a _ (by omega) (by omega),sel],xs,
    by rw [h.header a _ (by omega) (by omega),hd],Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at valid
  have v := valid _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at v
    exact fld_congr left v.1
  · rw [e]
    rw [if_pos (by omega)] at v
    exact fld_congr right v.2

theorem StableNode.children (h : StableNode i s t) (a : Span i) (hi : i < 412)
    (md : d3.modulus i = m) (q : Packed.Children d3 s i m L R)
    (lc : L.es.length ≤ slots (2*i)) (rc : R.es.length ≤ slots (2*i+1))
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    Packed.Children d3 t i m L R := by
  subst m
  have il := a.low
  have ba := ((show d3.top.Valid from Setup.plan_valid 3 0).2 i (by omega) hi).1
  have := a.bucket hi
  have := (span_of (by omega : 2 ≤ 2*i) (by omega)).endAt
  have := (span_of (by omega : 2 ≤ 2*i+1) (by omega)).endAt
  have bkt : Eqr s t (d3.bucket i) (d3.bucket i+8*d3.modulus i) :=
    fun z lo up => h z (Or.inr (Or.inr (Or.inl ⟨hi,lo,up⟩))) (by unfold checkpoint; omega)
  have bound : MEMORY_BYTES = 2^24 := rfl
  refine ⟨q.1.stage ba (by omega) (by decide) (by omega) ?_,
          q.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro z (⟨lo,up⟩|⟨lo,up⟩)
    · exact left z lo up
    · exact bkt z lo up
  · rintro z (⟨lo,up⟩|⟨lo,up⟩)
    · exact right z lo up
    · exact bkt z lo up

def Intact (i : Nat) (s t : MachineState) := ∀ j, Span j → Sub i j → StableNode j s t

theorem Intact.up {e : Nat} (h : Intact i s t) (he : e < 2) : Intact (2*i+e) s t :=
  fun j a sub => h j a (sub.upZ he)

theorem Intact.trans (a : Intact i s t) (b : Intact i t u) : Intact i s u :=
  fun j bnd sub => (a j bnd sub).trans (b j bnd sub)

theorem intact_same (mem : ∀ p, t.getMem p = s.getMem p) : Intact i s t :=
  fun _ _ _ _ _ _ => mem _

theorem Foot.other (h : Foot i n s t) (sep : ∀ j, Sub i j → Sub k j → False) :
    Intact k s t := fun j a sub => h.stable a fun e => sep j e sub

theorem lazy_size (rows : Rows d3.top s ys l i k x) (ev : Even l L) :
    L.es.length ≤ slots i := by
  have h : L.es.length ≤ l.cap := by
    cases l <;> cases L
    · exact ev
    · exact ev.elim
    · exact ev.elim
    · exact ev.1
  have : d3.capacity i = l.cap := rows.cap
  unfold slots; split <;> omega

theorem restored_count (h : Restored d3.top s l i L) : countAt s (stateAddr i) = L.es.length := by
  cases l <;> cases L
  · exact h.1
  · exact h.elim
  · exact h.elim
  · exact h.1

theorem Intact.restore (h : Intact i s t) (il : 2 ≤ i)
    (rows : Rows d3.top s ys l i k x) (data : Restored d3.top s l i L)
    (ev : Even l L) (wf : Wf l L) : Restored d3.top t l i L := by
  induction l generalizing i L k x with
  | tip cap =>
    cases L with
    | join => exact data.elim
    | tip es =>
      have a := span_of il rows.2.1
      have g := h i a (Sub.reflZ i)
      refine ⟨?_,data.2.move ?_⟩
      · unfold countAt; rw [g.header a _ (by omega) (by omega)]; exact data.1
      · rw [List.length_mapIdx]; exact g.entries a (lazy_size rows ev)
  | join m n l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es A B st ps =>
      have hi : i < 412 := rows.2.1
      have a := span_of il (by omega)
      have g := h i a (Sub.reflZ i)
      obtain ⟨_,_,_,md,_,_,_,rl,rr⟩ := (show Rows d3.top s ys (.join m n l r) i k x from rows)
      have u : Intact (2*i) s t := h.up (e := 0) (by decide)
      have v : Intact (2*i+1) s t := h.up (by decide)
      have lc := lazy_size rl ev.2.2.2.1
      have rc := lazy_size rr ev.2.2.2.2
      have le := (u _ (span_of (by omega) (by omega)) (Sub.reflZ _)).entries (span_of (by omega) (by omega)) lc
      have re := (v _ (span_of (by omega) (by omega)) (Sub.reflZ _)).entries (span_of (by omega) (by omega)) rc
      obtain ⟨cnt,marked,cur,q,left,right⟩ := data
      refine ⟨?_,marked.move ?_,g.pending a cur (L := A) (R := B) wf.2.1 le re,
        g.children a hi md q lc rc le re,hl u (by omega) rl left ev.2.2.2.1 wf.2.2.1,
        hr v (by omega) rr right ev.2.2.2.2 wf.2.2.2⟩
      · unfold countAt; rw [g.header a _ (by omega) (by omega)]; exact cnt
      · rw [List.length_mapIdx]; exact g.entries a (lazy_size rows ev)

theorem Intact.completed (h : Intact i s t) (span : Span i)
    (desc : d3.top.Descriptors t ys) (c : Completed s i L a) :
    Completed t i L a := by
  have g := h _ span (Sub.reflZ i)
  have old := g.header span
  have size : a.1.es.length ≤ slots i := c.fit
  have same := g.entries span size
  refine ⟨c.pre,c.lower,c.upper,c.small,c.fit,
    c.links.move (g.entries span (c.upper.trans size)),?_⟩
  obtain ⟨tip,v⟩ := c.waiting
  obtain ⟨J,nd,ok,le,eq,src,last⟩ := v.list
  refine ⟨tip,(desc.2 i span.low span.high).2,?_,v.data.move (by rwa [List.length_mapIdx]),
    v.space,v.room,J,nd,ok,le,eq,?_,?_⟩
  · unfold countAt; rw [old _ (by omega) (by omega)]; exact v.count
  · intro j hj
    have := span.last
    exact (g _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))
      (by unfold checkpoint; omega)).trans (src j hj)
  · unfold W; rw [old _ (by omega) (by omega)]; exact last

def Sized : Nat → PSt → Prop
  | i, .tip es => es.length ≤ slots i
  | i, .join es A B _ _ => es.length ≤ slots i ∧ Sized (2*i) A ∧ Sized (2*i+1) B

theorem node_move {tip : Bool} (h : Intact i s t) (desc : d3.top.Descriptors t ys)
    (a : Span i) (le : es.length ≤ slots i)
    (read : ListAt d3.top false s i (es.mapIdx (record tip))) :
    ListAt d3.top false t i (es.mapIdx (record tip)) :=
  ⟨(desc.2 i a.low a.high).2,read.high,read.data.congr
    (by rw [List.length_mapIdx]; exact (h i a (Sub.reflZ i)).entries a le),by simp⟩

theorem Intact.batch (h : Intact i s t) (il : 2 ≤ i)
    (desc : d3.top.Descriptors t ys) (sz : Sized i L) (data : Batch s l i L) : Batch t l i L := by
  induction l generalizing i L with
  | tip cap =>
    cases L with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,eq,lo,room,read⟩ := data
      exact ⟨hi,eq,lo,room,node_move h desc (span_of il hi) sz read⟩
  | join m cap l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es A B st ps =>
      obtain ⟨hi,eq,room,read,left,right⟩ := data
      change i < 412 at hi
      exact ⟨hi,eq,room,node_move h desc (span_of il (by omega)) sz.1 read,
        hl (h.up (e := 0) (by decide)) (by omega) sz.2.1 left,
        hr (h.up (by decide)) (by omega) sz.2.2 right⟩

def reserve (l : Tr) := 2*SFit.sortCost (2*l.cap)+300*l.cap

def traverseBill (l : Tr) (L : PSt) :=
  960*l.hardAt+(SFit.sortTree true l-SFit.sortTree false l)+1000*nodes l-192*tot L-reserve l

theorem sort_delta (l : Tr) :
    SFit.sortTree false l + 2*SFit.sortCost (2*l.cap) ≤ SFit.sortTree true l := by
  induction l <;> simp only [SFit.sortTree,SFit.sortNode,Tr.cap,if_true,Bool.false_eq_true,if_false] <;> omega

theorem traverse_exact (ev : Even l L) :
    traverseBill l L + reserve l + 192*tot L + SFit.sortTree false l =
      960*l.hardAt+SFit.sortTree true l+1000*nodes l := by
  have := Top.tot_hard ev
  have := sort_delta l
  have : l.cap ≤ l.hardAt := by cases l <;> simp only [Tr.hardAt,Tr.cap] <;> omega
  unfold traverseBill reserve
  omega

theorem inner_modulus (il : 2 ≤ i) (hi : i < 412) : d3.modulus i ≤ 256 := by
  have pos : 1 ≤ i.log2 := Nat.le_log2 (by omega) |>.mpr il
  have small : i.log2 < 9 := (Nat.log2_lt (by omega)).mpr (by omega)
  have bound : mMod 3 (i.log2+1) ≤ 256 := by
    generalize i.log2 = d at *
    interval_cases d <;> decide
  change TopE.modulus 3 i.log2 i ≤ 256
  unfold TopE.modulus
  rw [if_neg (by decide : ¬4 ≤ 3)]
  split_ifs <;> first | exact bound | decide

theorem Completed.length (c : Completed s i L a) : a.2.2.length ≤ d3.capacity i := by
  obtain ⟨_,v⟩ := c.waiting
  obtain ⟨J,_,_,le,eq,_⟩ := v.list
  rw [eq,loneP]
  exact (List.length_filter_le ..).trans le

theorem join_price (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (lc : d3.capacity (2*i) = l.cap) (rc : d3.capacity (2*i+1) = r.cap)
    (ca : Completed s (2*i) L a) (cb : Completed s (2*i+1) R b)
    (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R +
      (19+joinBill i m cap es.length st a b)))) ≤
        traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have maxm := inner_modulus il hi
  have la := ca.length
  have lb := cb.length
  have sa := ca.small
  have sb := cb.small
  have al := ca.fit
  have bl := cb.fit
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  unfold reserve at ha hb
  simp only [joinBill,arrangeBill,sortBill,lc,rc]
  split_ifs at al bl <;> omega

theorem root_price (shape : htShape 3 = .join m n l r) (el : Even l L) (er : Even r R)
    (left : d3.capacity 2 = l.cap) (right : d3.capacity 3 = r.cap) :
    1+traverseBill l L ≤ allowance l L-1 ∧
    6+(traverseBill r R+(5+(arrangeBill 1 m+3))) ≤ allowance r R := by
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have := node_bound loc.join.2.2.1
  have := node_bound loc.join.2.2.2
  have size : m = 524288 := (Tr.join.inj
    (show Tr.join (mMod 3 1) (mTop 3)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r from shape)).1.symm
  have eq : d3.capacity 2 = d3.capacity 3 := rfl
  have cap : d3.capacity 3 = 7260 := rfl
  have hl := traverse_exact el
  have hr := traverse_exact er
  unfold reserve at hl hr
  unfold allowance arrangeBill sortBill
  rw [← left] at hl
  rw [← right] at hr
  change 1 + _ ≤ _ ∧ 6 + (_ + (5 + (SFit.sortCost (2*d3.capacity 2)+15*d3.capacity 2+9+
    (SFit.sortCost (2*d3.capacity 3)+15*d3.capacity 3+9)+17+3*m+3))) ≤ _
  rw [eq]
  omega

structure ReadyChild (s : MachineState) (i : Nat) (l : Tr) (L : PSt) (a : Top.Child) : Prop where
  full : prefixCount s i = a.2.1
  done : Completed s i L a
  sized : Sized i a.1
  batch : Batch s l i a.1

theorem ReadyChild.move (h : ReadyChild s i l L a) (span : Span i)
    (desc : d3.top.Descriptors t ys) (keep : Intact i s t) : ReadyChild t i l L a := by
  refine ⟨?_,keep.completed span desc h.done,h.sized,keep.batch span.low desc h.sized h.batch⟩
  have g := (keep i span (Sub.reflZ i)).header span
  unfold prefixCount fullCount
  rw [W,g _ (by omega) (by omega)]
  exact h.full

structure Visited (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+2424
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1

def Visit (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      Visited pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_price (ev : es.length ≤ 5) : 3+(34+62*(5-es.length)+3) ≤
    traverseBill (.tip 5) (.tip es) := by
  have eq := traverse_exact (l := .tip 5) (L := .tip es) ev
  simp only [reserve,Tr.cap,Tr.hardAt,SFit.sortTree,SFit.sortNode,if_true,
    Bool.false_eq_true,if_false,tot,nodes] at eq
  omega

theorem tip_visit (hc : CodeAt im pc (schedule w)) (cap : Nat) : Visit im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_⟩ := schedule_link hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_link (indexed_link (joined_link code).1).1).1
    have run := tip_child child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(34+62*(5-es.length)+3)) _ (tip_price size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leave code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 3 ≤ 34+62*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 3) (K := 0) leave le_rfl le_rfl (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good⟩,number.le⟩

theorem descend_intact (a : Span i)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    Intact i s t := by
  intro j b _
  by_cases eq : i = j
  · subst j; exact StableNode.store a mem
  intro z own _
  have := b.limits own
  have := a.high
  apply mem
  intro e
  have en := congrArg BitVec.toNat e
  rw [W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by unfold checkpoint; omega)] at en
  exact eq (a.unique b (Or.inr (Or.inr (Or.inr (Or.inr en)))) own)

theorem join_room (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R + 19))) ≤
      traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  omega

theorem eqr_chain {x y : Nat} (a : Eqr s t x y) (b : Eqr t u x y) : Eqr s u x y :=
  fun p lo hi => (b p lo hi).trans (a p lo hi)

structure ParentInput (s : MachineState) (i m cap st : Nat) (L R : PSt)
    (es : List PEnt) (pairs : List (Nat × Nat)) : Prop where
  slab : Slab s i (d3.entry i) cap false es
  cursor : Cursor d3 s i st pairs
  children : Packed.Children d3 s i m L R

theorem parent_input (il : 2 ≤ i)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top s (.join m cap l r) i (.join es L R st pairs))
    (desc : d3.top.Descriptors t ys) (keep : StableNode i s t)
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    ParentInput t i m cap st L R es pairs := by
  have hi : i < 412 := rows.2.1
  have a := span_of il (by omega)
  have size := lazy_size rows ev
  obtain ⟨_,_,capEq,md,_,_,_,rl,rr⟩ := rows
  obtain ⟨cnt,data,cur,q,_⟩ := rest
  refine ⟨restore_slab desc il a.high capEq ev.1 ?_ (data.move ?_),
    keep.pending a cur (L := L) (R := R) wf.2.1 left right,
    keep.children a hi md q (lazy_size rl ev.2.2.2.1) (lazy_size rr ev.2.2.2.2) left right⟩
  · unfold countAt; rw [keep.header a _ (by omega) (by omega)]; exact cnt
  · rw [List.length_mapIdx]; exact keep.entries a size

theorem child_frames (il : 2 ≤ i) (hi : i < 412)
    (size : L.es.length ≤ slots (2*i)) (size' : R.es.length ≤ slots (2*i+1))
    (left : Foot (2*i) L.es.length s t) (right : Foot (2*i+1) R.es.length t u) :
    StableNode i s u ∧ u.getMem (W (checkpoint i)) = s.getMem (W (checkpoint i)) ∧
    Eqr s u (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length) ∧
    Eqr s u (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length) := by
  have a := span_of il (by omega)
  have b := span_of (by omega : 2 ≤ 2*i) (by omega)
  have c := span_of (by omega : 2 ≤ 2*i+1) (by omega)
  have l : ¬Sub (2*i) i := fun h => by have := h.geZ; omega
  have r : ¬Sub (2*i+1) i := fun h => by have := h.geZ; omega
  have lr : ¬Sub (2*i) (2*i+1) := fun h => Sub.neZ (by omega) h (Sub.reflZ _)
  have rl : ¬Sub (2*i+1) (2*i) := fun h => Sub.neZ (by omega) (Sub.reflZ _) h
  exact ⟨(left.stable a l).trans (right.stable a r),
    (right.saved a r).trans (left.saved a l),
    eqr_chain (left.original b size) (right.before b rl size),
    eqr_chain (left.before c lr size') (right.original c size')⟩

theorem ReadyChild.afterRight (h : ReadyChild s (2*i) l L a)
    (il : 1 ≤ i) (hi : i < 412) (desc : d3.top.Descriptors t ys)
    (right : Foot (2*i+1) n s t) : ReadyChild t (2*i) l L a :=
  h.move (span_of (by omega) (by omega)) desc (right.other (fun _ q p => Sub.neZ il p q))

theorem join_return (hc : CodeAt im pc (schedule w)) (sa : CodeAt im (sortSiteS (pc+60+804+32)) CODE_sort) (il : 2 ≤ i)
    (loc : Located 3 (.join m cap l r) i k x) (hd : d3.top.Descriptors orig ys)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x) (room : Room (.join m cap l r))
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (pd : Pd (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top orig (.join m cap l r) i (.join es L R st pairs))
    (saved : orig.getMem (W (checkpoint i)) = W st)
    (left : Foot (2*i) L.es.length orig s) (ready : ReadyChild s (2*i) l L a)
    (wa : Wf l a.1) (right : Visited pc s u (2*i+1) r R b) :
    Amt im u (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (19+joinBill i m cap es.length st a b) fun t z _ calls =>
        (Wf (.join m cap l r) z.1 → Visited pc orig t i (.join m cap l r) (.join es L R st pairs) z) ∧
        calls+es.length ≤ 2*cap := by
  obtain ⟨_,code,upCode⟩ := schedule_link hc
  have hi : i < 412 := rows.2.1
  have span := span_of il (by omega)
  obtain ⟨keep,save,le,re⟩ := child_frames il hi
    (lazy_size rows.2.2.2.2.2.2.2.1 ev.2.2.2.1) (lazy_size rows.2.2.2.2.2.2.2.2 ev.2.2.2.2) left right.foot
  have cu := ready.afterRight (by omega) hi (right.foot.rows.descriptors (left.rows.descriptors hd)) right.foot
  obtain ⟨v,n,run,cost,pv,iv,idx,total,lft,rgt,sp,mv⟩ :=
    ascend_run upCode right.exit right.id il hi (save.trans saved) cu.full right.ready.full
  have pre : Foot i es.length orig v :=
    ((left.up (e := 0) (by omega) (by decide)).trans
      (right.foot.up (by omega) (by decide))).trans (Foot.same sp mv)
  have desc := pre.rows.descriptors hd
  have input := parent_input il rows ev wf rest desc (keep.trans fun _ _ _ => mv _)
    (eqr_chain le (fun _ _ _ => mv _)) (eqr_chain re (fun _ _ _ => mv _))
  have ca := cu.move (span_of (by omega) (by omega)) desc (intact_same mv)
  have cb := right.ready.move (span_of (by omega) (by omega)) desc (intact_same mv)
  apply Amt.steps run cost cost
  refine (join_child_counted code sa il loc wa right.wf pv iv input.cursor idx total lft rgt ca.done cb.done
    input.children ⟨ev.2.1,ev.2.2.1⟩ (pre.rows.rows rows) input.slab pd.1 desc room ca.batch cb.batch).mono le_rfl ?_
  rintro t z _ _ _ ⟨paid,⟨out,eq⟩,pt,stack,here,_,full,done,batch,mem⟩
  have foot := Foot.join span hi ev.1 rows.2.2.1 rows.2.2.2.1 ca.done.fit cb.done.fit stack mem
  refine ⟨fun good => ⟨pt.trans (BitVec.add_assoc ..),here.id,pre.trans foot,
    ⟨?_,done,?_,batch⟩,good⟩,paid⟩
  · rw [prefixCount,if_pos hi]; exact full
  · have size : z.1.es.length ≤ slots i := done.fit
    rw [eq] at size ⊢
    exact ⟨size,ca.sized,cb.sized⟩

theorem join_visit (hc : CodeAt im pc (schedule w)) (sa : CodeAt im (sortSiteS (pc+60+804+32)) CODE_sort) (vl : Visit im pc l) (vr : Visit im pc r) :
    Visit im pc (.join m cap l r) := by
  intro s ys S i k x hp id il loc hd rows room ev wf pd rest
  cases S with
  | tip => exact ev.elim
  | join es L R st pairs =>
    have hi : i < 412 := rows.2.1
    have span := span_of il (by omega)
    have even : L.es.length = (st+1)/2 ∧ R.es.length = st/2 := ⟨ev.2.1,ev.2.2.1⟩
    obtain ⟨down,_,upCode⟩ := schedule_link hc
    obtain ⟨v,start,pv,iv,stack,saved,mem⟩ := descend_run (st := st) down hp id hi (by
      rw [restored_count rest.2.2.2.2.1,restored_count rest.2.2.2.2.2]; omega)
    have f := Foot.store span (lazy_size rows ev) stack mem
    have desc := f.rows.descriptors hd
    have rs := f.rows.rows rows
    have data := (descend_intact span mem).restore il rows rest ev wf
    have rl := rs.2.2.2.2.2.2.2.1
    have rr := rs.2.2.2.2.2.2.2.2
    have price := join_room ev
    suffices h : Amt im s (batchP (htCtx 3 0 ys) (.join m cap l r) k x (.join es L R st pairs))
        (traverseBill (.join m cap l r) (.join es L R st pairs)) (fun t z _ calls =>
          (Wf (.join m cap l r) z.1 → Visited pc s t i (.join m cap l r) (.join es L R st pairs) z) ∧
          calls + tot (.join es L R st pairs) ≤ (Tr.join m cap l r).hardAt) by
      exact (Wk.Amt.inv h (batch_wf _ (fun _ _ _ => rfl) _ k x _ wf)).mono le_rfl
        (fun _ _ _ _ _ p => ⟨p.1.1 p.2.1,p.1.2⟩)
    rw [batchP_join]
    let bill := traverseBill (.join m cap l r) (.join es L R st pairs)
    apply Amt.mono (K := 14+(bill-14)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps start le_rfl le_rfl
    refine Amt.bind (vl pv iv (by omega) loc.join.2.2.1 desc rl room.2.1 ev.2.2.2.1 wf.2.2.1
      pd.2.1 data.2.2.2.2.1) (by unfold bill; omega) ?_
    rintro t a ka na ka' ⟨left,paid⟩
    obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_run upCode left.exit left.id hi
    have fl := left.foot.trans (Foot.same su mu)
    have du := fl.rows.descriptors desc
    have ra := left.ready.move (span_of (by omega) (by omega)) du (intact_same mu)
    have safe := fl.other (k := 2*i+1) (fun _ p q => Sub.neZ (by omega) p q)
    have init := safe.restore (by omega) rr data.2.2.2.2.2 ev.2.2.2.2 wf.2.2.2
    apply Amt.mono (K := 6+(bill-14-ka-6)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps go le_rfl le_rfl
    refine Amt.bind (vr pu iu (by omega) loc.join.2.2.2 du (fl.rows.rows rr) room.2.2
      ev.2.2.2.2 wf.2.2.2 pd.2.2 init) (by unfold bill; omega) ?_
    rintro y b kb nb kb' ⟨right,paid'⟩
    have ca := ra.afterRight (by omega) hi (right.foot.rows.descriptors du) right.foot
    have total := join_price il hi rows.2.2.2.1 rl.cap rr.cap ca.done right.ready.done ev
    refine (join_return hc sa il loc desc rs room ev wf pd data saved fl ra left.wf right).mono
      (by unfold bill; omega) ?_
    rintro z c _ _ _ ⟨endAt,count⟩
    refine ⟨fun good => ?_,by simp only [tot,Tr.hardAt]; omega⟩
    have finish := endAt good
    exact { finish with foot := f.trans finish.foot }

theorem visit (hc : CodeAt im pc (schedule w)) (sa : CodeAt im (sortSiteS (pc+60+804+32)) CODE_sort) (l : Tr) : Visit im pc l := by
  induction l with
  | tip cap => exact tip_visit hc cap
  | join _ _ _ _ vl vr => exact join_visit hc sa vl vr

theorem schedule_runs (hc : CodeAt im pc (schedule w)) (sort : CodeAt im (sortSiteS (pc+896)) CODE_sort)
    (jump : MatchJump (pc+864) (base+504) w) :
    Runs im base pc sp := by
  have sa : CodeAt im (sortSiteS (pc+60+804+32)) CODE_sort := by
    rw [BitVec.add_assoc,BitVec.add_assoc]; exact sort
  intro s ys m n l r L R shape hp stack hd el er wl wr pl pr dl dr
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ hd.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  obtain ⟨lcost,rcost⟩ := root_price shape el er rl.cap rr.cap
  obtain ⟨down,code,upCode⟩ := schedule_link hc
  refine ⟨0xf52000,fun t a => Visited pc s t 2 l L a,?_,?_⟩
  · obtain ⟨v,start,pv,iv,sv,mv⟩ := schedule_start down hp
    have f : Foot 2 L.es.length s v := Foot.same sv mv
    apply Amt.mono _ lcost (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    refine (visit hc sa l pv iv (by decide) loc.join.2.2.1 (f.rows.descriptors hd) (f.rows.rows rl)
      lc el wl pl ((intact_same mv).restore (by decide) rl dl el wl)).mono le_rfl ?_
    rintro t a _ _ _ ⟨left,paid⟩
    exact ⟨{left with foot := f.trans left.foot},paid⟩
  intro t a left _ _ _
  obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_run (i := 1) upCode left.exit left.id (by decide)
  have f := left.foot.trans (Foot.same su mu)
  have du := f.rows.descriptors hd
  have ra := left.ready.move (span_of (by decide) (by decide)) du (intact_same mu)
  have safe := f.other (k := 3) (fun _ p q => Sub.neZ (i := 1) (by decide) p q)
  have init := safe.restore (by decide) rr dr er wr
  have h := visit hc sa r pu iu (by decide) loc.join.2.2.2 du (f.rows.rows rr) rc er wr pr init
  apply Amt.mono _ rcost (fun _ _ _ _ _ p => p)
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind h (Nat.le_add_right ..) ?_
  rintro y b kb nb kb' ⟨right,paid⟩
  obtain ⟨v,ret,pv,iv,tbl,sv,mv⟩ := root_run upCode right.exit right.id
  have g := right.foot.trans (Foot.same sv mv)
  have dv := g.rows.descriptors du
  have ca := ReadyChild.afterRight (i := 1) ra (by decide) (by decide) dv g
  have cb := right.ready.move (span_of (by decide) (by decide)) dv (intact_same mv)
  have data : PairData sp s v l r a.1 b.1 := by
    refine ⟨g.stack.trans (f.stack.trans stack),fun p out => (g.out p out).trans (f.out p out),
      ca.batch,cb.batch,?_⟩
    have fit : b.1.es.length ≤ slots 3 := cb.done.fit
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 fit) _)
      (slot_before (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide))
  have queue := (child_queue_link (indexed_link (joined_link code).1).1).2
  rw [BitVec.add_assoc] at queue
  obtain ⟨z,k,run,price,res,input⟩ := root_from_children queue (by rw [← BitVec.add_assoc]; exact sa) pv jump shape iv tbl dv data ca.done cb.done
  refine (Amt.steps (k1 := 5) (K := arrangeBill 1 m+3) ret le_rfl le_rfl ?_).mono
    (by omega) (fun _ _ _ _ _ p => p)
  exact Amt.steps (K := 0) run price price (Amt.pure ⟨res,input,paid⟩)

theorem signer_runs (hc : CodeAt im 0x39cc signerTail) (sort : CodeAt im 0x3560 CODE_sort) :
    Runs im 0x3488 0x39cc sp :=
  schedule_runs hc (by rw [show sortSiteS (0x39cc+896) = 0x3560 from by decide]; exact sort) signer_jump

end Traversal


section FallbackK

variable {P : Word}

/-- K18 (idea: RKursatV, submission 979dcf0d, change 18): the keygen batch block, 30 words. Entry (7) and
`jal x1,LOOP` (x1 = LOOP for every walk call); LOOP: the limit test (to NEXT = +352), the kind test, the tip call
(`addi x7,x27,0; jal` to the walk's tip piece); JOIN: the queue head (to HALF = +120), the pair index, the child
base and side, the partners by default-then-`bne`, the call of the walk's ptr piece; STUB = the walk's words
105/106 and `jalr x0,0(x1)`. -/
def blockK : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x00001b37#32,0x08700b93#32,0x0284bd83#32,0x000b3423#32,
  0x004000ef#32,
  0x0184e303#32,0x0004e383#32,0x12737c63#32,
  0x000d8663#32,0x000d8393#32,0x855ff06f#32,
  0x0204e303#32,0x02030e63#32,
  0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,
  0x000e1663#32,
  0x00030c13#32,0x000a0c93#32,
  0x8b5ff06f#32,
  0x007c63b3#32,0x00733823#32,0x00008067#32]

theorem blockK_length : blockK.length = 30 := rfl

/-- The walk's distance from the block: the walk (0x17e0) sits 1960 bytes below the block (0x1f88). -/
def VK : Word := 0xfffffffffffff858#64

/-- The walk's save words as the K18 keygen walk has them: three stores, then `jal x0,STUB`. -/
def saveHeadK : List (BitVec 32) := [0x00d33023#32,0x00e33423#32,0x010c9393#32,0x6700006f#32]

/-- The walk pieces the K18 block calls (all inside the keygen walk at `P+VK`). -/
structure WalkK (im : Image) (P : Word) : Prop where
  join : JoinBlocks im (P+VK)
  leaf : CodeAt im (P+VK+48) leafCode
  ptr : CodeAt im (P+VK+196) ptrCode
  flip : CodeAt im (P+VK+252) flipCode
  pop : CodeAt im (P+VK+256) popMarkedCode
  count : CodeAt im (P+VK+372) countCode
  save : CodeAt im (P+VK+408) saveHeadK

structure ContextK (s : MachineState) (i : Nat) (P : Word) : Prop extends Context s i where
  link : s.getReg .x1 = P+32

shrincs_block enterTwoK := symRun {} [0x0284bd83#32,0x000b3423#32] 0x1000#64 2
shrincs_block loopK := symRun {} [0x0184e303#32,0x0004e383#32,0x12737c63#32] 0x1000#64 3
shrincs_block kindK := symRun {} [0x000d8663#32] 0x1000#64 1
shrincs_block tipJumpK := symRun {} [0x000d8393#32,0x855ff06f#32] 0x1000#64 2
shrincs_block joinHeadK := symRun {} [0x0204e303#32,0x02030e63#32] 0x1000#64 2
shrincs_block joinSetK := symRun {} [0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,
  0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,0x000e1663#32] 0x1000#64 8
shrincs_block swapK := symRun {} [0x00030c13#32,0x000a0c93#32] 0x1000#64 2
shrincs_block ptrJumpK := symRun {} [0x8b5ff06f#32] 0x1000#64 1
shrincs_block saveHeadKB := symRun { noAlias := true } saveHeadK 0x1000#64 4
shrincs_block stubKB := symRun { noAlias := true } [0x007c63b3#32,0x00733823#32] 0x1000#64 2

theorem enterK (hc : CodeAt im P blockK) (hp : s.pc = P)
    (hi : i < 2048) (id : s.getReg .x8 = W i) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = P+32 ∧ ContextK t i P ∧
      RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t ∧ MemEqOutside [(0x1008,0x1010)] s t := by
  have link : CodeAt im P (enterCode.take 5) := by
    rw [← BitVec.add_zero P]; exact CodeAt.sub hc 0 5 (by decide)
  have run := symRun_reloc enterBlock rfl link s hp trivial
  let v := enterBlock.res.st.toState s (enterBlock.res.pc.eval s + (P-4096#64))
  have pv : v.pc = P+20 := bv_reloc_pc0 P 20
  have gv : RegsPreserved [.x9,.x18,.x22,.x23] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  have c : CodeAt im (P+20) [0x0284bd83#32,0x000b3423#32] := CodeAt.sub hc 5 2 (by decide)
  have buf : v.getReg .x22 = 0x1000#64 := rfl
  have step := symRun_reloc enterTwoK rfl c v pv (by
    simp only [Result.obligs,enterTwoK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,buf,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    norm_num; omega)
  let w := enterTwoK.res.st.toState v (enterTwoK.res.pc.eval v + (P+20-4096#64))
  have pw : w.pc = P+28 := bv_reloc_off P 20 4104 28 rfl
  have gw : RegsPreserved [.x27] v w := SymState.regsPreserved rfl v _
  have far : BitVec.ofNat 64 (stateAddr i+40) ≠ 4104#64 := by
    intro he; have := congrArg BitVec.toNat he; simp [stateAddr] at this; omega
  have memw (j : Word) : w.getMem j = if j = 4104#64 then 0 else v.getMem j := by
    simp [w,SymState.toState_getMem,enterTwoK.res,memEval,Addr.eval,E.eval]
    rfl
  have hf : fetch im w = some (.base (.JAL .x1 4#21)) :=
    (CodeAt.fetch_at hc 7 0x004000ef#32 rfl w (by rw [pw]; rfl)).trans rfl
  let z := (w.setReg .x1 (w.pc+4#64)).setPC (w.pc+signExtend21 4#21)
  have call : Steps im w 1 1 z := Steps.of_jal_ra hf
  have pz : z.pc = P+32 := by
    change w.pc+signExtend21 4#21 = _; rw [pw,BitVec.add_assoc]; rfl
  have gz : RegsPreserved [.x1] w z := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) w _
  have ra : z.getReg .x1 = P+32 := by
    change (w.setReg .x1 (w.pc+4#64)).getReg .x1 = _
    rw [MachineState.getReg_setReg_eq (by decide),pw,BitVec.add_assoc]; rfl
  have mz (j : Word) : z.getMem j = w.getMem j := rfl
  have g : RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s z :=
    (gv.trans (c := [.x9,.x18,.x22,.x23,.x27]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  have kind : v.getMem (v.getReg .x9 + 40#64) = v.getMem (W (stateAddr i+40)) := by
    unfold W at row ⊢
    rw [row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨z,(run.trans step).trans call,pz,⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,ra⟩,g,?_⟩
  · rw [gz _ (by decide),gw _ (by decide),gv _ (by decide)]; exact id
  · rw [gz _ (by decide),gw _ (by decide)]; exact row
  · rfl
  · rfl
  · rfl
  · rw [mz,memw]; simp
  · rw [gz _ (by decide),mz,memw,if_neg far]
    exact kind
  · intro j hj
    rw [mz,memw,if_neg]
    · rfl
    intro e; subst j; exact absurd (hj _ (List.mem_cons_self ..)) (by decide)

/-- LOOP's limit test: count < cap goes on to the kind test at +44, else to NEXT (+352). -/
theorem gateK (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (hi : i < 2048) (a : Context s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then P+44 else P+352) ∧
      t.getReg .x6 = W n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have c : CodeAt im (P+32) [0x0184e303#32,0x0004e383#32,0x12737c63#32] := CodeAt.sub hc 8 3 (by decide)
  have step := symRun_reloc loopK rfl c s hp (by
    simp only [Result.obligs,loopK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [a.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w; unfold W at limit
    rw [a.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4416#64 else 4108#64) + (P + 32 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off P 32 4108#64 44 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off P 32 4416#64 352 rfl

/-- LOOP's kind test: a tip (x27 ≠ 0) goes to the tip call at +48, a join to JOIN at +56. -/
theorem kindK_run (hc : CodeAt im P blockK) (hp : s.pc = P+44) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x27 = 0 then P+56 else P+48) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc kindK rfl (CodeAt.sub hc 11 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x27 == 0#64 then 4108#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x27 = 0
  · simpa [h] using bv_reloc_off P 44 4108 56 rfl
  · simpa [show s.getReg .x27 ≠ 0#64 from h] using bv_reloc_off P 44 4100 48 rfl

/-- The tip call: `addi x7,x27,0; jal x0` to the walk's tip piece (the leaf at `P+VK+48`). -/
theorem tip_jumpK (hc : CodeAt im P blockK) (hp : s.pc = P+48) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = P+VK+48 ∧ t.getReg .x7 = s.getReg .x27 ∧
      RegsPreserved [.x7] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipJumpK rfl (CodeAt.sub hc 12 2 (by decide)) s hp trivial,?_,rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc,BitVec.add_assoc]
  exact bv_reloc_off P 48 2136 (VK+48) (by decide)

/-- STUB's last word: `jalr x0,0(x1)` back to LOOP. -/
theorem stub_stepK (hc : CodeAt im P blockK) (hp : s.pc = P+116) (hx1 : s.getReg .x1 = P+32) :
    Steps im s 1 1 (s.setPC (P+32)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at hc 29 0x00008067#32 rfl s (by rw [hp]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  have ev : s.getReg .x1 &&& ~~~1#64 = P+32 := by
    rw [hx1]; exact even_offK hc 32 (by decide) (by decide)
  rw [ev] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem stub_retK (hc : CodeAt im P blockK) (hp : s.pc = P+116) (hx1 : s.getReg .x1 = P+32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = P+32 ∧ (∀ q, t.getMem q = s.getMem q) ∧ ∀ r, t.getReg r = s.getReg r :=
  ⟨_,stub_stepK hc hp hx1,rfl,fun _ => rfl,fun _ => rfl⟩

/-- The walk's save words: three stores and `jal x0,STUB`. -/
theorem save_headK (walk : WalkK im P) (s : MachineState) (hp : s.pc = P+VK+408)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j)) :
    Steps im s 4 4 (saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))) ∧
      (saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))).pc = P+108 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨symRun_reloc saveHeadKB rfl walk.save s hp (by
    simp only [Result.obligs,saveHeadKB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega),?_⟩
  rw [SymState.toState_pc]
  change 5756#64 + (P+VK+408-4096#64) = _
  rw [BitVec.add_assoc P VK]
  exact bv_reloc_off P (VK+408) 5756 108 (by decide)

/-- The walk's save through the stub: three stores, `jal x0,STUB`, `or`, `sd`, `jalr x0,0(x1)` (7 steps); the
same post-state as `save_run`, returning to x1. -/
theorem save_stubK (walk : WalkK im P) (hc : CodeAt im P blockK) (s : MachineState) (hp : s.pc = P+VK+408)
    (hx1 : s.getReg .x1 = P+32)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = P+32 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨step1,pu⟩ := save_headK walk s hp eb j ea ez ptr
  let u := saveHeadKB.res.st.toState s (saveHeadKB.res.pc.eval s + (P+VK+408-4096#64))
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (eb+24*j) := ptr
  have step2 := symRun_reloc stubKB rfl (CodeAt.sub hc 27 2 (by decide)) u pu (by
    simp only [Result.obligs,stubKB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u6]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := stubKB.res.st.toState u (stubKB.res.pc.eval u + (P+108-4096#64))
  have pv : v.pc = P+116 := bv_reloc_off P 108 4104 116 rfl
  have g1 : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have g2 : RegsPreserved [.x7] u v := SymState.regsPreserved rfl u _
  obtain ⟨t,ret,pt,mt,rt⟩ := stub_retK hc pv ((g2 .x1 (by decide)).trans ((g1 .x1 (by decide)).trans hx1))
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have memv (q : Word) : v.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [v,u,SymState.toState_getMem,SymState.toState_getReg,stubKB.res,saveHeadKB.res,memEval,
      Addr.eval,E.eval,BinOp.eval,ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    simp only [RegFile.get,E.eval,BinOp.eval,ptr,BitVec.add_zero,bv_ofNat_add (eb+24*j) 16]
    rw [show (16#64).toNat % 64 = 16 from rfl,pack]
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := (mt q).trans (memv q)
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  have g : RegsPreserved [.x7] s t := fun r h => (rt r).trans ((g1.trans g2 (by decide) (fun _ h => h)) r h)
  refine ⟨t,(step1.trans step2).trans ret,pt,g,?_,⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

/-- The tip question: LOOP (3), the kind test (1), the tip call (2), the walk's leaf (43). -/
theorem questionK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) (loc : Located 3 (.tip cap) i k x)
    (lt : es.length < cap) :
    Amt im s (tipP (htCtx 3 0 ys) k x es.length) 49 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+VK+372 ∧ Ready t true es.length e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  obtain ⟨v,run,pv,nonce,gv,mv⟩ := gateK hc hp a.high ctx a.count a.limit
  rw [if_pos lt] at pv
  have nz : v.getReg .x27 ≠ 0 := by
    rw [gv _ (by decide),ctx.kind]; exact tip_pointer rows
  obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
  rw [if_neg nz] at pw
  obtain ⟨z,jump,pz,z7,gz,mz⟩ := tip_jumpK hc pw
  have g : RegsPreserved askClob s z :=
    (gv.trans (c := [.x6,.x7]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  have mem (p : Word) : z.getMem p = s.getMem p := (mz p).trans ((mw p).trans (mv p))
  have mz' : RowFrame d3.top s z := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have cz := ctx.keep g (by decide) (mem _) (mem _)
  have ptr : z.getReg .x7 = z.getMem (W (stateAddr i+40)) := by
    rw [z7,gw _ (by decide),gv _ (by decide),ctx.kind,mem]
  have five : cap = 5 := loc.tip.1
  have q := query_leaf walk.join walk.leaf z pz (mz'.rows rows) loc.tip.2 (n := es.length)
    (by omega) cz.toHere cz.buf cz.radix cz.tree ((gz _ (by decide)).trans ((gw _ (by decide)).trans nonce)) ptr
  refine Amt.steps (k1 := 6) (K := 43) ((run.trans step).trans jump) le_rfl le_rfl (q.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,ready,gt,mt⟩
  exact ⟨calls,pt,ready,g.trans gt (by decide) (by decide),fun j hj => (mt j hj).trans (mem j)⟩

/-- The put: the walk's count (9) and the save through the stub (7), back to LOOP. -/
theorem appendK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+VK+372)
    (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (a : Slab s i eb cap tip es)
    (lt : es.length < cap) (e : PEnt) (ready : Ready s tip es.length e) :
    ∃ t, Steps im s 16 16 t ∧ t.pc = P+32 ∧
      Context t i ∧ Slab t i eb cap tip (es++[e]) ∧ fld 32 t eb es.length = 0 ∧
      RegsPreserved modified s t ∧
      extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1 ∧
      MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
  have := a.small
  have := a.high
  have := a.lo
  have := a.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨v,run,pv,gv,ptr,_,_,cnt,sel,mv⟩ := count_run walk.count s hp (stateAddr i) eb es.length
    (by unfold stateAddr; omega) (by unfold stateAddr; omega) ctx.row a.count a.ptr (by omega)
  obtain ⟨t,step,pt,gt,mt,ent,link,zero⟩ := save_stubK walk hc v
    (by rw [pv,BitVec.add_assoc]; rfl) ((gv _ (by decide)).trans hx1) eb es.length a.align (by omega)
    (record tip es.length e) ptr ((gv _ (by decide)).trans ready.low)
    ((gv _ (by decide)).trans ready.high) ready.top ((gv _ (by decide)).trans ready.left)
    ((gv _ (by decide)).trans ready.right) ready.tags.1 ready.tags.2
  have regs : RegsPreserved modified s t := gv.trans gt (by decide) (by decide)
  have mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
    intro p h
    rw [mt,mv] <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢ <;> tauto
  have same (j : Nat) (hj : j < MEMORY_BYTES) (h1 : j < stateAddr i+24 ∨ stateAddr i+32 ≤ j)
      (h2 : j < eb+24*es.length) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [h1,h2]
  have equal : t.getMem (W (stateAddr i+24)) = v.getMem (W (stateAddr i+24)) := by
    apply mt
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    omega
  have g : Payload s t eb es.length := by
    apply payload_of_mem
    intro j h1 h2
    exact same j (by omega) (by unfold stateAddr; omega) h2
  have data := a.data.extend (e := e) g ent zero
  refine ⟨t,run.trans step,pt,ctx.keep regs (fun _ x => x) ?_ ?_,
    ⟨a.high,a.align,a.lo,a.room,a.small,by simp; omega,?_,?_,?_,data⟩,
    by unfold fld lw; exact link,regs,by rw [equal]; exact sel,mem⟩
  · apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · exact same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega)
  · unfold W at equal
    simp only [countAt,equal,List.length_append,List.length_singleton]
    exact cnt
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.ptr]

theorem tips_runK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (loc : Located 3 (.tip cap) i k x) (m : Nat) (len : es.length+m = cap)
    (hp : s.pc = P+32) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) :
    Amt im s (tipsP (htCtx 3 0 ys) k x m es) (65*m+3) fun t F _ calls =>
      calls = m ∧ F.length = cap ∧ t.pc = P+352 ∧ Slab t i eb cap true F ∧
      clearFrom t eb es.length cap ∧ RegsPreserved modified s t ∧ MemEqOutside (changes i eb es.length cap) s t := by
  induction m generalizing s es with
  | zero =>
    obtain ⟨t,run,pt,_,gt,mt⟩ := gateK hc hp a.high ctx a.count a.limit
    rw [if_neg (by omega)] at pt
    rw [tipsP]
    exact Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl
      (Amt.pure ⟨rfl,by omega,pt,a.move (fun _ _ _ => mt _),fun _ _ _ => by omega,fun r hr => gt r
        (fun h => hr ((by decide : [Reg.x6,.x7] ⊆ modified) h)),fun j _ => mt j⟩)
  | succ m ih =>
    have lt : es.length < cap := by omega
    rw [tipsP]
    refine Amt.bind (questionK walk hc hp ctx a rows loc lt) (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,ready,gu,mu⟩
    have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
        u.getMem (W j) = s.getMem (W j) := by
      apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have hi := a.high
    have cu := ctx.keep gu (by decide) (mu _ (by decide))
      (same _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega))
    obtain ⟨v,step,pv,cv,av,zv,gv,_,mv⟩ :=
      appendK walk hc pu cu ((gu _ (by decide)).trans hx1) (a.move same) lt e ready
    have mem : MemEqOutside (changes i eb es.length (es++[e]).length) s v := by
      intro p h
      rw [mv,mu]
      all_goals
        simp only [changes,askRange,List.length_append,List.length_singleton,List.forall_mem_cons,
          List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
        omega
    have len' : (es++[e]).length + m = cap := by simp; omega
    have tail := ih len' pv cv ((gv _ (by decide)).trans ((gu _ (by decide)).trans hx1)) av
      ((changes.rows hi a.lo mem).rows rows)
    refine Amt.mono (K := 16+(65*m+3)) ?_ (by omega) (fun _ _ _ _ _ res => res)
    refine Amt.steps (k1 := 16) step le_rfl le_rfl (tail.mono le_rfl ?_)
    rintro t F _ _ _ ⟨calls,lenF,pt,atF,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at zt mt
    have old : Eqr v t eb (eb+24*(es.length+1)) := by
      have := a.lo
      have := a.room
      intro j lo hi
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    exact ⟨by omega,lenF,pt,atF,clearFrom.cons zv zt old,(gu.trans gv (by decide) (by decide) :
      RegsPreserved modified s v).trans gt (by decide) (by decide),
      changes.trans (b := es.length+1) (by omega) (by omega) (by simpa using mem) mt⟩

/-- The keygen batch tip: the entry (8) and the tips, ending at NEXT. -/
theorem batch_tipK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (11+65*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = P+352 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have bounds := d3.top.bounds
  have il := rows.1
  have ih := rows.2.1
  have size := rows.2.2.1
  have slab := restore_slab hd (by omega) ih size ev rest.1 rest.2
  obtain ⟨u,go,pu,ctx,gu,mu⟩ := enterK hc hp slab.high id
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
      u.getMem (W j) = s.getMem (W j) := by
    apply mu
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have ru : RowFrame d3.top s u := by
    constructor
    · intro y hy o ho _
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega)
    · intro z lo hi
      exact high z (by omega) (by unfold MEMORY_BYTES; omega)
  have := slab.len
  have run := tips_runK walk hc loc (cap-es.length) (by omega) pu ctx.toContext ctx.link (slab.move high) (ru.rows rows)
  rw [batchP,show 11+65*(cap-es.length) = 8+(65*(cap-es.length)+3) by omega]
  refine Amt.steps (k1 := 8) go le_rfl le_rfl (Amt.bind run le_rfl ?_)
  rintro t F _ _ _ ⟨calls,len,pt,atF,zt,gt,mt⟩
  have mem : MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
    intro p h
    rw [mt p h,mu]
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have room : d3.entry i+24*F.length ≤ d3.bucket 1 := by
    rw [len,← size]
    exact WalkPlan.entry_room valid (by omega) ih
  have data : ListAt d3.top false t i (F.mapIdx (record true)) := by
    refine ⟨atF.ptr,?_,atF.data.1,by simp⟩
    rw [List.length_mapIdx]
    exact room.trans (by rw [Setup.top_bounds.1]; decide)
  refine Amt.pure ⟨by omega,pt,(gt _ (by decide)).trans (gu _ (by decide)),
    (gt _ (by decide)).trans ctx.id,(changes.rows slab.high slab.lo mem).descriptors hd,
    ⟨F,by rw [len],len,atF,ih,size,by omega,room,data⟩,zt,mem⟩

/-- JOIN's queue test: an empty queue goes to HALF (+120). -/
theorem join_headK (hc : CodeAt im P blockK) (hp : s.pc = P+56)
    (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then P+120 else P+64) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (P+56) [0x0204e303#32,0x02030e63#32] := CodeAt.sub hc 14 2 (by decide)
  have step := symRun_reloc joinHeadK rfl c s hp (by
    simp only [Result.obligs,joinHeadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v == 0#64 then 4160#64 else 4104#64) + (P+56-4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_off P 56 4160 120 rfl
  · simpa [z,mt eq.mpr z] using bv_reloc_off P 56 4104 64 rfl

/-- JOIN's pair set-up: the pair index, the child base, the side, the default partners and the side test. -/
theorem join_setK (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32)
    (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if st%2 = 0 then P+96 else P+104) ∧
      t.getReg .x20 = W ((st-1)/2+1) ∧ t.getReg .x7 = W (stateAddr (2*i)) ∧
      (t.getReg .x28).toNat = st%2 ∧ t.getReg .x24 = W ((st-1)/2+1) ∧ t.getReg .x25 = s.getReg .x6 ∧
      RegsPreserved [.x7,.x20,.x24,.x25,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (P+64) [0x001d0a13#32,0x001a5a13#32,0x00741393#32,0x012383b3#32,
      0x01c4ee03#32,0x000a0c13#32,0x00030c93#32,0x000e1663#32] := CodeAt.sub hc 16 8 (by decide)
  have step := symRun_reloc joinSetK rfl c s hp (by
    simp only [Result.obligs,joinSetK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  have idx : (s.getReg .x26+1#64) >>> 1 = W ((st-1)/2+1) := by
    rw [index]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,step,?_,idx,?_,val,idx,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v != 0#64 then 4136#64 else 4128#64) + (P+64-4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off P 64 4128 96 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off P 64 4136 104 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem swap_runK (hc : CodeAt im P blockK) (hp : s.pc = P+96) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = P+104 ∧ t.getReg .x24 = s.getReg .x6 ∧
      t.getReg .x25 = s.getReg .x20 ∧ RegsPreserved [.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_reloc swapK rfl (CodeAt.sub hc 24 2 (by decide)) s hp trivial,bv_reloc_off P 96 4104 104 rfl,
    rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem ptr_jumpK (hc : CodeAt im P blockK) (hp : s.pc = P+104) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = P+VK+196 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_reloc ptrJumpK rfl (CodeAt.sub hc 26 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc,BitVec.add_assoc]
  exact bv_reloc_off P 104 2228 (VK+196) (by decide)

/-- From the pair set-up to the walk's ptr piece, with the partners in x24/x25 (as `partners_run`). -/
theorem partnersK (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (hi : i < 1024) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32) :
    ∃ t n, n ≤ 11 ∧ Steps im s n n t ∧ t.pc = P+VK+196 ∧
      t.getReg .x7 = W (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      RegsPreserved [.x7,.x20,.x24,.x25,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,i20,base,v,a24,a25,gu,mu⟩ := join_setK hc hp index pos small hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : s.getReg .x6 = W (headAt s i) := by
    rw [← head]; simp [W]
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e,Nat.zero_ne_one,ite_false] at opp own
    obtain ⟨w,rw',pw,w24,w25,gw,mw⟩ := swap_runK hc pu
    obtain ⟨z,rz,pz,gz,mz⟩ := ptr_jumpK hc pw
    refine ⟨z,11,le_rfl,(ru.trans rw').trans rz,pz,?_,?_,?_,?_,?_,
      fun a => (mz a).trans ((mw a).trans (mu a))⟩
    · rw [gz _ (by decide),gw _ (by decide)]; exact base
    · rw [gz _ (by decide),gw _ (by decide)]; exact v
    · rw [gz _ (by decide),w24,gu _ (by decide),opp]; exact num
    · rw [gz _ (by decide),w25,i20,own]
    · exact (gu.trans (c := [.x7,.x20,.x24,.x25,.x28]) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    obtain ⟨z,rz,pz,gz,mz⟩ := ptr_jumpK hc pu
    refine ⟨z,9,by decide,ru.trans rz,pz,?_,?_,?_,?_,gu.trans gz (by decide) (by decide),
      fun a => (mz a).trans (mu a)⟩
    · rw [gz _ (by decide)]; exact base
    · rw [gz _ (by decide)]; exact v
    · rw [gz _ (by decide),a24,own]
    · rw [gz _ (by decide),a25,opp]; exact num

theorem ref_addrK (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

/-- `addresses` over the walk's ptr/flip words. -/
theorem addressesW (cp : CodeAt im (pc+196) ptrCode) (cf : CodeAt im (pc+252) flipCode)
    (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have step := symRun_reloc ptrBlock rfl cp s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addrK
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addrK
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have z := symRun_reloc flipBlock rfl cf u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩

theorem take_pairK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length) :
    ∃ t k, k ≤ 28 ∧ Steps im s k k t ∧ t.pc = P+VK+264 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      t.getReg .x13 = W (d3.entry (2*i)+24*p.1) ∧
      t.getReg .x14 = W (d3.entry (2*i+1)+24*p.2) ∧
      RegsPreserved [.x7,.x13,.x14,.x20,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d3 t i st q := by
  obtain ⟨u,n,hn,ru,pu,base,v,x,y,gu,mu⟩ := partnersK hc hp (by omega) node cur head index pos small
  obtain ⟨w,m,hm,rw',pw,z,w',ptr,gw,mw⟩ := addressesW walk.ptr walk.flip u pu (d := d3) (p := p) (by omega)
    base v x y (by rw [mu]; exact a.ptr) (by rw [mu]; exact b.ptr)
  have mem (r : Word) : w.getMem r = s.getMem r := (mw r).trans (mu r)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = P+VK+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d3 t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · obtain ⟨al,lo,bound,_⟩ := a.read (by omega) (by omega) lt.1
      have c := cur.same (t := w) mem
      simp only [Cursor,e,Nat.add_zero,Nat.zero_ne_one,ite_false] at c ptr ⊢
      exact pop_marked_run walk.pop w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo L.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.1 ptr
    · obtain ⟨al,lo,bound,_⟩ := b.read (by omega) (by omega) lt.2
      have c := cur.same (t := w) mem
      simp only [Cursor,e,ite_true] at c ptr ⊢
      exact pop_marked_run walk.pop w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo R.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.2 ptr
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show n+m+2 ≤ 28; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x20,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide)

theorem query_joinK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (sm : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length)
    (small : p.1 < 65535 ∧ p.2 < 65535) (j : Nat) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 57 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+VK+372 ∧ Ready t false j e ∧ ixs e = p ∧
      RegsPreserved (.x20 :: askClob) s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d3 t i st q := by
  have hi : i < 412 := rows.2.1
  obtain ⟨u,n,hn,ru,pu,ux,uy,pl,pr,gu,mu,cq⟩ :=
    take_pairK walk hc hp il hi ctx.toHere cur head index pos sm a b lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx,vl⟩ := a.read (by omega) (by omega) lt.1
  obtain ⟨ay,ly,by',vr⟩ := b.read (by omega) (by omega) lt.2
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (W (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 x (k-1) 0 0 := by
    intro ne
    have hdr : s.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
      rows.2.2.2.2.2.2.1 ne
    have := loc.1
    have := loc.2.1
    unfold W at hdr ⊢
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  have tree : u.getMem 0x1008 = 0 :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans ctx.tree
  obtain ⟨v,rv,pv,gv,mv,pkt⟩ := packet_core walk.join u pu hi (ctx.toHere.keep gu (by decide))
    ((gu _ (by decide)).trans ctx.buf) pl pr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) tree (val (by omega) (by omega) vl)
    (val (by omega) (by omega) vr) (k := k) (j := x) word
  have ne : i ≠ 1 := by omega
  rw [if_neg ne] at pv
  have g : RegsPreserved (.x20 :: askClob) s v := gu.trans gv (by decide) (by decide)
  have z := hash_core walk.join v pv ((g _ (by decide)).trans ctx.buf)
    ((g _ (by decide)).trans ctx.radix) (pkt ne)
  have notTip : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x) := loc.join.2.1
  simp only [askP,htCtx,if_neg notTip,pure_bind]
  refine Amt.steps (k1 := 42) (K := 15) (ru.trans rv) (by omega) (by omega) (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ux),
    (gt _ (by decide)).trans ((gv _ (by decide)).trans uy),by simp [record]; omega⟩,
    rfl,g.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mv,mu]
    all_goals
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply Cursor.frameHash (d := d3.top) cq (Setup.plan_valid 3 0) (by omega) hi
    intro j lo up
    rw [mt,mv] <;> rw [bv_ofNat_toNat_of_lt up] <;>
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega

theorem Context.keepC {rs : List Reg} (a : Context s i) (g : RegsPreserved rs s t)
    (cl : rs ⊆ clob) (tree : t.getMem 0x1008 = s.getMem 0x1008)
    (kind : t.getMem (W (stateAddr i+40)) = s.getMem (W (stateAddr i+40))) :
    Context t i := by
  have h : RegsPreserved clob s t := fun r hr => g r (fun e => hr (cl e))
  exact ⟨a.toHere.keep h (by decide),(h _ (by decide)).trans a.buf,
    (h _ (by decide)).trans a.radix,tree.trans a.tree,
    (h _ (by decide)).trans (a.kind.trans kind.symm)⟩

theorem pending_runK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+64)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (sm : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 73 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+32 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pair := mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))
  have run := query_joinK walk hc hp il ctx cur head index pos sm a b loc rows (by omega) (by omega) es.length
  rw [← bind_pure (askP _ _ _ _ _ _)]
  refine Amt.bind run (by decide) ?_
  rintro u e cost calls fee ⟨rfl,pu,ready,eq,gu,mu,cq⟩
  have cu : Context u i := by
    apply ctx.keepC gu (by decide)
    · apply mu
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
      omega
    · apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      omega
  obtain ⟨t,step,pt,ct,atF,zt,gt,sel,mt⟩ :=
    appendK walk hc pu cu ((gu _ (by decide)).trans hx1) (moved slab mu) lt e ready
  have next := mi.ask lt eq
  have tail : Cursor d3 t i st q := by
    refine cursor_after hi il cq rows.2.2.1 a b ?_ sel lt mt
    intro z hz
    have := next.rng z (List.mem_append_right _ hz)
    omega
  refine (Amt.steps (k1 := 16) (K := 0) step le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ res => res)
  refine ⟨rfl,pt,eq,ct,tail,next,atF,zt,gu.trans gt (by decide) (by decide),?_⟩
  intro j hj
  rw [mt,mu]
  all_goals
    simp only [update,joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at hj ⊢
    omega

/-- One join turn from LOOP: the limit test, the kind test, the queue test, then the pending pair. -/
theorem turnK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st (p::q))
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 79 fun t e _ calls =>
      calls = 1 ∧ t.pc = P+32 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pos := (mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))).1
  obtain ⟨v,run,pv,_,gv,mv⟩ := gateK hc hp slab.high ctx slab.count slab.limit
  rw [if_pos lt] at pv
  have zero : v.getReg .x27 = 0 := (gv _ (by decide)).trans (ctx.kind.trans rows.2.2.2.2.2.1)
  obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
  rw [if_pos zero] at pw
  have mvw (p : Word) : w.getMem p = s.getMem p := (mw p).trans (mv p)
  have gvw : RegsPreserved [.x6,.x7] s w := gv.trans gw (by decide) (by decide)
  obtain ⟨u,hd,pu,head,gu,mu⟩ := join_headK hc pw hi (ctx.toHere.keep gvw (by decide)) (cur.same mvw)
  rw [if_neg (by simp)] at pu
  have mem (p : Word) : u.getMem p = s.getMem p := (mu _).trans (mvw _)
  have g : RegsPreserved modified s u := gvw.trans gu (by decide) (by decide)
  have cu : Context u i := ctx.keep g (by decide) (mem _) (mem _)
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have child {j : Nat} {A : PSt} (a : ChildAt s j A) : ChildAt u j A := by
    obtain ⟨ptr,high,tip,z⟩ := a
    exact ⟨by rw [mem,ptr],high,tip,z.congr (fun _ _ _ => mem _)⟩
  have num : (u.getReg .x6).toNat = headAt u i := by
    rw [head,headAt,headAt,mu,mvw]
  have pay := pending_runK walk hc pu il cu ((g _ (by decide)).trans hx1) (cur.same mem) num
    ((g _ (by decide)).trans index) (Nat.lt_of_le_of_lt (Nat.zero_le _) pos) bound (child a) (child b)
    loc (frame.rows rows) (slab.move (fun _ _ _ => mem _)) ls rs small mi lt
  refine Amt.steps (k1 := 6) (K := 73) ((run.trans step).trans hd) le_rfl le_rfl (pay.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,eq,ct,cq,next,atF,zt,gt,mt⟩
  exact ⟨calls,pt,eq,ct,cq,next,atF,zt,g.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mem j)⟩

def DrainedK (P : Word) (i cap nl nr st start : Nat) (s t : MachineState) (F : List PEnt)
    (cost calls : Nat) : Prop :=
  F.length = start+calls ∧ cost ≤ 79*calls+6 ∧ Context t i ∧
  Slab t i (d3.entry i) cap false F ∧ MoreI cap nl nr F st [] ∧
  (if cap ≤ F.length then t.pc = P+352 else t.pc = P+120 ∧ Cursor d3 t i st []) ∧
  clearFrom t (d3.entry i) start F.length ∧
  RegsPreserved clob s t ∧ MemEqOutside (update i (d3.entry i) start F.length) s t

theorem doneK (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (hi : i < 412) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (zero : s.getReg .x27 = 0)
    (slab : Slab s i (d3.entry i) cap false es)
    (mi : MoreI cap nl nr es st q) (stop : cap ≤ es.length ∨ q = []) :
    Amt im s (pure es) (79*(cap-es.length)+6)
      (DrainedK P i cap nl nr st es.length s) := by
  obtain ⟨v,run,pv,_,gv,mv⟩ := gateK hc hp slab.high ctx slab.count slab.limit
  have empty : MoreI cap nl nr es st [] := by
    refine ⟨mi.len,?_,?_⟩
    · rw [List.append_nil]; exact (List.nodup_append.mp mi.nodup).1
    · rw [List.append_nil]
      exact fun p h => mi.rng p (List.mem_append_left _ h)
  by_cases lt : es.length < cap
  · rw [if_pos lt] at pv
    have eq := stop.resolve_left (by omega)
    subst q
    obtain ⟨w,step,pw,gw,mw⟩ := kindK_run hc pv
    rw [if_pos ((gv _ (by decide)).trans zero)] at pw
    have mvw (p : Word) : w.getMem p = s.getMem p := (mw p).trans (mv p)
    have gvw : RegsPreserved [.x6,.x7] s w := gv.trans gw (by decide) (by decide)
    obtain ⟨t,hd,pt,_,gt,mt⟩ := join_headK hc pw hi (ctx.toHere.keep gvw (by decide)) (cur.same mvw)
    rw [if_pos rfl] at pt
    have mem (j : Word) : t.getMem j = s.getMem j := (mt _).trans (mvw _)
    have g : RegsPreserved modified s t := gvw.trans gt (by decide) (by decide)
    refine (Amt.steps (k1 := 6) (K := 0) ((run.trans step).trans hd) le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,le_rfl,ctx.keep g (by decide) (mem _) (mem _),slab.move (fun _ _ _ => mem _),
      empty,by rw [if_neg (by omega)]; exact ⟨pt,cur.same mem⟩,
      fun _ _ _ => by omega,fun r h => g r (fun hr => h ((by decide : modified ⊆ clob) hr)),fun j _ => mem j⟩
  · rw [if_neg lt] at pv
    refine (Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,by decide,ctx.keep gv (by decide) (mv _) (mv _),slab.move (fun _ _ _ => mv _),
      empty,by rw [if_pos (by omega)]; exact pv,fun _ _ _ => by omega,fun r h => gv r
        (fun hr => h ((by decide : [Reg.x6,.x7] ⊆ clob) hr)),fun j _ => mv j⟩

theorem drain_runK (walk : WalkK im P) (hc : CodeAt im P blockK) (hp : s.pc = P+32)
    (il : 2 ≤ i) (ctx : Context s i) (hx1 : s.getReg .x1 = P+32) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st q) :
    Amt im s (drain (htCtx 3 0 ys) cap k x L R es q) (79*(cap-es.length)+6)
      (DrainedK P i cap nl nr st es.length s) := by
  have hi : i < 412 := rows.2.1
  have zero : s.getReg .x27 = 0 := ctx.kind.trans rows.2.2.2.2.2.1
  induction q generalizing s es with
  | nil => rw [drain]; exact doneK hc hp hi ctx cur zero slab mi (.inr rfl)
  | cons p q ih =>
    rw [drain]
    by_cases full : cap ≤ es.length
    · rw [if_pos full]; exact doneK hc hp hi ctx cur zero slab mi (.inl full)
    rw [if_neg full]
    have lt : es.length < cap := by omega
    refine Amt.bind (turnK walk hc hp il ctx hx1 cur index bound a b loc rows slab ls rs small mi lt)
      (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,_,cu,cq,next,au,zu,gu,mu⟩
    have le : es.length+1 ≤ d3.capacity i := by
      have z : d3.capacity i = cap := rows.2.2.1
      omega
    have tail := ih pu cu ((gu _ (by decide)).trans hx1) cq ((gu _ (by decide)).trans index)
      (a.after mu il hi (by omega) (by omega) le) (b.after mu il hi (by omega) (by omega) le)
      ((update.rows hi slab.lo mu).rows rows) au next
      (cu.kind.trans ((update.rows hi slab.lo mu).rows rows).2.2.2.2.2.1)
    refine tail.mono (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rintro t F c h _ ⟨len,price,ct,atF,inv,exit,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at len zt mt
    have old : Eqr u t (d3.entry i) (d3.entry i+24*(es.length+1)) := by
      have := slab.lo
      have := slab.room
      intro j lo hi'
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    refine ⟨by omega,by omega,ct,atF,inv,exit,clearFrom.cons zu zt old,gu.trans gt (by decide) (by decide),?_⟩
    intro j hj
    rw [mt,mu]
    all_goals
      simp only [update,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega

shrincs_block halfK := symRun {} [0x0f5d7463#32] 0x1000#64 1

/-- HALF: a lazy half-step remains (+124) or the join is done (NEXT, +352). -/
theorem at_endK (link : CodeAt im (P+120) [0x0f5d7463#32]) (hp : s.pc = P+120)
    (num : s.getReg .x26 = W st) (total : s.getReg .x21 = W n)
    (small : st < 2^32) (bound : n < 2^32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if st < n then P+124 else P+352) ∧
      RegsPreserved [] s t ∧ ∀ j, t.getMem j = s.getMem j := by
  refine ⟨_,symRun_reloc halfK rfl link s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x26).ult (s.getReg .x21) then 4328#64 else 4100#64) +
    (P+120-4096#64) = _
  have lt : (!(s.getReg .x26).ult (s.getReg .x21)) = true ↔ ¬ st < n := by
    unfold W at num total
    simp [num,total,BitVec.ult]; omega
  simp only [lt]
  by_cases e : st < n
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off P 120 4100#64 124 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off P 120 4328#64 352 rfl

def advanceCodeK := chooseCode ++ loadNextCode ++ readPublishCode ++
  [0xed5ff06f#32] ++ stateCode ++ [0xec5ff06f#32]

theorem advance_lengthK : advanceCodeK.length = 57 := rfl

shrincs_block backHitK := symRun {} [0xed5ff06f#32] 0x1000#64 1
shrincs_block backSkipK := symRun {} [0xec5ff06f#32] 0x1000#64 1

def AdvanceQ (im : Image) (pc : Word) (aux : MachineState → Nat → Prop)
    (ys : List (List Node)) (i k x m cap : Nat) (l r : Tr) (L R : PSt) (nl nr : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {st : Nat}, s.pc = pc+480 →
    Prefix aux i cap nl nr s es st → Cursor d3 s i st [] →
    ChildAt s (2*i) L → ChildAt s (2*i+1) R → Rows d3.top s ys (.join m cap l r) i k x →
    es.length < cap → st < nl+nr →
    ∃ t steps cycles, Steps im s steps cycles t ∧ steps ≤ cycles ∧ cycles ≤ 160 ∧
      t.pc = pc+388 ∧ t.getReg .x1 = s.getReg .x1 ∧ Context t i ∧ Slab t i (d3.entry i) cap false es ∧
      Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) ∧
      t.getReg .x26 = W (st+1) ∧ t.getReg .x21 = W (nl+nr) ∧ aux t (st+1) ∧
      ChildAt t (2*i) L ∧ ChildAt t (2*i+1) R ∧ Rows d3.top t ys (.join m cap l r) i k x

structure NextK (pc : Word) (i m : Nat) (L R : PSt) (nl nr st : Nat)
    (s t : MachineState) : Prop where
  exit : t.pc = pc+388
  regs : RegsPreserved advanceRegs s t
  idx : t.getReg .x26 = W (st+1)
  edit : Edited s t i m L R nl nr
  front : Front i m L R nl nr t (st+1)
  cursor : Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st)

theorem chooseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+480)
    (num : s.getReg .x26 = W st) (ls : s.getReg .x3 = W nl) (rs : s.getReg .x4 = W nr)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (lt : st < nl+nr) :
    ∃ t n, n ≤ 8 ∧ Steps im s n n t ∧
      t.pc = (if st/2 < (if st%2 = 0 then nl else nr) then pc+512 else pc+692) ∧
      t.getReg .x17 = W (st%2) ∧ t.getReg .x15 = W (st/2) ∧ t.getReg .x26 = W (st+1) ∧
      t.getReg .x7 = 0 ∧ RegsPreserved nextRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+480) (chooseCode.take 6) := by
    rw [← BitVec.add_zero (pc+480)]; exact CodeAt.sub hc 0 6 (by decide)
  have run := symRun_reloc chooseBlock rfl c s hp trivial
  let v := chooseBlock.res.st.toState s (chooseBlock.res.pc.eval s + (pc+480-4096#64))
  have gv : RegsPreserved nextRegs s v := SymState.regsPreserved rfl s _
  have par : (s.getReg .x26 &&& 1#64) = W (st%2) := by
    rw [num,show 1#64 = W (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_and,BitVec.toNat_ofNat]
    norm_num
    omega
  have index : v.getReg .x15 = W (st/2) := by
    change s.getReg .x26 >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    simp [num,W,Nat.shiftRight_eq_div_pow]; omega
  have step : v.getReg .x26 = W (st+1) := by
    change s.getReg .x26 + 1#64 = _
    unfold W at num ⊢
    rw [num,bv_ofNat_add st 1]
  have z : W (st%2) = 0#64 ↔ st%2 = 0 := by
    rw [← BitVec.toNat_inj]; simp [W]; omega
  have pv : v.pc = if st%2 = 0 then pc+508 else pc+504 := by
    change (if (s.getReg .x26 &&& 1#64) == 0#64 then 4124#64 else 4120#64) +
      (pc+480-4096#64) = _
    by_cases h : st%2 = 0
    · simpa [par,z,h] using bv_reloc_off pc 480 4124 508 rfl
    · simpa [par,z,h] using bv_reloc_off pc 480 4120 504 rfl
  let len := if st%2 = 0 then nl else nr
  have pick : ∃ u k, k ≤ 7 ∧ Steps im s k k u ∧ u.pc = pc+508 ∧
      u.getReg .x6 = W len ∧ u.getReg .x17 = W (st%2) ∧ u.getReg .x15 = W (st/2) ∧
      u.getReg .x26 = W (st+1) ∧ u.getReg .x7 = 0 ∧ RegsPreserved nextRegs s u ∧
      ∀ p, u.getMem p = s.getMem p := by
    by_cases h : st%2 = 0
    · rw [if_pos h] at pv
      exact ⟨v,6,by decide,run,pv,by unfold len; rw [if_pos h]; exact ls,par,index,step,rfl,gv,fun _ => rfl⟩
    rw [if_neg h] at pv
    have link : CodeAt im (pc+504) [0x00020313#32] := by
      have a := CodeAt.sub hc 6 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    have r := symRun_reloc otherBlock rfl link v pv trivial
    have g := SymState.regsPreserved (st := otherBlock.res.st) (clob := [.x6]) rfl v
      (otherBlock.res.pc.eval v + (pc+504-4096#64))
    exact ⟨_,7,le_rfl,run.trans r,bv_reloc_off pc 504 4100 508 rfl,
      by unfold len; rw [if_neg h]; exact rs,par,index,step,rfl,gv.trans g (by decide) (by decide),fun _ => rfl⟩
  obtain ⟨u,k,hk,r,pu,size,side,ix,nxt,zero,g,mem⟩ := pick
  have link : CodeAt im (pc+508) [0x0a67fc63#32] := by
    have a := CodeAt.sub hc 7 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,k+1,by omega,r.trans (symRun_reloc pastBlock rfl link u pu trivial),?_,side,ix,nxt,zero,g.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),fun z => mem z⟩
  rw [SymState.toState_pc]
  change (if !(u.getReg .x15).ult (u.getReg .x6) then 4280#64 else 4100#64) +
    (pc+508-4096#64) = (if st/2 < len then _ else _)
  have test : (!(u.getReg .x15).ult (u.getReg .x6)) = true ↔ ¬ st/2 < len := by
    have hl : len ≤ 65535 := by unfold len; split <;> omega
    simp [ix,size,W,BitVec.ult]; omega
  simp only [test]
  by_cases e : st/2 < len
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 508 4100#64 512 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 508 4280#64 692 rfl

theorem value_nextK (hc : CodeAt im (pc+480) advanceCodeK) (pu : s.pc = pc+532)
    {v : Node} (base : s.getReg .x16 = W eb) (ix : s.getReg .x15 = W j)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x13,.x14,.x15] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cp : CodeAt im (pc+532) (loadNextCode.drop 5) := by
    have a := CodeAt.sub hc 13 7 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have loc : s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) =
      W (eb+24*j) := by rw [base,ix]; unfold W; rw [t24,bv_ofNat_add]
  have hm : MEMORY_BYTES = 2^24 := rfl
  have load := symRun_reloc nextValue rfl cp s pu (by
    simp only [Result.obligs,nextValue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (1#64).toNat % 64 = 1 by rfl,show (3#64).toNat % 64 = 3 by rfl,loc]
    simp only [W,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := nextValue.res.st.toState s (nextValue.res.pc.eval s + (pc+532-4096#64))
  have gt : RegsPreserved [.x6,.x13,.x14,.x15] s t := SymState.regsPreserved rfl s _
  refine ⟨t,load,bv_reloc_off pc 532 4124 560 rfl,base,?_,?_,?_,
    gt,fun _ => rfl⟩
  · change s.getReg .x15 + 1#64 = _
    rw [ix]; unfold W; rw [bv_ofNat_add j 1]
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3)) = _
    rw [loc]; exact val.1
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) + 8#64) = _
    rw [loc]; unfold W; rw [bv_ofNat_add _ 8]; exact val.2.1

theorem read_baseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+528)
    (hi : j < 824) (reg : s.getReg .x6 = W (stateAddr j))
    (ptr : (extractWord32 (s.getMem (W (stateAddr j+8))) 0).toNat = eb) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+528) [0x00836803#32] := by
    have a := CodeAt.sub hc 12 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,symRun_reloc nextRead rfl c s hp (by
    simp only [Result.obligs,nextRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega),bv_reloc_off pc 528 4100 532 rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (extractWord32 (s.getMem (s.getReg .x6 + 8#64)) 0).zeroExtend 64 = _
  rw [reg]; unfold W; rw [bv_ofNat_add (stateAddr j) 8,← ptr]
  apply BitVec.eq_of_toNat_eq
  simp [W]

theorem load_baseK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+512)
    {side : Nat} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x6,.x7,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+512) (loadNextCode.take 4) := by
    have a := CodeAt.sub hc 8 4 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have addr : ((s.getReg .x8 <<< 7) + s.getReg .x18) + (s.getReg .x17 <<< 6) =
      W (stateAddr (2*i+side)) := by
    have high : W i <<< 7 = W (128*i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    have low : W side <<< 6 = W (64*side) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    rw [id,tbl,par,high,low]
    unfold W
    rw [show (0x40000 : Word) = 0x40000#64 by rfl,bv_ofNat_add (128*i) 0x40000,bv_ofNat_add]
    congr 1; unfold stateAddr; omega
  have step := symRun_reloc nextBase rfl c s hp trivial
  let u := nextBase.res.st.toState s (nextBase.res.pc.eval s + (pc+512-4096#64))
  have g : RegsPreserved [.x6,.x7] s u := SymState.regsPreserved rfl s _
  have pu : u.pc = pc+528 := bv_reloc_off pc 512 4112 528 rfl
  have h : u.getReg .x6 = W (stateAddr (2*i+side)) := addr
  obtain ⟨t,r,pt,base,gt,mt⟩ := read_baseK hc pu (by omega : 2*i+side < 824) h (eb := eb) ptr
  exact ⟨t,step.trans r,pt,base,g.trans gt (by decide) (by decide),fun z => mt z⟩

theorem load_nextK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+512)
    {side : Nat} {v : Node} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side) (idx : s.getReg .x15 = W j)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  obtain ⟨u,step,pu,base,g,mem⟩ := load_baseK hc hp hi hs id tbl par ptr
  have vu : Val u (eb+24*j) v := by unfold Val; rw [mem,mem]; exact val
  obtain ⟨t,r,pt,b,idx',lo,high,gt,mt⟩ := value_nextK hc pu base ((g _ (by decide)).trans idx) ea room vu
  exact ⟨t,step.trans r,pt,b,idx',lo,high,g.trans gt (by decide) (by decide),fun z => (mt z).trans (mem z)⟩

theorem backK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+688 ∨ s.pc = pc+704) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+388 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  rcases hp with h|h
  · have c : CodeAt im (pc+688) [0xed5ff06f#32] := by
      have a := CodeAt.sub hc 52 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backHitK rfl c s h trivial,bv_reloc_off pc 688 3796 388 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have c : CodeAt im (pc+704) [0xec5ff06f#32] := by
      have a := CodeAt.sub hc 56 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backSkipK rfl c s h trivial,bv_reloc_off pc 704 3780 388 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem read_nextK (hc : CodeAt im (pc+480) advanceCodeK) (hp : u.pc = pc+512)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (idx : u.getReg .x15 = W (st/2))
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t n c, Steps im u n c t ∧ n ≤ c ∧ c ≤ 56 ∧ NextK pc i m L R nl nr st s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hm,hu,_⟩ := v.2 i (by omega) hi
  change d3.bucket i%8 = 0 at ba
  change 0 < d3.modulus i at hm
  change d3.modulus i ≤ 2^20 at hu
  rw [md] at hm hu
  have ⟨bd,hiB⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at hiB
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have hlo (side : Nat) (hs : side < 2) : 0x700000 ≤ d3.entry (2*i+side) :=
    (v.1 _ (by omega) (by change 2*i+side < 824; omega)).2.1
  obtain ⟨ptr,al,room,val,hv⟩ := next_input il hi a b wl wr ls rs he
  have ptr' := ptr
  rw [← mu] at ptr'
  have val' := val
  unfold Val at val'
  rw [← mu,← mu] at val'
  obtain ⟨w,load,pw,base,index,low,high,gw,mw⟩ := load_nextK hc hp hi (by omega : st%2 < 2)
    ((gu _ (by decide)).trans ctx.id) ((gu _ (by decide)).trans ctx.base) par idx ptr' al room val'
  have mem (z : Word) := (mw z).trans (mu z)
  have row' : Packed.RowAt w (stateAddr i) m (d3.bucket i) :=
    ⟨row.align,row.bound,by rw [mem,row.modulus],by rw [mem,row.buckets],by rw [mem,row.radix]⟩
  obtain ⟨zero,own,opp⟩ := f.choose he
  have zero' : fld 32 w (d3.entry (2*i+st%2)) (st/2) = 0 := by
    unfold fld lw at zero ⊢; rw [mem,zero]
  have bounds :
      d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.bucket i ∧
      d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.bucket i ∧
      (d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.entry (2*i+(1-st%2)) ∨
       d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.entry (2*i+st%2)) := by
    have := b.high
    rcases Nat.mod_two_eq_zero_or_one st with h|h <;> simp [h] at he ⊢ <;> omega
  have link : CodeAt im (pc+560) readPublishCode := by
    have z := CodeAt.sub hc 20 32 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  have sm : st/2 < 65535 := by split at he <;> omega
  obtain ⟨z,k,hk,run,pz,gz,mz,q1,q2,side,count,data,chain⟩ :=
    read_publish_data link w pw _ m _ _ _ hm hu ba (by unfold MEMORY_BYTES; omega)
      al (hlo _ (by omega : st%2 < 2)) (hlo _ (by omega : 1-st%2 < 2)) row'
      ((gw _ (by decide)).trans ((gu _ (by decide)).trans ctx.row)) L.es R.es st nl nr ls rs he
      ((gw _ (by decide)).trans par) base index sm zero' bounds.1 bounds.2.1 bounds.2.2
      (own.same mem) (opp.same mem) (Or.inl hv) low high
  have cq : Cursor d3 z i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) :=
    pending_cursor ⟨side.trans (by omega),chain⟩
  obtain ⟨t,jump,pt,gt,mt⟩ := backK hc (Or.inl (by rw [pz,BitVec.add_assoc]; rfl))
  have patch := (payload_of_mem (s := s) (t := w) (fun _ _ _ => mem _)).trans data
  have patch' := patch.trans (payload_of_mem (t := t) (fun _ _ _ => mt _))
  have cnt : countAt t (stateAddr i) = countAt s (stateAddr i) := by
    unfold countAt; rw [mt,count,mem]
  let p := Packed.slot (d3.bucket i) (((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat % m) (st%2)
  have slot : d3.bucket i ≤ p-p%8 ∧ p-p%8+8 ≤ d3.bucket i+8*m := by
    have := Nat.mod_lt ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat hm
    change d3.bucket i%8 = 0 at ba
    unfold p Packed.slot; omega
  have ⟨edit,zl,zr⟩ := published hi il a b sep ls rs bd slot he f
    (fun x hx => (mt x).trans ((mz x hx).trans (mem x))) cnt patch'
  have reg : RegsPreserved advanceRegs s z :=
    (gu.trans (c := advanceRegs) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  refine ⟨t,_,_,(load.trans run).trans jump,by omega,by omega,
    pt,reg.trans gt (by decide) (by decide),?_,edit,
    Front.after_read he (q1.same mt) (q2.same mt) zl zr,cq.same mt⟩
  rw [gt _ (by decide),gz _ (by decide),gw _ (by decide),nxt]

theorem skip_nextK (hc : CodeAt im (pc+480) advanceCodeK) (hp : u.pc = pc+692)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (ctx : Context s i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (f : Front i m L R nl nr s st)
    (he : ¬st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (zero : u.getReg .x7 = 0)
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t, Steps im u 4 4 t ∧ NextK pc i m L R nl nr st s t := by
  have link : CodeAt im (pc+692) stateCode := by
    have z := CodeAt.sub hc 53 3 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  obtain ⟨v,run,pv,head,side,count,gv,mv⟩ :=
    state_run link u hp (stateAddr i) (st%2) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by omega) ((gu _ (by decide)).trans ctx.row) par
      (by rw [zero]; decide)
  obtain ⟨t,jump,pt,gt,mt⟩ := backK hc (Or.inr (by rw [pv,BitVec.add_assoc]; rfl))
  have valid : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (valid.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (valid.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have same (z : Word) (hz : 0x700000 ≤ z.toNat) : t.getMem z = s.getMem z :=
    (mt z).trans ((mv z (by simp [stateAddr]; omega)).trans (mu z))
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) : Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    exact same _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have edit : Edited s t i m L R nl nr :=
    ⟨fun z hz => (mt z).trans ((mv z (by
        simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
        exact hz.1)).trans (mu z)),
     by unfold countAt; rw [mt,count,mu],pay lo a.high,pay lo' b.high⟩
  have ff := f.move il hi md (by have := a.high; omega) (by have := b.high; omega)
    (t := t) (fun z hz _ => same z (by omega))
  have lens : leftN (st+1) nl = leftN st nl ∧ rightN (st+1) nr = rightN st nr := by
    unfold leftN rightN; split at he <;> omega
  have next : Front i m L R nl nr t (st+1) := by
    exact ⟨lens.1.symm ▸ ff.left,lens.2.symm ▸ ff.right,lens.1.symm ▸ ff.zl,lens.2.symm ▸ ff.zr⟩
  have reg : RegsPreserved advanceRegs s t :=
    (gu.trans (c := advanceRegs) gv (by decide) (by decide)).trans gt (by decide) (by decide)
  refine ⟨t,run.trans jump,pt,reg,(gt _ (by decide)).trans ((gv _ (by decide)).trans nxt),edit,next,?_⟩
  rw [newP_skip he]
  exact pending_cursor ⟨by rw [mt,side],[],by rw [mt,head,zero]; rfl,trivial,rfl⟩

theorem next_runK (hc : CodeAt im (pc+480) advanceCodeK) (hp : s.pc = pc+480)
    (il : 2 ≤ i) (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (num : s.getReg .x26 = W st) (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (lt : st < nl+nr) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ 64 ∧ NextK pc i m L R nl nr st s t := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨u,n,bill,run,pu,par,idx,nxt,zero,gu,mu⟩ := chooseK hc hp num left right small lt
  by_cases he : st/2 < if st%2 = 0 then nl else nr
  · rw [if_pos he] at pu
    obtain ⟨t,j,c,r,hj,hc',done⟩ :=
      read_nextK hc pu il hi md rows.2.2.2.2.1 ctx a b sep wl wr ls rs small f he par idx nxt gu mu
    exact ⟨t,_,_,run.trans r,by omega,by omega,done⟩
  · rw [if_neg he] at pu
    obtain ⟨t,r,done⟩ := skip_nextK hc pu il hi md ctx a b ls rs f he par zero nxt gu mu
    exact ⟨t,_,_,run.trans r,le_rfl,by omega,done⟩

theorem advanceK (hc : CodeAt im (pc+480) advanceCodeK)
    (il : 2 ≤ i) (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) :
    AdvanceQ im pc (Progress orig i m cap start L R nl nr) ys i k x m cap l r L R nl nr := by
  intro s es st hp pref _ a b rows _ lt
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have keep := pref.keep
  obtain ⟨t,n,c,run,nc,bill,post⟩ := next_runK hc hp il rows pref.ctx a b sep wl wr ls rs small
    keep.front pref.num keep.left keep.right lt
  have h := post.edit
  have frame := h.rows il hi
  have g := post.regs
  have valid : d3.Valid := Setup.plan_valid 3 0
  have bound (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*cap ≤ d3.entry j := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) valid il ij jh
  have low := bound (2*i) (by omega) (by omega)
  have low' := bound (2*i+1) (by omega) (by omega)
  have lo := pref.slab.lo
  have bd := (Plan.bucket_room valid (by omega) hi).1
  have room : d3.entry i+24*cap ≤ d3.bucket 1 := by
    rw [← size]; exact Plan.entry_room valid il (by omega)
  have tree : t.getMem 0x1008 = s.getMem 0x1008 := by
    apply h.mem
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  have ct : Context t i :=
    ⟨⟨(g _ (by decide)).trans pref.ctx.id,(g _ (by decide)).trans pref.ctx.row,
      (g _ (by decide)).trans pref.ctx.base⟩,(g _ (by decide)).trans pref.ctx.buf,
      (g _ (by decide)).trans pref.ctx.radix,tree.trans pref.ctx.tree,
      (g _ (by decide)).trans (pref.ctx.kind.trans (frame.row i (by change i < 824; omega)
        40 (by decide) (by decide)).symm)⟩
  have slab := pref.slab
  have ih : i < 824 := by omega
  have atF : Slab t i (d3.entry i) cap false es := by
    refine ⟨slab.high,slab.align,slab.lo,slab.room,slab.small,slab.len,h.count.trans slab.count,
      ?_,?_,slab.data.move ?_⟩
    · have eq := frame.row i ih 0 (by decide) (by decide)
      rw [Nat.add_zero] at eq
      rw [W,eq]; exact slab.limit
    · rw [W,frame.row i ih 8 (by decide) (by decide)]; exact slab.ptr
    · intro z zl zh
      have := slab.len
      rw [List.length_mapIdx] at zh
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
      simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  refine ⟨t,n,c,run,nc,by omega,post.exit,g _ (by decide),ct,atF,post.cursor,post.idx,(g _ (by decide)).trans pref.total,
    ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,post.front,?_,
      keep.regs.trans g (by decide) (by decide),keep.ldata.trans h.left,keep.rdata.trans h.right,?_⟩,
    a.edit (by omega) frame h.left,b.edit (by omega) frame h.right,frame.rows rows⟩
  · intro z hz
    exact (h.mem z (fun p hp => hz p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))).trans
      (keep.mem z hz)
  · rw [h.count]
    apply keep.fresh.move
    rw [slab.count]
    intro z zl zh
    have := slab.len
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

/-- The advance code's virtual base: the K18 advance code sits at P+124 = (P+QK)+480. -/
def QK : Word := 0xfffffffffffffe9c#64

theorem qk_off (P a b : Word) (h : QK + a = b) : P+QK+a = P+b := by
  rw [BitVec.add_assoc, h]

theorem more_loop_writesK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (link : CodeAt im (P+120) [0x0f5d7463#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (x1of : ∀ {s : MachineState} {st : Nat}, aux s st → s.getReg .x1 = P+32)
    (advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = P+32) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (79*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = P+352 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  induction remaining using Nat.strong_induction_on generalizing s st es q with
  | h remaining ih =>
    rw [moreP_drain]
    have hi : i < 412 := rows.2.1
    have d := drain_runK walk hc hp il ctx (x1of keep) cur index (by omega) a b loc rows slab ls rs small mi
    refine Amt.bind d (by omega) ?_
    rintro u F cost calls _ ⟨flen,price,cu,au,inv,exit,zu,gu,mu⟩
    have ku := stable lower (by omega : es.length ≤ F.length) au.len keep slab.count au.count zu gu mu
    have num := (gu _ (by decide : Reg.x26 ∉ clob)).trans index
    have sum := (gu _ (by decide : Reg.x21 ∉ clob)).trans total
    by_cases full : cap ≤ F.length
    · rw [if_pos full] at exit ⊢
      exact Amt.pure ⟨exit,flen,st,cu,au,inv,num,sum,ku⟩
    rw [if_neg full] at exit ⊢
    obtain ⟨v,run,pv,gv,mv⟩ := at_endK link exit.1 num sum (by omega) (by omega)
    have mem : MemEqOutside (update i (d3.entry i) es.length F.length) s v :=
      fun j hj => (mv _).trans (mu j hj)
    have pref : Prefix aux i cap nl nr v F st :=
      ⟨cu.keep gv (by decide) (mv _) (mv _),au.move (fun _ _ _ => mv _),inv,
        (gv _ (by decide)).trans num,(gv _ (by decide)).trans sum,
        stable lower (by omega : es.length ≤ F.length) au.len keep slab.count
          (au.move (t := v) (fun _ _ _ => mv _)).count (zu.move (fun _ _ _ => mv _)) (gu.trans gv (by decide) (by decide)) mem⟩
    have sz := au.len
    rw [show seed+remaining+(cap-F.length) = seed+remaining+(cap-F.length-1)+1 by omega,
      moreP,if_neg full,List.length_take,List.length_take,min_eq_left ls,min_eq_left rs]
    by_cases h : st < nl+nr
    · rw [if_pos h] at pv ⊢
      have le : F.length ≤ d3.capacity i := by
        have z : d3.capacity i = cap := rows.2.2.1
        omega
      obtain ⟨w,n,c,step,nc,bill,pw,_,cw,aw,cq,num',sum',kw,lw,rw',rows'⟩ :=
        advance (by rw [pv]; exact (qk_off P 480 124 (by decide)).symm) pref (exit.2.same mv)
          (a.after mem il hi (by omega) (by omega) le)
          (b.after mem il hi (by omega) (by omega) le) ((update.rows hi slab.lo mem).rows rows)
          (by omega) h
      rw [qk_off P 388 32 (by decide)] at pw
      have next : MoreI cap nl nr F (st+1) (newP m (L.es.take nl) (R.es.take nr) st) := by
        have a1 : (L.es.take nl).length = nl := by simp [ls]
        have b1 : (R.es.take nr).length = nr := by simp [rs]
        have z : MoreI cap (L.es.take nl).length (R.es.take nr).length F st [] := by rwa [a1,b1]
        simpa only [a1,b1] using z.read (b := m)
      have recRun := ih (remaining-1) (by omega) (by omega) (by omega) pw cw cq num' sum' kw lw rw' rows' aw next
      rw [show seed+remaining+(cap-F.length-1) = seed+(remaining-1)+(cap-F.length) by omega]
      refine Amt.mono (K := 161+(79*(cap-F.length)+167*(remaining-1)+7)) ?_
        (by omega) (fun _ _ _ _ _ z => z)
      refine Amt.steps (k1 := 161) (run.trans step) (by omega) (by omega) (recRun.mono le_rfl ?_)
      rintro t G _ _ _ ⟨pt,size,post⟩
      exact ⟨pt,by omega,post⟩
    · rw [if_neg h] at pv ⊢
      exact (Amt.steps (k1 := 1) (K := 0) run le_rfl le_rfl (Amt.pure
        (Q := fun t G _ count => t.pc = P+352 ∧ G.length = es.length+(calls+count) ∧
          ∃ step, Prefix aux i cap nl nr t G step) ⟨pv,flen,st,pref⟩)).mono
        (by omega) (fun _ _ _ _ _ z => z)

theorem more_run_writesK (walk : WalkK im P) (hc : CodeAt im P blockK)
    (link : CodeAt im (P+120) [0x0f5d7463#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (x1of : ∀ {s : MachineState} {st : Nat}, aux s st → s.getReg .x1 = P+32)
    (advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → t.getReg .x1 = P+32 → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (79*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = P+352 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  obtain ⟨v,run,pv,ctx,gv,mv⟩ := enterK hc hp slab.high id
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < 2^64) :
      v.getMem (W j) = s.getMem (W j) := by
    apply mv
    unfold W; rw [bv_ofNat_toNat_of_lt hi]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have frame : RowFrame d3.top s v := by
    constructor
    · intro y hy o ho _
      change y < 824 at hy
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    · intro z lo hi
      exact high z (by omega) (by omega)
  have cq := Cursor.frameHash (d := d3.top) cur valid (by omega) rows.2.1 high
  have child {j : Nat} {A : PSt} (jl : 2 ≤ j) (jh : j < 824) (h : ChildAt s j A) :
      ChildAt v j A := by
    obtain ⟨ptr,room,tip,data⟩ := h
    rw [Setup.top_bounds.1] at room
    have low : 0x700000 ≤ d3.entry j := (valid.1 j jl jh).2.1
    refine ⟨?_,by rw [Setup.top_bounds.1]; exact room,tip,data.congr ?_⟩
    · rw [high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),ptr]
    · intro z l h
      rw [List.length_mapIdx] at h
      exact high z (by omega) (by omega)
  have hi : i < 412 := rows.2.1
  have loop := more_loop_writesK walk hc link il loc ls rs small @stable lower @x1of @advance (es.length+st) (nl+nr-st)
    (by omega) pv ctx.toContext cq ((gv _ (by decide)).trans index) ((gv _ (by decide)).trans total)
    (keep _ gv mv ctx.link) (child (by omega) (by omega) a) (child (by omega) (by omega) b)
    (frame.rows rows) (slab.move (fun j lo hi => high j lo (by unfold MEMORY_BYTES at hi; omega))) mi
  have := mi.len
  rw [show cap+nl+nr = es.length+st+(nl+nr-st)+(cap-es.length) by omega,
    show 79*(cap-es.length)+167*(nl+nr-st)+15 = 8+(79*(cap-es.length)+167*(nl+nr-st)+7) by omega]
  exact Amt.steps (k1 := 8) run le_rfl le_rfl loop

theorem progress_startK (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (cnt : countAt s (stateAddr i) = start)
    (g : RegsPreserved [.x1,.x9,.x18,.x22,.x23,.x27] s t)
    (mem : MemEqOutside [(0x1008,0x1010)] s t) :
    Progress s i m cap start L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) :
      Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  refine ⟨(g _ (by decide)).trans left,(g _ (by decide)).trans right,
    f.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    fun r hr => g r (fun h => hr ((by decide : [Reg.x1,.x9,.x18,.x22,.x23,.x27] ⊆ moreRegs) h)),
    pay lo a.high,pay lo' b.high,?_⟩
  · intro p pl _
    apply mem; simp; omega
  · intro p out
    have := out _ (List.mem_cons_self ..)
    apply mem; simp at this ⊢; omega
  · have eq : countAt t (stateAddr i) = start := by
      unfold countAt
      rw [mem]; exact cnt
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp [stateAddr]; omega
    rw [eq]
    exact fun _ _ _ => by omega

def completionCodeK := blockK ++ [0x0f5d7463#32] ++ advanceCodeK

theorem completion_lengthK : completionCodeK.length = 88 := rfl

theorem completion_linkK (hc : CodeAt im P completionCodeK) :
    CodeAt im P blockK ∧ CodeAt im (P+120) [0x0f5d7463#32] ∧ CodeAt im (P+QK+480) advanceCodeK := by
  refine ⟨by rw [← BitVec.add_zero P]; exact CodeAt.sub hc 0 30 (by decide),
    CodeAt.sub hc 30 1 (by decide),?_⟩
  rw [qk_off P 480 124 (by decide)]
  exact CodeAt.sub hc 31 57 (by decide)

theorem complete_joinK (walk : WalkK im P) (hc : CodeAt im P completionCodeK)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (79*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = P+352 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix (Progress s i m cap es.length L R nl nr) i cap nl nr t F step := by
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨body,link,ext⟩ := completion_linkK hc
  let aux := fun (t : MachineState) (st' : Nat) =>
    Progress s i m cap es.length L R nl nr t st' ∧ t.getReg .x1 = P+32
  have stable : StableWrites aux i cap es.length := fun lo le' hi' h c1 c2 cl g m' =>
    ⟨progress_stable il hi md size a b ls rs lo le' hi' h.1 c1 c2 cl g m',(g _ (by decide)).trans h.2⟩
  have advance : AdvanceQ im (P+QK) aux ys i k x m cap l r L R nl nr := by
    intro s' es' st' hp' pref cur' a' b' rows' lt' h'
    obtain ⟨t,n,c,run,nc,bill,pt,x1,rest⟩ :=
      (advanceK ext il sep wl wr ls rs small (orig := s) (start := es.length) : AdvanceQ im (P+QK) _ ys i k x m cap l r L R nl nr) hp' ⟨pref.ctx,pref.slab,pref.pairs,pref.num,pref.total,pref.keep.1⟩
      cur' a' b' rows' lt' h'
    obtain ⟨ct,atF,cq,num,sum,kt,rest⟩ := rest
    exact ⟨t,n,c,run,nc,bill,pt,x1,ct,atF,cq,num,sum,⟨kt,x1.trans pref.keep.2⟩,rest⟩
  have run := more_run_writesK walk body link il loc ls rs small (start := es.length) (aux := aux)
    stable le_rfl (fun h => h.2) advance
    hp id cur index total (fun _ g m' h1 => ⟨progress_startK il hi md a b ls rs left right f slab.count g m',h1⟩)
    a b rows slab mi le
  refine run.mono le_rfl ?_
  rintro t F c calls price ⟨pt,len,step,ct,atF,inv,num,sum,keep⟩
  exact ⟨pt,len,step,ct,atF,inv,num,sum,keep.1⟩

theorem join_from_childrenK (walk : WalkK im P) (hc : CodeAt im P completionCodeK)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    {a b : Top.Child} {A B : PSt}
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = P) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
      (cap+a.2.1+b.2.1) es st q) (79*(cap-es.length)+167*(a.2.1+b.2.1-st)+15)
      fun t F _ calls => t.pc = P+352 ∧ F.length = es.length+calls ∧ Filled s t i m cap es F a b := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have sum : st ≤ a.2.1+b.2.1 := by have := ca.lower; have := cb.lower; omega
  have front := front_of_children queues even ca.pre cb.pre ca.lower cb.lower ca.links cb.links
  have run := complete_joinK walk hc il loc ca.upper cb.upper
    ⟨ca.short (by omega) (by omega),cb.short (by omega) (by omega)⟩
    (child_separation il hi ca.fit) wl wr hp id cur index total left right front
    ca.child cb.child rows slab (mi.mono ca.lower cb.lower) sum
  refine (Wk.Amt.inv run (Wk.more_pre _ _ _ _ _ _ _ _ _ _ _ _)).mono le_rfl ?_
  rintro t F c calls price ⟨⟨pt,len,step,post⟩,pre⟩
  have z := post.keep.fresh
  rw [post.slab.count] at z
  exact ⟨pt,len,pre,z,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := a.1) (by omega) (by omega) post.keep.ldata ca.waiting,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := b.1) (by omega) (by omega) post.keep.rdata cb.waiting,step,post⟩

def childCodeK := completionCodeK ++ [0x19c00313#32,0x04646863#32] ++ tipIndices
theorem child_lengthK : childCodeK.length = 109 := rfl
theorem child_completionK (hc : CodeAt im P childCodeK) : CodeAt im P completionCodeK := by
  rw [← BitVec.add_zero P]
  exact CodeAt.sub hc 0 88 (by decide)

theorem child_dispatchK (hc : CodeAt im P childCodeK) (hp : s.pc = P+352)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then P+436 else P+360) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc whichChild rfl (CodeAt.sub hc 88 2 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4180#64 else 4104#64) + (P+352-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off P 352 4180 436 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off P 352 4104 360 rfl
theorem tip_childK (walk : WalkK im P) (hc : CodeAt im P childCodeK)
    (hp : s.pc = P) (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (32+65*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = P+436 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ Completed t i (.tip es) a ∧
        Batch t (.tip cap) i a.1 ∧ MemEqOutside (tipWrites i es.length) s t := by
  have five : cap = 5 := loc.tip.1
  subst cap
  have run := Wk.Amt.inv (batch_tipK walk (completion_linkK (child_completionK hc)).1 hp loc id hd rows ev rest) (Wk.batch_pre _ _ _ _)
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u a c calls price ⟨⟨num,pu,sp,idx,desc,done,fresh,mu⟩,pre⟩
  obtain ⟨F,rfl,len,slab,ih,size,il,room,data⟩ := done
  have hi : i < 824 := ih
  have limit : d3.capacity i = 5 := size
  have bound := room
  rw [Setup.top_bounds.1,len] at bound
  obtain ⟨al,lo,last⟩ := candidates_space (n := 5) slab.lo bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  have indices : CodeAt im (P+360) tipIndices := CodeAt.sub hc 90 19 (by decide)
  obtain ⟨w,go,pw,gw,mw⟩ := child_dispatchK hc pu idx hi
  have large : 412 ≤ i := rows.1
  rw [if_neg (by omega)] at pw
  obtain ⟨v,a,pv,row,base,gv,mv⟩ := tip_base indices pw ((gw _ (by decide)).trans idx)
    hi (eb := d3.entry i) (by rw [mw]; exact slab.ptr) (by omega)
  obtain ⟨t,b,pt,gt,mt,arr,stop⟩ := tip_stores indices pv hi row al lo last base
  have mem : MemEqOutside (tipArea i (candidates (d3.entry i))) u t :=
    fun p h => (mt p h).trans ((mv p).trans (mw p))
  have frame : RowFrame d3.top u t := by
    constructor
    · intro j jh o oh side
      change j < 824 at jh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    · intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  have lo' := slab.lo
  have same : Eqr u t (d3.entry i) (d3.entry i+24*5) := by
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have marked := slab.data.move (t := t) (by rwa [List.length_mapIdx,len])
  have ptr : (extractWord32 (t.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i :=
    ((frame.descriptors desc).2 _ (by omega) ih).2
  have cnt : countAt t (stateAddr i) = F.length := by
    unfold countAt
    rw [mem]; exact slab.count
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g : RegsPreserved [.x6,.x9,.x18,.x21,.x22,.x23] u t :=
    (gw.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x9,.x18,.x21,.x23] u v).trans
      gt (by decide) (by decide)
  refine (Amt.steps (k1 := 21) (K := 0) ((go.trans a).trans b) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [BitVec.add_assoc] at pt
  refine ⟨num,pt,(g _ (by decide)).trans sp,(g _ (by decide)).trans idx,frame.descriptors desc,
    ⟨pre,ev,len.ge,limit.ge,?_,fresh.move same,true,ptr,cnt,marked,room,?_,
      List.range 5,List.nodup_range,?_,by rw [List.length_range,limit],rfl,arr,?_⟩,
    ⟨ih,size,il,room,ptr,data.high,marked.1,by simp⟩,?_⟩
  · change F.length ≤ _
    rw [limit,len]; split <;> decide
  · change F.length ≤ _
    omega
  · intro j hj
    change j < F.length
    rw [len]
    exact List.mem_range.mp hj
  · rw [List.length_range]; exact stop
  · intro p out
    rw [mem,mu]
    all_goals
      simp only [tipWrites,tipArea,changes,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega



/-- K18: the keygen walk at 0x17e0 (`kgWalk`, KL1) holds every piece the block at 0x1f88 calls. -/
theorem walkK_of (hc : CodeAt im 0x17e0 kgWalk) : WalkK im 0x1f88 := by
  have e : (0x1f88 : Word)+VK = 0x17e0 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [e]
  · exact ⟨code_at_eq (CodeAt.sub hc 66 14 (by decide)) (by decide),
      code_at_eq (CodeAt.sub hc 80 4 (by decide)) (by decide),
      code_at_eq (CodeAt.sub hc 84 1 (by decide)) (by decide),
      code_at_eq (CodeAt.sub hc 85 8 (by decide)) (by decide)⟩
  · exact code_at_eq (CodeAt.sub hc 12 28 (by decide)) (by decide)
  · exact code_at_eq (CodeAt.sub hc 49 14 (by decide)) (by decide)
  · exact code_at_eq (CodeAt.sub hc 63 1 (by decide)) (by decide)
  · exact code_at_eq (CodeAt.sub hc 64 2 (by decide)) (by decide)
  · exact code_at_eq (CodeAt.sub hc 93 9 (by decide)) (by decide)
  · exact code_at_eq (CodeAt.sub hc 102 4 (by decide)) (by decide)

end FallbackK

section KeygenSchedule
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt} {base sp : Word}
  {A B : PSt} {nx : Nat} {y : Nat} {U J : List Nat} {remaining : Nat} {pairs : List (Nat × Nat)} {z : Nat}

/-- The sorter entry reached by the keygen call `jal x1,-2124` at `p+52` (Yukon K5b: `orderCodeK` sits at the end of
the schedule; keygen schedule cuts: RKursatV, submission b9562a43). -/
def sortSiteK (p : Word) : Word := p + 52 + signExtend21 (2095028#21)

def joinBillK (i m cap start st : Nat) (a b : Top.Child) :=
  79*(cap-start)+167*(a.2.1+b.2.1-st)+16 +
  (arrangeBill i m+56*b.2.2.length+7+28+3*(a.1.es.length+b.1.es.length)+12*cap) +
  (20+(3+73*a.2.2.length+36*cap+74*cap+5))

theorem join_priceK {pairs : List (Nat × Nat)} (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (lc : d3.capacity (2*i) = l.cap) (rc : d3.capacity (2*i+1) = r.cap)
    (ca : Completed s (2*i) L a) (cb : Completed s (2*i+1) R b)
    (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R +
      (19+joinBillK i m cap es.length st a b)))) ≤
        traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have maxm := inner_modulus il hi
  have la := ca.length
  have lb := cb.length
  have sa := ca.small
  have sb := cb.small
  have al := ca.fit
  have bl := cb.fit
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  unfold reserve at ha hb
  simp only [joinBillK,arrangeBill,sortBill,lc,rc]
  split_ifs at al bl <;> omega

def orderCodeK : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32,
  0xfb4ff0ef#32] ++ batchUsableCode ++ [0x000d8067#32]

theorem order_lengthK : orderCodeK.length = 30 := rfl

shrincs_block orderLoadK := symRun {} (orderCodeK.take 3) 0x1000#64 3

shrincs_block orderSetupK := symRun {} ((orderCodeK.drop 3).take 10) 0x1000#64 10

theorem order_loadK (hc : CodeAt im pc orderCodeK) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc (orderCodeK.take 3) := by
    simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc orderLoadK rfl link s hp (by
    simp only [Result.obligs,orderLoadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoadK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

theorem order_setupK (hc : CodeAt im pc orderCodeK) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteK pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetupK rfl (CodeAt.sub hc 3 10 (by decide)) s hp trivial
  let v := orderSetupK.res.st.toState s (orderSetupK.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := 2095028) ((CodeAt.fetch_at hc 13 0xfb4ff0ef#32 rfl v pv).trans rfl)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 2095028 = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_returnK (hc : CodeAt im pc orderCodeK) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem order_runK (hc : CodeAt im pc orderCodeK) (sa : CodeAt im (sortSiteK (pc)) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_loadK hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setupK hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort : CodeAt im (sortSiteK pc) CODE_sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_returnK hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen order subroutine sits at the end of the schedule, at `p`. -/
structure OrderAtK (im : Image) (p : Word) : Prop where
  code : CodeAt im p orderCodeK
  sort : CodeAt im (sortSiteK p) CODE_sort
  left : CodeAt im (p+120) leftBodyK

/-- The two `jal x27` calls reach `orderCodeK` at `pc+984` (Yukon K5b); the second call returns straight to
the parent block. -/
def arrangeCodeK : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x3d000def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x3c000def#32] ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

theorem arrange_lengthK : arrangeCodeK.length = 21 := rfl

shrincs_block toFirstK := symRun {} (arrangeCodeK.take 2) 0x1000#64 2

shrincs_block toSecondK := symRun {} ((arrangeCodeK.drop 3).take 3) 0x1000#64 3

shrincs_block toParentK := symRun {} ((arrangeCodeK.drop 7).take 7) 0x1000#64 7

shrincs_block limitsK := symRun {} ((arrangeCodeK.drop 14).take 4) 0x1000#64 4

theorem to_firstK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirstK rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_secondK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecondK rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecondK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecondK.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem call_orderK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im (pc+984)) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+984 := by
    rcases hp with h|h
    · exact ⟨976,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨960,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+984)
  have step : ordinaryStep s (.base (.JAL .x27 off)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,target]
  have run : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have ret : v.getReg .x27 &&& ~~~1#64 = s.pc+4 := by
    change (s.pc+4) &&& ~~~1#64 = _
    apply bv_and_not_one_of_even
    have := hc.2.1
    rcases hp with h|h
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+12)%2^64%2=0; omega
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+28)%2^64%2=0; omega
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_runK sa.code sa.sort (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+56 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  have run := symRun_reloc toParentK rfl (CodeAt.sub hc 7 7 (by decide)) s hp (by
    simp only [Result.obligs,toParentK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s
      (toParentK.res.st.toState s (toParentK.res.pc.eval s + ((pc+28)-4096#64))) :=
    SymState.regsPreserved rfl s _
  refine ⟨_,run,bv_reloc_off pc 28 4124 56 rfl,g,fun _ => rfl,
    ⟨id,?_,tbl⟩,?_,rfl,rfl,rfl,rfl⟩
  · change (s.getReg .x8 <<< 6) + s.getReg .x18 = _
    rw [id,tbl,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 0).zeroExtend 64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i+1)) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W]

theorem clear_parentK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+56)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+84 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limitsK rfl (CodeAt.sub hc 14 4 (by decide)) s hp (by
    simp only [Result.obligs,limitsK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limitsK.res.st.toState s (limitsK.res.pc.eval s + ((pc+56)-4096#64))
  have pv : v.pc = pc+72 := bv_reloc_off pc 56 4112 72 rfl
  have gv : RegsPreserved [.x6,.x7] s v := SymState.regsPreserved rfl s _
  have addr : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 = W bucket := by
    rw [base,W,bv_ofNat_add (stateAddr i) 8,← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have len : (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 = W m := by
    rw [base,← row.modulus]
    apply BitVec.eq_of_toNat_eq
    simp
  have last : v.getReg .x7 = W (bucket+8*m) := by
    change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
      ((extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 <<< 3) = _
    rw [addr,len]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have link : CodeAt im (pc+72) clearCode := CodeAt.sub hc 18 3 (by decide)
  obtain ⟨t,run,pt,_,g,zero,mem⟩ := clear_run link m hm bucket _ ba be rfl v pv addr last
  rw [BitVec.add_assoc] at pt
  exact ⟨t,setup.trans run,pt,gv.trans g (by decide) (by decide),zero,fun p out => mem p out⟩

theorem order_bothK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_firstK hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_orderK hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
  rw [pu,BitVec.add_assoc] at pv
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := left.space
  rw [Setup.top_bounds.1] at bound
  have val : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (val.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have msv : MemEqOutside (orderWrites (2*i) a.1.es.length) s v :=
    fun p out => (mv p out).trans (mu p)
  have rows : Eqr s v 0x40000 0x60000 := Eqr.of_out msv (by decide)
    (by simp [orderWrites]; omega)
  have ptr := (rows (stateAddr (2*i)+8) (by first | omega | unfold stateAddr; omega) (by first | omega | unfold stateAddr; omega))
  obtain ⟨w,second,pw,gw,mw,rw,slab,head⟩ :=
    to_secondK hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_orderK hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
  rw [pw,BitVec.add_assoc] at pt
  have eq : Eqr v t (d3.entry (2*i)) (d3.entry (2*i)+24*a.1.es.length) := by
    have e := Eqr.of_out (x := d3.entry (2*i)) (y := d3.entry (2*i)+24*a.1.es.length)
      mt (by omega) (by simp [orderWrites]; omega)
    exact fun p h1 h2 => (e p h1 h2).trans (mw _)
  have chain : LeftList v (2*i) tl a := ⟨lv.data,lv.upper,lv.chain,lv.distinct,lv.valid⟩
  have g : RegsPreserved pairRegs s v := gu.trans gv (by decide) (by decide)
  have g' : RegsPreserved pairRegs v t := gw.trans gt (by decide) (by decide)
  refine ⟨t,_,((first.trans ls).trans second).trans rs,by omega,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,chain.move eq,rt,
    (gt _ (by decide)).trans rw,(gt _ (by decide)).trans slab,
    (gt _ (by decide)).trans (head.trans lv.head)⟩
  intro p out
  refine ((mt p ?_).trans (mw p)).trans (msv p ?_)
  all_goals
    simp only [pairWrites,orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    tauto

theorem TwoLists.finishK (hc : CodeAt im pc arrangeCodeK) (hp : s.pc = pc+28)
    (h : TwoLists s i tl tr a b) (g : Bounds i m a b)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1))
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i)) :
    ∃ t, Steps im s (7+(4+3*m)) (7+(4+3*m)) t ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t ∧
      Arranged t i m tl tr a b := by
  have hi := g.high
  have hm : MEMORY_BYTES = 2^24 := rfl
  have be := g.stop
  have lo := g.above
  have last := g.last
  have sep := g.sep
  have root := Setup.top_bounds.1
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parentK hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parentK hc pu g.positive g.align (by omega)
    (row_move hi row (fun _ _ _ => mu _)) here.row
  have mem : MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t :=
    fun p out => (mt p out).trans (mu p)
  have same : Eqr s t 0 (d3.bucket 1) := Eqr.of_out mem (by omega) (by simp; omega)
  have regs : RegsPreserved pairRegs s t := gu.trans gt (by decide) (by decide)
  refine ⟨t,prep.trans run,pt,regs,mem,g,⟨(regs _ (by decide)).trans id,
    (gt _ (by decide)).trans here.row,(regs _ (by decide)).trans tbl⟩,
    row_move hi row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),
    h.right.data.congr ?_,h.right.distinct,h.right.valid,
    (gt _ (by decide)).trans slab,(gt _ (by decide)).trans scan,(gt _ (by decide)).trans side,
    (gt _ (by decide)).trans ((gu _ (by decide)).trans h.right.last),
    (gt _ (by decide)).trans (base.trans h.ptr),(gt _ (by decide)).trans (head.trans h.head),
    ?_,clear⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  · intro j hj
    have room := g.room
    rw [MachineState.getHalfword,mem]
    · exact h.right.indices j hj
    simp only [List.mem_singleton,forall_eq,W]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem arrange_runK (hc : CodeAt im pc arrangeCodeK) (sa : OrderAtK im (pc+984)) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ arrangeBill i m ∧ t.pc = pc+84 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Arranged t i m tl tr a b := by
  have g := bounds (a := a) (b := b) il hi md sep right rc
  obtain ⟨u,n,run,price,pu,gu,mu,lists⟩ :=
    order_bothK (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finishK hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

theorem Arranged.buildK (hc : CodeAt im pc batchBuildCodeK) (lb : CodeAt im (pc+1012) leftBodyK) (hp : s.pc = pc)
    (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (41*b.2.2.length+1) (56*b.2.2.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  let stored := PSt.tip (b.1.es.mapIdx (record tr))
  have len : stored.es.length = b.1.es.length := by simp [stored,PSt.es]
  have val (j : Nat) : (stored.es.getD j default).v = (b.1.es.getD j default).v := by
    change ((b.1.es.mapIdx (record tr)).getD j default).v = _
    by_cases hj : j < b.1.es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  have g := h.bounds
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hi := g.high
  have lo := g.first
  have sep := g.sep
  have bound := g.stop
  have endR := g.last
  have above := g.above
  have root := Setup.top_bounds.1
  have be : d3.bucket i+8*m ≤ MEMORY_BYTES := by omega
  have ok (j : Nat) (hj : j ∈ b.2.2.reverse) :
      j < stored.es.length ∧ (InMerkle (stored.at' j) ∨ m=1) := by
    have lt := h.valid j (List.mem_reverse.mp hj)
    refine ⟨len.symm ▸ lt,.inl ?_⟩
    change InMerkle (stored.es.getD j default).v
    rw [val]
    exact node_at wf lt
  obtain ⟨t,run,pt,gt,mem,pay,_,buckets⟩ :=
    batch_build_runK hc lb g.positive g.le g.align be g.right stored (by rw [len]; omega)
      (by rw [len]; exact g.small) (by unfold stateAddr; omega) b.2.2.reverse []
      (by simpa using h.distinct) ok (by simp) s hp 0xf52000 _ (by decide)
      (by rw [List.length_reverse]) g.room (.inr (by omega)) h.scan h.last
      (by simpa only [List.length_reverse] using h.indices) h.row h.here.row h.slab h.side h.right
      (batch_buckets_clear g.align be h.clear)
  rw [List.length_reverse] at run
  rw [len] at mem pay
  rw [List.reverse_reverse,List.append_nil] at buckets
  have same : Eqr s t 0 (d3.entry (2*i+1)) :=
    Eqr.of_out mem (by omega) (by simp; omega)
  refine ⟨t,run,pt,gt.mono (by decide),?_,g,⟨(gt _ (by decide)).trans h.here.id,
    (gt _ (by decide)).trans h.here.row,(gt _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),?_,h.valid,
    (gt _ (by decide)).trans h.slab,(gt _ (by decide)).trans h.base,
    (gt _ (by decide)).trans h.head,?_⟩
  · intro p out
    apply mem
    simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    exact ⟨out.2.2.1,out.1⟩
  · intro j hj
    obtain ⟨h0,h1,h2,_⟩ := pay j (by simpa using hj)
    simp only [EntAt,Val,h0,h1,h2]
    exact h.right j hj
  · simpa only [BatchBuckets,inResidue,val] using buckets

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): `addi x6,x0,1; beq x8,x6,root input`; `w` is unused. -/
def queueCodeK (_w : BitVec 32) :=
  arrangeCodeK ++ [0x00100313#32,0xc86404e3#32] ++ batchBuildCodeK

theorem queue_lengthK (w : BitVec 32) : (queueCodeK w).length = 41 := rfl

shrincs_block queueChoiceK := symRun {} [0x00100313#32,0xc86404e3#32] 0x1000#64 2

theorem queue_arrangeK (hc : CodeAt im pc (queueCodeK w)) : CodeAt im pc arrangeCodeK := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 21 (by change _ ≤ 41; decide)

theorem Arranged.branchK (hc : CodeAt im pc (queueCodeK w)) (hp : s.pc = pc+84)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 1 then 3212#64 + (pc+84-4096#64) else pc+92) ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+84) [0x00100313#32,0xc86404e3#32] :=
    CodeAt.sub hc 21 2 (by change _ ≤ 41; decide)
  have run := symRun_reloc queueChoiceK rfl link s hp trivial
  let t := queueChoiceK.res.st.toState s (queueChoiceK.res.pc.eval s + ((pc+84)-4096#64))
  have g : RegsPreserved [.x6] s t := SymState.regsPreserved rfl s _
  refine ⟨t,run,?_,g,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change (if s.getReg .x8 == 1#64 then 3212#64 else 4104#64) + (pc+84-4096#64) = _
  have hi := h.bounds.high
  have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
    rw [h.here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  by_cases one : i = 1
  · rw [if_pos one,if_pos (by simp [eq,one])]
  · rw [if_neg one,if_neg (by simp [eq,one])]
    exact bv_reloc_off pc 84 4104 92 rfl

/-- Yukon K5b: the queue glue's taken `beq` (at `pc+88`) lands on `target`; `w` is unused. -/
def MatchJumpK (pc target : Word) (_w : BitVec 32) :=
  (3212#64 : Word) + (pc+84-4096#64) = target

theorem Arranged.match_jumpK {target : Word} (hc : CodeAt im pc (queueCodeK w))
    (jump : MatchJumpK pc target w) (hp : s.pc = pc+84)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 2 2 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchK hc hp
  rw [if_pos rfl] at pu
  exact ⟨u,run,gu,mu,hu.root (pu.trans jump) (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interiorK (hc : CodeAt im pc (queueCodeK w)) (lb : CodeAt im (pc+1104) leftBodyK) (hp : s.pc = pc+84)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (2+(41*b.2.2.length+1)) (2+(56*b.2.2.length+1)) t ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branchK hc hp
  rw [if_neg (by omega)] at pu
  have link : CodeAt im (pc+92) batchBuildCodeK :=
    CodeAt.sub hc 23 18 (by change _ ≤ 41; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := hu.buildK link (by rw [bvK1 pc (show (92:Word)+1012 = 1104 from rfl)]; exact lb) pu wf
  rw [BitVec.add_assoc] at pt
  exact ⟨_,run.trans build,pt,gu.trans gt (by decide) (fun _ h => h),
    fun p out => (mt p out).trans (mu p),done⟩

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): `addi x6,x0,412; bgeu x8,x6,upCodeK`; `leave` is unused. -/
def childQueueCodeK (_leave root : BitVec 32) :=
  childCodeK ++ [0x19c00313#32,0x38647063#32] ++ queueCodeK root

theorem child_queue_lengthK (leave root : BitVec 32) :
    (childQueueCodeK leave root).length = 152 := rfl

shrincs_block tipReturnK := symRun {} [0x19c00313#32,0x38647063#32] 0x1000#64 2

theorem child_queue_linkK (hc : CodeAt im pc (childQueueCodeK leave w)) :
    CodeAt im pc childCodeK ∧ CodeAt im (pc+444) (queueCodeK w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 109 (by change _ ≤ 152; decide)
  · exact CodeAt.sub hc 111 41 (by change _ ≤ 152; decide)

theorem child_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+436)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+444 else pc+1336) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipReturnK rfl (CodeAt.sub hc 109 2 (by change _ ≤ 152; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 4996#64 else 4104#64) + (pc+436-4096#64) = _
  have lt : (!(s.getReg .x8).ult 412#64) = true ↔ ¬ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 436 4104 444 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 436 4996 1336 rfl

theorem join_routeK (hc : CodeAt im pc (childQueueCodeK leave w)) (hp : s.pc = pc+352)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+444 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatchK (child_queue_linkK hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_routeK hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_runK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im (pc+984)) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+3 ∧
      t.pc = pc+164 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := arr.interiorK hc (by have h := sa.left; rwa [bvK1 pc (show (984:Word)+120 = 1104 from rfl)] at h) pu il wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem Filled.queue_taggedK (hc : CodeAt im pc (childQueueCodeK leave w)) (sa : OrderAtK im (pc+444+984)) (hp : s.pc = pc+352)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+7 ∧
      t.pc = pc+608 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_routeK hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_runK (a := a) (b := b) (child_queue_linkK hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
      ((gu _ (by decide)).trans post.ctx.base) ru (left.same mu) (right.same mu)
      (child_separation il hi fit) lc rc wf
  rw [BitVec.add_assoc] at pt
  have mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t :=
    fun p out => (mt p out).trans (mu p)
  have same := done.bounds.preserved mem
  have room := parent_space il hi rows.2.2.1
  have low := done.bounds.first
  have len := post.slab.len
  refine ⟨t,_,_,go.trans run,by omega,by omega,pt,gu.trans gt (by decide) (fun _ h => h),
    mem,⟨⟨tl,tr,done⟩,post.slab.below low (by omega) same,
    h.fresh.move (fun p _ h => same p (by omega) (by omega)),room,?_⟩,done⟩
  exact (same 0x1008 (by decide) (by omega)).trans post.ctx.tree

theorem Filled.queueK (hc : CodeAt im pc (childQueueCodeK leave w)) (sa : OrderAtK im (pc+444+984)) (hp : s.pc = pc+352)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+56*b.2.2.length+7 ∧
      t.pc = pc+608 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.queue_taggedK hc sa hp il rows fit lc rc wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

theorem root_from_childrenK (hc : CodeAt im pc (queueCodeK w)) (sa : OrderAtK im (pc+984)) (hp : s.pc = pc)
    (jump : MatchJumpK pc (base+504) w) (shape : htShape 3 = .join m n l r)
    (id : s.getReg .x8 = 1) (tbl : s.getReg .x18 = 0x40000)
    (desc : d3.top.Descriptors s ys) (data : PairData sp orig s l r a.1 b.1)
    (ca : Completed s 2 A a) (cb : Completed s 3 B b) :
    ∃ t k, Steps im s k k t ∧ k ≤ arrangeBill 1 m+3 ∧
      PairData sp orig t l r a.1 b.1 ∧
      Top.RootInputAt (base+504) d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨tl,wl⟩ := ca.waiting
  obtain ⟨tr,wr⟩ := cb.waiting
  have left := wl.retag (root_data data.left (by decide))
  have right := wr.retag (root_data data.right (by decide))
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ desc.1
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := by
    have fit : a.1.es.length ≤ 2*d3.capacity 2 := ca.fit
    have eq : d3.entry 3 = d3.entry 2+48*d3.capacity 2 :=
      slab_next (i := 2) (by decide) (by decide)
    omega
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_runK (a := a) (b := b) (queue_arrangeK hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := arr.match_jumpK hc jump pu
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

def indexedCodeK (leave root : BitVec 32) := childQueueCodeK leave root ++ tablesCode

theorem indexed_lengthK (leave root : BitVec 32) : (indexedCodeK leave root).length = 191 := rfl

theorem indexed_linkK (hc : CodeAt im pc (indexedCodeK leave w)) :
    CodeAt im pc (childQueueCodeK leave w) ∧ CodeAt im (pc+608) tablesCode :=
  Survive.Fold91.split_code hc

theorem Filled.index_taggedK (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im (pc+444+984)) (hp : s.pc = pc+352)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+764 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_linkK hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_taggedK child sa hp il rows fit lc rc wf left right
  have eq := q.bounds.preserved mu
  have lo := q.bounds.first
  have cntL : countAt u (stateAddr (2*i)) = a.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact left.count
  have cntR : countAt u (stateAddr (2*i+1)) = b.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact right.count
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  obtain ⟨step,post⟩ := h.post
  obtain ⟨t,run,pt,gt,mt,done⟩ := marks.tables table pu cntL cntR bound
    (by have := left.room; omega) (by have := right.room; omega) (post.pairs.mono smallL smallR)
  rw [BitVec.add_assoc] at pt
  exact ⟨t,_,_,first.trans run,by omega,by omega,pt,
    gu.trans gt (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun p out => (mt p (fun _ h => out _ (List.mem_append_right _ h))).trans
      (mu p (fun _ h => out _ (List.mem_append_left _ h))),done,q.after_tables gt mt⟩

theorem Filled.indexK (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im (pc+444+984)) (hp : s.pc = pc+352)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+764 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.index_taggedK hc sa hp il rows fit smallL smallR room wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

def joinedCodeK (leave root : BitVec 32) := indexedCodeK leave root ++ useCodeK

theorem joined_lengthK (leave root : BitVec 32) : (joinedCodeK leave root).length = 334 := rfl

theorem joined_linkK (hc : CodeAt im pc (joinedCodeK leave w)) :
    CodeAt im pc (indexedCodeK leave w) ∧ CodeAt im (pc+764) useCodeK :=
  Survive.Fold91.split_code hc

theorem Filled.readyK (hc : CodeAt im pc (indexedCodeK leave w)) (sa : OrderAtK im (pc+444+984)) (hp : s.pc = pc+352)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+56*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+764 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_taggedK hc sa hp il rows fit smallL smallR room wr
      (left.from_batch ba post.keep.ldata) (right.from_batch bb post.keep.rdata)
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  refine ⟨t,n,c,run,le,price,pt,(gt _ (by decide)).trans (post.keep.regs _ (by decide)),mem,
    ⟨index,il,bound,by have := left.room; omega,by have := right.room; omega,loc.join.2.1,
      ?_,fun j hj => node_at wl hj⟩,queued⟩
  have frame := post.keep.inputs il hi
  have hdr : orig.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
    rows.2.2.2.2.2.2.1 (by omega)
  have := loc.1
  have := loc.2.1
  have := queued.bounds.first
  have := queued.bounds.sep
  have := queued.bounds.above
  have := Setup.top_bounds.1
  unfold W at hdr ⊢
  rw [mem,frame.row i (by change i < 824; omega) 16 (by decide) (by decide),hdr]
  · simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  · rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [arrangeWrites,pairWrites,tableArea,stateAddr,headPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem join_child_countedK {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeK leave w)) (walk : WalkK im pc) (sa : OrderAtK im (pc+444+984))
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBillK i m cap es.length st a b) fun t z _ calls =>
        calls+es.length ≤ 2*cap ∧ (∃ out, z.1 = .join out a.1 b.1 st pairs) ∧
        t.pc = pc+1336 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  obtain ⟨indexed,scan⟩ := joined_linkK hc
  have pre := child_completionK (child_queue_linkK (indexed_linkK indexed).1).1
  have more := join_from_childrenK walk pre il loc wl wr hp id cur index total left right
    ca cb queues even rows slab mi
  unfold joinBody joinBillK
  refine Amt.bind more (by omega) ?_
  rintro v F cost calls price ⟨pv,len,filled⟩
  obtain ⟨u,n,c,sort,le,fee,pu,stack,mem,d,data⟩ :=
    filled.readyK indexed sa pv il rows loc ca.fit ca.upper cb.upper room wl wr ba bb
  obtain ⟨_,post⟩ := filled.post
  obtain ⟨_,wait⟩ := filled.right
  have run := use_run_countedK scan (by have h := sa.left; rw [bvK1 pc (show (444:Word)+984 = 1428 from rfl), bvK1 pc (show (1428:Word)+120 = 1548 from rfl)] at h; rw [bvK1 pc (show (764:Word)+784 = 1548 from rfl)]; exact h) pu d ys wait.indices.1
  have bill := d.slab.len
  unfold rowsBillK at run
  unfold tableBill at fee
  refine (Amt.steps (k1 := c) (K := (20+(3+73*a.2.2.length+36*F.length+74*cap+5)))
    sort le le_rfl ?_).mono (by omega) (fun _ _ _ _ _ z => z)
  refine Amt.bind run le_rfl ?_
  rintro t ⟨out,J⟩ used hashes bound ⟨paid,pt,res⟩
  have writes := join_writes d filled.pre.length_le ca.upper cb.upper post.keep.mem mem res.mem
  have size : d3.capacity i = cap := rows.2.2.1
  obtain ⟨desc',batch⟩ := res.batch (st := st) (pairs := pairs) d data size desc ba bb cb.fit writes
  exact Amt.pure ⟨by omega,⟨out,rfl⟩,pt.trans (BitVec.add_assoc ..),res.stack.trans stack,res.here,desc',res.full,
    res.completed data.bounds.high size bill filled.pre rfl,batch,writes⟩

theorem join_childK {A B : PSt} {pairs : List (Nat × Nat)}
    (hc : CodeAt im pc (joinedCodeK leave w)) (walk : WalkK im pc) (sa : OrderAtK im (pc+444+984))
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st pairs)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st pairs)
    (desc : d3.top.Descriptors s ys) (room : Room (.join m cap l r))
    (ba : Batch s l (2*i) a.1) (bb : Batch s r (2*i+1) b.1) :
    Amt im s (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (joinBillK i m cap es.length st a b) fun t z _ _ =>
        t.pc = pc+1336 ∧ t.getReg .x2 = s.getReg .x2 ∧ Here t i ∧ d3.top.Descriptors t ys ∧
        fullCount t i = z.2.1 ∧ Completed t i (.join es A B st pairs) z ∧ Batch t (.join m cap l r) i z.1 ∧
        MemEqOutside (joinWrites i m cap es.length a b) s t := by
  exact (join_child_countedK hc walk sa il loc wl wr hp id cur index total left right ca cb queues even rows slab
    mi desc room ba bb).mono le_rfl (fun _ _ _ _ _ p => p.2.2)

/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the keygen ascent without the two `lui x18,0x40` (x18 already holds the
node table base wherever it is read) and with the default prefix counts set before the parent test (a small
parent overwrites them with the loads). Words: root test (2), parity (2), parent block (5: `srli`, the two
defaults, `addi x6,x0,206`, `bgeu`), pointers (2), loads (2), sum (4), restore (2), sibling (2), root (2). -/
def upCodeK : List (BitVec 32) :=
  [0x00300313,0x04640863,0x00147313,0x04030063,0x00145413,0x00500193,0x00500213,0x0ce00313,0x00647a63,0x00741313,0x01230333,0x01c36183,0x05c36203,0x00418ab3,0x00f70e37,0x00341313,0x01c30333,0x00033d03,0xa81ff06f,0x00140413,0xa41ff06f,0x00100413,0xc2dff06f]

/-- Yukon K5b: the order subroutine sits at the end of the schedule, after the ascent. -/
def scheduleK (root : BitVec 32) := downCode ++ joinedCodeK 0x4fc0006f root ++ upCodeK ++ orderCodeK ++ leftBodyK

def keygenTailK := scheduleK 0xaa1ff06f

theorem schedule_lengthK (root : BitVec 32) : (scheduleK root).length = 425 := rfl

theorem schedule_linkK (hc : CodeAt im pc (scheduleK w)) :
    CodeAt im pc downCode ∧ CodeAt im (pc+60) (joinedCodeK 0x4fc0006f w) ∧
    CodeAt im (pc+1396) upCodeK ∧ CodeAt im (pc+1488) orderCodeK ∧ CodeAt im (pc+1608) leftBodyK := by
  obtain ⟨zero,lb⟩ := Survive.Fold91.split_code hc
  obtain ⟨first,ord⟩ := Survive.Fold91.split_code zero
  obtain ⟨second,up⟩ := Survive.Fold91.split_code first
  obtain ⟨a,b⟩ := Survive.Fold91.split_code second
  exact ⟨a,b,up,ord,lb⟩

theorem keygen_jumpK : MatchJumpK (0x1f4c+504) (0x1c2c+504) 0xaa1ff06f := by
  unfold MatchJumpK; decide

shrincs_block upRootTestK := symRun {} (upCodeK.take 2) 4096#64 2

shrincs_block upParityK := symRun {} ((upCodeK.drop 2).take 2) 4096#64 2

shrincs_block upSiblingK := symRun {} ((upCodeK.drop 19).take 2) 4096#64 2

shrincs_block upRootK := symRun {} (upCodeK.drop 21) 4096#64 2

theorem up_testK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+84 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCodeK.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc upRootTestK rfl link s hp trivial,?_,id,rfl,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4180#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 84
  · exact bv_reloc_pc0 pc 8

theorem up_test_sideK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+76 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_testK hc hp id hi
  rw [if_neg ne] at pv
  refine ⟨_,run.trans (symRun_reloc upParityK rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,xv,sv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4164#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4164 76 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_runK (hc : CodeAt im (pc+1396) upCodeK) (hp : s.pc = pc+1396)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,_,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSiblingK rfl (CodeAt.sub hc 19 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1396 _]
    exact bv_reloc_off pc 1472 2628 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

theorem root_runK (hc : CodeAt im (pc+1396) upCodeK) (hp : s.pc = pc+1396)
    (id : s.getReg .x8 = W 3) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+504 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,xv,sv,mv⟩ := up_testK hc hp id (by decide)
  rw [if_pos rfl] at pv
  refine ⟨_,run.trans (symRun_reloc upRootK rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,rfl,xv.trans tbl,sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 1396 _]
  exact bv_reloc_off pc 1480 3120 504 rfl

shrincs_block upParentK := symRun {} ((upCodeK.drop 4).take 5) 4096#64 5

shrincs_block upPtrsK := symRun {} ((upCodeK.drop 9).take 2) 4096#64 2

shrincs_block upReadK := symRun {} ((upCodeK.drop 11).take 2) 4096#64 2

shrincs_block upSumK := symRun {} ((upCodeK.drop 13).take 4) 4096#64 4

shrincs_block upRestoreK := symRun {} ((upCodeK.drop 17).take 2) 4096#64 2

/-- Yukon K5b: `srli`, the two defaults, `addi x6,x0,206`, `bgeu`; x18 is carried through. -/
theorem parent_runK (hc : CodeAt im pc upCodeK) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = (if i < 206 then pc+36 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x3 = W 5 ∧ t.getReg .x4 = W 5 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,xv,sv,mv⟩ := up_test_sideK hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_,run.trans (symRun_reloc upParentK rfl (CodeAt.sub hc 4 5 (by decide)) v pv trivial),
    ?_,shift,xv,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4116#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4116 36 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

/-- Yukon K5b: a small parent loads both prefix counts (4 steps); a large one keeps the defaults. -/
theorem read_bothK (hc : CodeAt im pc upCodeK)
    (hp : s.pc = if i < 206 then pc+36 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : i < 206 → s.getReg .x18 = 0x40000) (d3 : s.getReg .x3 = W 5) (d4 : s.getReg .x4 = W 5)
    (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 4 ∧ t.pc = pc+52 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrsK rfl (CodeAt.sub hc 9 2 (by decide)) s hp trivial
    let v := upPtrsK.res.st.toState s (upPtrsK.res.pc.eval s + (pc+36-4096#64))
    have pv : v.pc = pc+44 := bv_reloc_off pc 36 4104 44 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id (tbl small)
    have next := symRun_reloc upReadK rfl (CodeAt.sub hc 11 2 (by decide)) v pv (by
      simp only [Result.obligs,upReadK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,le_rfl,bv_reloc_off pc 44 4104 52 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨s,0,Steps.refl _,by decide,hp,id,d3,d4,rfl,fun _ => rfl⟩

theorem ascend_runK (hc : CodeAt im (pc+1396) upCodeK) (hp : s.pc = pc+1396)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (tbl : i < 206 → s.getReg .x18 = 0x40000)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,xv,v3,v4,sv,mv⟩ := parent_runK hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_bothK hc pv iv (fun h => xv.trans (tbl h)) v3 v4 hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSumK rfl (CodeAt.sub hc 13 4 (by decide)) u pu trivial
  let z := upSumK.res.st.toState u (upSumK.res.pc.eval u + (pc+1396+52-4096#64))
  have pz : z.pc = pc+1396+68 := bv_reloc_off (pc+1396) 52 4112 68 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestoreK rfl (CodeAt.sub hc 17 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestoreK.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 9+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 1396 _]
    exact bv_reloc_off pc 1464 2692 60 rfl
  · simp only [SymState.toState_getReg,upRestoreK.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)


/-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): the tip glue's `bgeu` goes straight to the ascent. -/
theorem tip_leaveK (hc : CodeAt im pc (joinedCodeK 0x4fc0006f w))
    (hp : s.pc = pc+436) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+1336 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_routeK (indexed_linkK (joined_linkK hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  exact ⟨v,run,pv,(gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

/-- K18: a tip costs 65 steps in the keygen batch block (62 before), the block exit 3. -/
theorem tip_priceK (ev : es.length ≤ 5) : 3+(32+65*(5-es.length)+3) ≤
    traverseBill (.tip 5) (.tip es) := by
  have eq := traverse_exact (l := .tip 5) (L := .tip es) ev
  simp only [reserve,Tr.cap,Tr.hardAt,SFit.sortTree,SFit.sortNode,if_true,
    Bool.false_eq_true,if_false,tot,nodes] at eq
  omega

structure VisitedK (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+1396
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1
  /-- Yukon K5b (keygen schedule cuts: RKursatV, submission b9562a43): a join's visit ends with the node table base in x18. -/
  base : i < 412 → t.getReg .x18 = 0x40000

def VisitK (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      VisitedK pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (cap : Nat) : VisitK im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).1
    have run := tip_childK walk child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(32+65*(5-es.length)+3)) _ (tip_priceK size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leaveK code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 2 ≤ 32+65*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 2) (K := 0) leave le_rfl le_rfl (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good,fun h => absurd h (by omega)⟩,number.le⟩

theorem join_returnK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im (pc+60+444+984)) (il : 2 ≤ i)
    (loc : Located 3 (.join m cap l r) i k x) (hd : d3.top.Descriptors orig ys)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x) (room : Room (.join m cap l r))
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (pd : Pd (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top orig (.join m cap l r) i (.join es L R st pairs))
    (saved : orig.getMem (W (checkpoint i)) = W st)
    (left : Foot (2*i) L.es.length orig s) (ready : ReadyChild s (2*i) l L a)
    (wa : Wf l a.1) (right : VisitedK pc s u (2*i+1) r R b) :
    Amt im u (joinBody (htCtx 3 0 ys) m cap k x a b es st pairs)
      (19+joinBillK i m cap es.length st a b) fun t z _ calls =>
        (Wf (.join m cap l r) z.1 → VisitedK pc orig t i (.join m cap l r) (.join es L R st pairs) z) ∧
        calls+es.length ≤ 2*cap := by
  obtain ⟨_,code,upCodeK,_⟩ := schedule_linkK hc
  have hi : i < 412 := rows.2.1
  have span := span_of il (by omega)
  obtain ⟨keep,save,le,re⟩ := child_frames il hi
    (lazy_size rows.2.2.2.2.2.2.2.1 ev.2.2.2.1) (lazy_size rows.2.2.2.2.2.2.2.2 ev.2.2.2.2) left right.foot
  have cu := ready.afterRight (by omega) hi (right.foot.rows.descriptors (left.rows.descriptors hd)) right.foot
  obtain ⟨v,n,run,cost,pv,iv,idx,total,lft,rgt,sp,mv⟩ :=
    ascend_runK upCodeK right.exit right.id il hi (fun h => right.base (by omega)) (save.trans saved) cu.full
      right.ready.full
  have pre : Foot i es.length orig v :=
    ((left.up (e := 0) (by omega) (by decide)).trans
      (right.foot.up (by omega) (by decide))).trans (Foot.same sp mv)
  have desc := pre.rows.descriptors hd
  have input := parent_input il rows ev wf rest desc (keep.trans fun _ _ _ => mv _)
    (eqr_chain le (fun _ _ _ => mv _)) (eqr_chain re (fun _ _ _ => mv _))
  have ca := cu.move (span_of (by omega) (by omega)) desc (intact_same mv)
  have cb := right.ready.move (span_of (by omega) (by omega)) desc (intact_same mv)
  apply Amt.steps run cost cost
  refine (join_child_countedK code walk sa il loc wa right.wf pv iv input.cursor idx total lft rgt ca.done cb.done
    input.children ⟨ev.2.1,ev.2.2.1⟩ (pre.rows.rows rows) input.slab pd.1 desc room ca.batch cb.batch).mono le_rfl ?_
  rintro t z _ _ _ ⟨paid,⟨out,eq⟩,pt,stack,here,_,full,done,batch,mem⟩
  have foot := Foot.join span hi ev.1 rows.2.2.1 rows.2.2.2.1 ca.done.fit cb.done.fit stack mem
  refine ⟨fun good => ⟨pt.trans (BitVec.add_assoc ..),here.id,pre.trans foot,
    ⟨?_,done,?_,batch⟩,good,fun _ => here.base⟩,paid⟩
  · rw [prefixCount,if_pos hi]; exact full
  · have size : z.1.es.length ≤ slots i := done.fit
    rw [eq] at size ⊢
    exact ⟨size,ca.sized,cb.sized⟩

theorem join_visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im (pc+60+444+984)) (vl : VisitK im pc l) (vr : VisitK im pc r) :
    VisitK im pc (.join m cap l r) := by
  intro s ys S i k x hp id il loc hd rows room ev wf pd rest
  cases S with
  | tip => exact ev.elim
  | join es L R st pairs =>
    have hi : i < 412 := rows.2.1
    have span := span_of il (by omega)
    have even : L.es.length = (st+1)/2 ∧ R.es.length = st/2 := ⟨ev.2.1,ev.2.2.1⟩
    obtain ⟨down,_,upCodeK,_⟩ := schedule_linkK hc
    obtain ⟨v,start,pv,iv,stack,saved,mem⟩ := descend_run (st := st) down hp id hi (by
      rw [restored_count rest.2.2.2.2.1,restored_count rest.2.2.2.2.2]; omega)
    have f := Foot.store span (lazy_size rows ev) stack mem
    have desc := f.rows.descriptors hd
    have rs := f.rows.rows rows
    have data := (descend_intact span mem).restore il rows rest ev wf
    have rl := rs.2.2.2.2.2.2.2.1
    have rr := rs.2.2.2.2.2.2.2.2
    have price := join_room ev
    suffices h : Amt im s (batchP (htCtx 3 0 ys) (.join m cap l r) k x (.join es L R st pairs))
        (traverseBill (.join m cap l r) (.join es L R st pairs)) (fun t z _ calls =>
          (Wf (.join m cap l r) z.1 → VisitedK pc s t i (.join m cap l r) (.join es L R st pairs) z) ∧
          calls + tot (.join es L R st pairs) ≤ (Tr.join m cap l r).hardAt) by
      exact (Wk.Amt.inv h (batch_wf _ (fun _ _ _ => rfl) _ k x _ wf)).mono le_rfl
        (fun _ _ _ _ _ p => ⟨p.1.1 p.2.1,p.1.2⟩)
    rw [batchP_join]
    let bill := traverseBill (.join m cap l r) (.join es L R st pairs)
    apply Amt.mono (K := 14+(bill-14)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps start le_rfl le_rfl
    refine Amt.bind (vl pv iv (by omega) loc.join.2.2.1 desc rl room.2.1 ev.2.2.2.1 wf.2.2.1
      pd.2.1 data.2.2.2.2.1) (by unfold bill; omega) ?_
    rintro t a ka na ka' ⟨left,paid⟩
    obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK upCodeK left.exit left.id hi
    have fl := left.foot.trans (Foot.same su mu)
    have du := fl.rows.descriptors desc
    have ra := left.ready.move (span_of (by omega) (by omega)) du (intact_same mu)
    have safe := fl.other (k := 2*i+1) (fun _ p q => Sub.neZ (by omega) p q)
    have init := safe.restore (by omega) rr data.2.2.2.2.2 ev.2.2.2.2 wf.2.2.2
    apply Amt.mono (K := 6+(bill-14-ka-6)) _ (by unfold bill; omega) (fun _ _ _ _ _ p => p)
    apply Amt.steps go le_rfl le_rfl
    refine Amt.bind (vr pu iu (by omega) loc.join.2.2.2 du (fl.rows.rows rr) room.2.2
      ev.2.2.2.2 wf.2.2.2 pd.2.2 init) (by unfold bill; omega) ?_
    rintro y b kb nb kb' ⟨right,paid'⟩
    have ca := ra.afterRight (by omega) hi (right.foot.rows.descriptors du) right.foot
    have total := join_priceK il hi rows.2.2.2.1 rl.cap rr.cap ca.done right.ready.done ev
    refine (join_returnK hc walk sa il loc desc rs room ev wf pd data saved fl ra left.wf right).mono
      (by unfold bill; omega) ?_
    rintro z c _ _ _ ⟨endAt,count⟩
    refine ⟨fun good => ?_,by simp only [tot,Tr.hardAt]; omega⟩
    have finish := endAt good
    exact { finish with foot := f.trans finish.foot }

theorem visitK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sa : OrderAtK im (pc+60+444+984)) (l : Tr) : VisitK im pc l := by
  induction l with
  | tip cap => exact tip_visitK hc walk cap
  | join _ _ _ _ vl vr => exact join_visitK hc walk sa vl vr

theorem schedule_runsK (hc : CodeAt im pc (scheduleK w)) (walk : WalkK im (pc+60)) (sort : CodeAt im (sortSiteK (pc+1488)) CODE_sort)
    (jump : MatchJumpK (pc+504) (base+504) w) :
    Runs im base pc sp := by
  intro s ys m n l r L R shape hp stack hd el er wl wr pl pr dl dr
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ hd.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  obtain ⟨lcost,rcost⟩ := root_price shape el er rl.cap rr.cap
  obtain ⟨down,code,upCodeK,order,lb⟩ := schedule_linkK hc
  have sa : OrderAtK im (pc+60+444+984) :=
    ⟨by rw [BitVec.add_assoc,BitVec.add_assoc]; exact order,by rw [BitVec.add_assoc,BitVec.add_assoc]; exact sort,
      by rw [bvK1 pc (show (60:Word)+444 = 504 from rfl),bvK1 pc (show (504:Word)+984 = 1488 from rfl),
        bvK1 pc (show (1488:Word)+120 = 1608 from rfl)]; exact lb⟩
  refine ⟨0xf52000,fun t a => VisitedK pc s t 2 l L a,?_,?_⟩
  · obtain ⟨v,start,pv,iv,sv,mv⟩ := schedule_start down hp
    have f : Foot 2 L.es.length s v := Foot.same sv mv
    apply Amt.mono _ lcost (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    refine (visitK hc walk sa l pv iv (by decide) loc.join.2.2.1 (f.rows.descriptors hd) (f.rows.rows rl)
      lc el wl pl ((intact_same mv).restore (by decide) rl dl el wl)).mono le_rfl ?_
    rintro t a _ _ _ ⟨left,paid⟩
    exact ⟨{left with foot := f.trans left.foot},paid⟩
  intro t a left _ _ _
  obtain ⟨u,go,pu,iu,su,mu⟩ := sibling_runK (i := 1) upCodeK left.exit left.id (by decide)
  have f := left.foot.trans (Foot.same su mu)
  have du := f.rows.descriptors hd
  have ra := left.ready.move (span_of (by decide) (by decide)) du (intact_same mu)
  have safe := f.other (k := 3) (fun _ p q => Sub.neZ (i := 1) (by decide) p q)
  have init := safe.restore (by decide) rr dr er wr
  have h := visitK hc walk sa r pu iu (by decide) loc.join.2.2.2 du (f.rows.rows rr) rc er wr pr init
  apply Amt.mono _ rcost (fun _ _ _ _ _ p => p)
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind h (Nat.le_add_right ..) ?_
  rintro y b kb nb kb' ⟨right,paid⟩
  obtain ⟨v,ret,pv,iv,tbl,sv,mv⟩ := root_runK upCodeK right.exit right.id (right.base (by decide))
  have g := right.foot.trans (Foot.same sv mv)
  have dv := g.rows.descriptors du
  have ca := ReadyChild.afterRight (i := 1) ra (by decide) (by decide) dv g
  have cb := right.ready.move (span_of (by decide) (by decide)) dv (intact_same mv)
  have data : PairData sp s v l r a.1 b.1 := by
    refine ⟨g.stack.trans (f.stack.trans stack),fun p out => (g.out p out).trans (f.out p out),
      ca.batch,cb.batch,?_⟩
    have fit : b.1.es.length ≤ slots 3 := cb.done.fit
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 fit) _)
      (slot_before (by decide : 2 ≤ 3) (by decide : 3 < 4) (by decide))
  have queue := (child_queue_linkK (indexed_linkK (joined_linkK code).1).1).2
  rw [BitVec.add_assoc] at queue
  obtain ⟨z,k,run,price,res,input⟩ := root_from_childrenK queue (by rw [← BitVec.add_assoc]; exact sa) pv jump shape iv tbl dv data ca.done cb.done
  refine (Amt.steps (k1 := 4) (K := arrangeBill 1 m+3) ret le_rfl le_rfl ?_).mono
    (by omega) (fun _ _ _ _ _ p => p)
  exact Amt.steps (K := 0) run price price (Amt.pure ⟨res,input,paid⟩)

end KeygenSchedule

end Sr.TopE.Select.Fallback

namespace Survive.Keygen
open Sr.TopE
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable (tail : List (BitVec 32))

def linked := Select.code 0xd31ff06f tail

theorem linked_size : (program (linked tail)).byteSize = 5058 + 4*tail.length := by
  rw [program_size,linked,Select.code_length]
  omega

theorem linked_fits : (program (linked tail)).byteSize < MAX_PROGRAM_BYTES ↔ tail.length < 260880 := by
  rw [program_fits,linked,Select.code_length]
  omega

theorem linked_at (fit : tail.length < 260880) :
    Select.Installed (program (linked tail)) 0x1c2c 0x1a2c ∧
    CodeAt (program (linked tail)) 0x1f4c tail := by
  have link := result_link (linked tail) (by rw [linked,Select.code_length,MAX_PROGRAM_BYTES]; omega)
  exact Select.install link.2.2 ⟨BitVec.ofInt 21 (-720),rfl,rfl⟩

def Children := Select.Children (program (linked tail)) 0x1c2c
  (BitVec.ofNat 64 0xfed310)

theorem children_of_runs
    (runs : Select.Runs (program (linked tail)) 0x1c2c 0x1f4c
      (BitVec.ofNat 64 0xfed310)) : Children tail :=
  Select.direct_children (base := 0x1c2c) runs

theorem driver_of_children (fit : tail.length < 260880) (children : Children tail) :
    Driver (linked tail) := by
  intro u ys m n l r shape sp
  have c := Select.continuation (fill := 0x17e0) (ys := ys) (linked_at tail fit).1 (by decide) children shape sp
  constructor
  · intro v w a h p q entered ready route eq ok
    obtain ⟨t,j,k,run,price,pick,_⟩ := c.accept v w a h p q entered ready route eq ok
    exact ⟨t,j,k,run,price,by rw [sp]; exact pick⟩
  · intro v w a h entered ready route why
    exact (c.batch v w a h entered ready route why).mono le_rfl
      (fun _ _ _ _ _ res => ⟨by rw [sp]; exact res.1.1,res.2⟩)

theorem keygen_ok_of_children (imgs : Program → Image)
    (code : imgs .keygen = program (linked tail)) (fit : tail.length < 260880)
    (linked_len : (linked tail).length = 625) (children : Children tail)
    (walk : Sr.Packed.WalkW (program (linked tail)) 0x17e0 0x198c 2) : Top.ProgOkP layout69 imgs .keygen :=
  progOk_of_driver (linked tail) imgs code (by rw [linked,Select.code_length,MAX_PROGRAM_BYTES]; omega)
    linked_len (driver_of_children tail fit children) walk

def continuation := linked Select.Fallback.keygenTailK

theorem tail_fit : Select.Fallback.keygenTailK.length < 260880 := by
  rw [Select.Fallback.keygenTailK,Select.Fallback.schedule_lengthK]
  decide

theorem continuation_fit : continuation.length < 261059 := by
  rw [continuation,linked,Select.code_length,Select.Fallback.keygenTailK,
    Select.Fallback.schedule_lengthK]
  decide

theorem continuation_words : continuation.length = 625 := by
  rw [continuation,linked,Select.code_length,Select.Fallback.keygenTailK,
    Select.Fallback.schedule_lengthK]

theorem continuation_size : (program continuation).byteSize = 6758 := by
  rw [continuation,linked_size,Select.Fallback.keygenTailK,Select.Fallback.schedule_lengthK]

theorem continuation_at : CodeAt (program continuation) 0x1f4c Select.Fallback.keygenTailK :=
  (linked_at _ tail_fit).2

/-- Yukon K18 wiring: the stub at 0x1ff4 (the block's words 27-29, tail words 42-44). -/
theorem continuation_stub : CodeAt (program continuation) 0x1ff4 kgStub :=
  kg_code_at (CodeAt.sub continuation_at 42 3
    (by rw [Select.Fallback.keygenTailK,Select.Fallback.schedule_lengthK]; decide)) (by decide)

theorem continuation_link : SearchLink (ending continuation) (packedImage (ending continuation)) :=
  search_link _ (by rw [ending_length]; have := continuation_fit; unfold MAX_PROGRAM_BYTES; omega)

/-- Yukon K18 wiring: the keygen walk (KL1's `walk_k`: lhu pop, save through the stub, x1 = 0x198c). -/
theorem continuation_walk : Sr.Packed.WalkW (program continuation) 0x17e0 0x198c 2 :=
  Select.walk_k continuation_link.walk continuation_stub

theorem continuation_driver_of_runs
    (runs : Select.Runs (program continuation) 0x1c2c 0x1f4c
      (BitVec.ofNat 64 0xfed310)) : Driver continuation :=
  driver_of_children _ tail_fit (children_of_runs _ runs)

theorem continuation_runs : Select.Runs (program continuation) 0x1c2c 0x1f4c
    (BitVec.ofNat 64 0xfed310) :=
  Select.Fallback.schedule_runsK continuation_at (Select.Fallback.walkK_of continuation_link.walk)
    (by have sort := (linked_at _ tail_fit).1.sort; exact sort) Select.Fallback.keygen_jumpK

theorem continuation_driver : Driver continuation :=
  continuation_driver_of_runs continuation_runs

theorem continuation_room : 321+continuation.length ≤ MAX_PROGRAM_BYTES := by
  have := continuation_fit
  unfold MAX_PROGRAM_BYTES
  omega

theorem continuation_exits : Exits (ending continuation) 0x1a2c :=
  continuation_driver.exits continuation_room continuation_walk

def images69 (sg : Image) : Program → Image
  | .keygen => program continuation
  | .sign => sg
  | .verify => Survive.verifyImage

theorem installed (sg : Image) : images69 sg .keygen = program continuation := rfl

theorem keygen_byteSize (sg : Image) : (images69 sg .keygen).byteSize = 6758 :=
  continuation_size

theorem keygen_extent :
    (program continuation).code.length = 1597 ∧
    (program continuation).data.length = 370 ∧
    dataBase (program continuation) = 0xfffe80 := by
  have layout := kg_boot_data (searchBody (ending continuation))
    (Sr.Packed.Setup.book 3) Sr.Packed.Setup.top_bounds.2.2.2
  have data : (program continuation).data.length = 370 := layout.1
  refine ⟨?_,data,layout.2.1⟩
  have size := continuation_size
  rw [Image.byteSize,data] at size
  exact (show ∀ n : Nat, 4*n + 370 = 6758 → n = 1597 by intro n; omega) _ size

theorem keygen_valid : (program continuation).Valid Red.Sizes69 layout69 := by
  refine ⟨continuation_size.trans_lt (by decide), ?_⟩
  unfold LayoutValid
  rw [keygen_extent.2.2]
  decide

theorem keygen_cycles (sg : Image) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h ((Top.sub69 layout69 (images69 sg)).run .keygen sk)).cycles ≤
      279786075 := by
  refine le_trans (eval_run_cycles (Top.sub69 layout69 (images69 sg)) .keygen sk h).le ?_
  exact ((program_sim_bounded continuation (images69 sg) sk (installed sg)
    continuation_room continuation_words continuation_exits).eval h).2.2.2

theorem keygen_ok (sg : Image) : Top.ProgOkP layout69 (images69 sg) .keygen :=
  progOk_of_driver continuation _ (installed sg) continuation_room continuation_words continuation_driver
    continuation_walk

end Survive.Keygen

namespace Sr.TopE
open Survive.Keygen

theorem ms_spec_keygen {sub : Submission} {sk : SecretKey} {t : MachineState}
    {ys : List (List Node)} (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = program continuation)
    (hp : t.pc = 0x1988) (sp : t.getReg .x2 = BitVec.ofNat 64 0xfed310)
    (bookAt : Survive.DataAt (Sr.Packed.Setup.book 3) 0xfff690 t) (rows : Ends t ys) :
    SimRun (program continuation) t (searchP (htCtx 3 0 ys) (htShape 3) (htHeight 3))
      (4+SFit.lists 3) fun v z c => Picked 0x1a2c (t.getReg .x2) v z ∧
        (∀ p, z = some p → FitPair (htShape 3) p) ∧ c.blocks ≤ 111744 ∧ c.cycles ≤ 4+SFit.lists 3 :=
  search_of_exits (ending continuation) hk code
    (search_link _ (by rw [ending_length]; have := continuation_room; omega))
    continuation_exits hp sp bookAt rows

end Sr.TopE
end ShrincsGolfCandidate.S2769.Machine
