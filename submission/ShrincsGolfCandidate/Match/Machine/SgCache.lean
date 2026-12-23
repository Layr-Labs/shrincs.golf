-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `Release.code` calls shared `memcpySub` @ `0x1410` (`moveCallCode`), `saved`/`release_run` +3 steps, `preCycles` 13,592,238.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours)
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): the signer size constant follows the smaller data segment
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 160 bytes shorter (`size`); the start-up bound grows by 2216 (`preCycles`).
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): the stored segment is 560 bytes shorter (`size`); the start-up bound grows by the books generator's 7012 (`preCycles`).
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): the image size constant (-288 B).
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): signer image 6,259 words (27,756 bytes; R1's start-up words no longer appended); idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): `Release.inputs` keeps the route table too.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `size`: 13,172 + 4 * words (the signer image is 400 bytes smaller than PR 1016's). This file is the PR 1017 version, unchanged.
-- Modified 2026-12-17 (Yukon, gen in holes on PR 1008): `size`: the signer image is 400 bytes smaller (13,172 + 4 * words).
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the signer image is 1,584 bytes smaller than PR 1006's and its proved start-up 38,359 cycles shorter (fold tables from RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a)).
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the signer image is 1,072 bytes smaller and its proved start-up 29,354 cycles shorter (PR 996 rank generator, level-l data).
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Include the compressed fold table in the image size.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Restore compressed rank tables before entering the unchanged readers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
-- Modified 2026-12-16 (Yukon, packed data): the unpacking stage adds 81,414 cycles to the signer's startup bound.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Machine.SparseAt

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

structure SparseCacheAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  range : ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read (t3.cache.getD lf []) c k)
  nodes : ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7,
    NodeAt s (BitVec.ofNat 64 (SparseAt.addr lf c k)) (Sparse.read (t3.cache.getD lf []) c k)

theorem SparseCacheAt.frame {s t : MachineState} {t3 : Scheme.Top} (h : SparseCacheAt s t3)
    (hm : ∀ a : Word, 0xde0000 ≤ a.toNat ∧ a.toNat < 0xfcfb00 → t.getMem a = s.getMem a) :
    SparseCacheAt t t3 := by
  refine ⟨h.range, fun lf hl c hc k hk => ?_⟩
  have hi := (SparseAt.bounds hl hc hk).2.2.1
  have lo : 0xde0000 ≤ SparseAt.addr lf c k := by unfold SparseAt.addr; omega
  obtain ⟨x, y, z⟩ := h.nodes lf hl c hc k hk
  refine ⟨(hm _ ?_).trans x, (hm _ ?_).trans y, (hm _ ?_).trans z⟩
  all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

def SparseTreeSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word), s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = (-1) → s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun signImage s (Sparse.treeM searchP seed) (trCyc 3 + msCyc 3 + trBl 3) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (0x70000, 0x87400), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c (trCyc 3 + msCyc 3) (trBl 3) ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨p, r.2⟩)

namespace Retry

def base (i : Nat) : Nat := SFit.retry i
def heap (l i : Nat) : Nat := base i + (if l = 0 then 0 else if l = 1 then 0x8000 else 0x18000)
def recordAt (l i : Nat) : Nat := base i + 0x20000 + 256 * l

theorem record_room {i : Nat} (hi : i ≤ REJ_CAP) :
    0xb80000 ≤ heap 0 i ∧ heap 0 i + 64 * tip0 0 ≤ heap 1 i ∧
    heap 1 i + 64 * tip0 1 ≤ heap 2 i ∧ heap 2 i + 64 * tip0 2 ≤ recordAt 0 i ∧
    (∀ l < 3, recordAt l i + 8 * (1 + htL (l + 1)) ≤ recordAt (l + 1) i) ∧
    recordAt 3 i ≤ base (i + 1) ∧ base (i + 1) ≤ 0xeda000 := by
  have words : ∀ l < 3, 8 * (1 + htL (l + 1)) ≤ 256 := by decide
  unfold heap recordAt base SFit.retry
  simp only [tip0, htN, ite_true, ite_false, Nat.reduceLT, Nat.reduceEqDiff] at *
  unfold REJ_CAP at hi
  refine ⟨by omega, by omega, by omega, by omega, fun l hl => ?_, by omega, by omega⟩
  have := words l hl
  omega

theorem separate {i j : Nat} (h : i < j) : base (i + 1) ≤ base j := by unfold base SFit.retry; omega

def wins (l : Nat) : List ((Nat × Nat) × Selected) → List (Nat × Selected)
  | [] => []
  | ((k, tree), w) :: xs => if l = k then (tree, w) :: wins l xs else wins l xs

theorem lookup (l tree : Nat) : ∀ xs, (wins l xs).lookup tree = xs.lookup (l, tree)
  | [] => rfl
  | ((k, tr), w) :: xs => by
    by_cases h : l = k
    · subst k
      by_cases ht : tree = tr
      · subst tr; simp [wins]
      · simp [wins, List.lookup, beq_eq_false_iff_ne.mpr ht, beq_eq_false_iff_ne.mpr (show (l,tree) ≠ (l,tr) by simp [ht]), lookup l tree xs]
    · simp [wins, h, beq_eq_false_iff_ne.mpr (show (l,tree) ≠ (k,tr) by simp [h]), List.lookup, lookup l tree xs]

def cell (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

structure WinAt (s : MachineState) (l i tree : Nat) (w : Selected) : Prop where
  bound : tree < 2 ^ 64
  key : cell s (recordAt l i) = BitVec.ofNat 64 tree
  pair : PairAt s (BitVec.ofNat 64 (heap l i)) (htShape l) w.pair
  size : w.word.length = htL (l + 1)
  digit : ∀ c < htL (l + 1), w.word.getD c 0 < htW (l + 1) ∧
    cell s (recordAt l i + 8 * (1 + c)) = BitVec.ofNat 64 (w.word.getD c 0)

def WinList (s : MachineState) (l : Nat) : List (Nat × Selected) → Prop
  | [] => True
  | (key, w) :: xs => WinAt s l xs.length key w ∧ WinList s l xs

def BadList (s : MachineState) (a : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < 2 ^ 64 ∧ cell s (a + 8 * xs.length) = BitVec.ofNat 64 x ∧ BadList s a xs

def bit (s : MachineState) (a i : Nat) : Bool := (cell s (a + 8 * (i / 64))).getLsbD (i % 64)

structure PrefixAt (s : MachineState) (n : Nat) (c : PrefixCache) : Prop where
  count : n ≤ REJ_CAP + 1
  b3 : ∀ i < 512, bit s 0x10000 i = c.bad3.contains i
  b2 : ∀ i < 2 ^ 18, bit s 0x10040 i = c.bad2.contains (i / 512, i % 512)
  b1 : c.bad1.length ≤ n ∧ cell s 0x18058 = BitVec.ofNat 64 c.bad1.length ∧ BadList s 0x18100 c.bad1
  b0 : c.bad0.length ≤ n ∧ cell s 0x18060 = BitVec.ofNat 64 c.bad0.length ∧ BadList s 0x18200 c.bad0
  win : ∀ l < 3, (wins l c.wins).length ≤ n ∧
    cell s (0x18040 + 8 * l) = BitVec.ofNat 64 (wins l c.wins).length ∧ WinList s l (wins l c.wins)

theorem lower_room :
    0x18100 + 8 * (REJ_CAP + 1) ≤ 0x18200 ∧ 0x18200 + 8 * (REJ_CAP + 1) ≤ 0x19000 ∧
    0x10040 + 8 * (2 ^ 18 / 64) = 0x18040 ∧ 0x18040 + 5*8 ≤ 0x18100 ∧ 0x19000 + 412*8 ≤ 0x20000 := by decide

theorem PrefixAt.banned {s : MachineState} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c) (p : HTPos) :
    (bit s 0x10000 p.lf3.val || bit s 0x10040 (512 * p.lf3.val + p.lf2.val)) = c.banned p := by
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  rw [hc.b3 _ (by omega), hc.b2 _ (by omega), show (512 * p.lf3.val + p.lf2.val) / 512 = p.lf3.val by omega,
    show (512 * p.lf3.val + p.lf2.val) % 512 = p.lf2.val by omega]
  rfl

theorem PrefixAt.empty {s : MachineState} (h3 : ∀ i < 512, bit s 0x10000 i = false)
    (h2 : ∀ i < 2 ^ 18, bit s 0x10040 i = false)
    (hz : ∀ i < 5, cell s (0x18040 + 8 * i) = 0#64) : PrefixAt s 0 {} :=
  ⟨Nat.zero_le _, h3, h2, ⟨le_rfl, hz 3 (by decide), trivial⟩, ⟨le_rfl, hz 4 (by decide), trivial⟩,
    fun l hl => ⟨le_rfl, hz l (by omega), trivial⟩⟩

def scan (s : MachineState) (addr : Nat → Nat) (key : Word) : Nat → Option Nat
  | 0 => none
  | i + 1 => if cell s (addr i) = key then some i else scan s addr key i

private theorem eq_key {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro e
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using congrArg BitVec.toNat e
  · intro e; rw [e]

def Found (s : MachineState) (l tree : Nat) : Option Nat → Option Selected → Prop
  | none, none => True
  | some i, some w => WinAt s l i tree w
  | _, _ => False

theorem win_scan {s : MachineState} {l tree : Nat} (ht : tree < 2 ^ 64) :
    ∀ xs, WinList s l xs → Found s l tree
      (scan s (recordAt l) (BitVec.ofNat 64 tree) xs.length) (xs.lookup tree)
  | [], _ => trivial
  | (key, w) :: xs, hw => by
    obtain ⟨entry, rest⟩ := hw
    rw [List.length_cons, scan, entry.key]
    simp only [eq_key entry.bound ht]
    by_cases h : key = tree
    · subst key
      simpa [List.lookup, Found] using entry
    · rw [if_neg h, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm h)]
      exact win_scan ht xs rest

theorem PrefixAt.lookup {s : MachineState} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c)
    {l tree : Nat} (hl : l < 3) (ht : tree < 2 ^ 64) :
    Found s l tree (scan s (recordAt l) (BitVec.ofNat 64 tree) (cell s (0x18040 + 8 * l)).toNat)
      (c.wins.lookup (l, tree)) := by
  obtain ⟨bound, len, data⟩ := hc.win l hl
  have hn := hc.count
  unfold REJ_CAP at hn
  rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Retry.lookup]
  exact win_scan ht _ data

theorem bad_scan {s : MachineState} {a key : Nat} (ht : key < 2 ^ 64) :
    ∀ xs, BadList s a xs → (scan s (fun i => a + 8 * i) (BitVec.ofNat 64 key) xs.length).isSome =
      xs.contains key
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨bound, stored, rest⟩ := h
    rw [List.length_cons, scan, stored]
    simp only [eq_key bound ht]
    by_cases he : x = key
    · subst x; simp
    · simpa [he, Ne.symm he, List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm he)] using
        bad_scan ht xs rest

def lowerHit (s : MachineState) (countAddr start key : Nat) : Bool :=
  (scan s (fun i => start + 8 * i) (BitVec.ofNat 64 key) (cell s countAddr).toNat).isSome

theorem PrefixAt.failed {s : MachineState} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c)
    (p : HTPos) :
    (lowerHit s 0x18058 0x18100 (htTree 0 p.nat) || lowerHit s 0x18060 0x18200 p.nat) =
      c.failed p := by
  have hp : p.nat < 2 ^ 64 := by
    have h0 : p.lf0.val < 512 := p.lf0.isLt
    have h1 : p.lf1.val < 992 := p.lf1.isLt
    have h2 : p.lf2.val < 512 := p.lf2.isLt
    have h3 : p.lf3.val < 412 := p.lf3.isLt
    unfold HTPos.nat
    omega
  have ht : htTree 0 p.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hp
  have h0 := hc.b0.1
  have h1 := hc.b1.1
  have hn := hc.count
  unfold REJ_CAP at hn
  unfold lowerHit PrefixCache.failed
  rw [hc.b1.2.1, hc.b0.2.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    bad_scan ht _ hc.b1.2.2, bad_scan hp _ hc.b0.2.2]

end Retry

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Release
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w)
open Retry (cell PrefixAt)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {im : Image} {pc : Word} {s t : MachineState} {a b n : Nat}

def moveCode : List (BitVec 32) :=
  [0x00053283#32,0x0055b023#32,0x00850513#32,0x00858593#32,0xfec518e3#32]
shrincs_block moveBlock := symRun {} moveCode 0x1000#64 5
abbrev cl := [Reg.x5,.x10,.x11]

theorem turn (hc : CodeAt im pc moveCode) (hp : s.pc = pc)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    {d : Nat} (z : s.getReg .x12 = w d) (aa : a%8 = 0) (ba : b%8 = 0)
    (len : a+8 ≤ d) (lo : d ≤ MEMORY_BYTES) (hi : b+8 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if a+8 = d then pc+20 else pc) ∧
      t.getReg .x10 = w (a+8) ∧ t.getReg .x11 = w (b+8) ∧ cell t b = cell s a ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8)] s t := by
  have bound : MEMORY_BYTES = 2^24 := rfl
  have e : s.getReg .x10 + 8#64 = w (a+8) := by rw [x]; exact bv_ofNat_add _ 8
  have f : s.getReg .x11 + 8#64 = w (b+8) := by rw [y]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_reloc moveBlock rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,moveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y,
      BitVec.add_zero]
    constructor <;> apply accessValid_of_nat <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · have eq : w (a+8) = w d ↔ a+8 = d := by
      rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    simp only [SymState.toState_pc,moveBlock.res,E.eval,BinOp.eval,CmpOp.eval,e,z,bne_iff_ne,ne_eq,eq]
    by_cases h : a+8 = d
    · rw [if_neg (by simp [h]),if_pos h]; exact bv_reloc_pc0 pc 20
    · rw [if_pos h,if_neg h]; simp
  · simp [cell,SymState.toState_getMem,moveBlock.res,memEval,Addr.eval,E.eval,x,y,w]
  · intro p out
    rw [SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [moveBlock.res,List.mem_singleton] at he
    subst kv
    simp only [Addr.eval,E.eval,y,BitVec.add_zero]
    rintro rfl
    simp only [List.forall_mem_singleton,w,bv_ofNat_toNat_of_lt (by omega : b < 2^64)] at out
    omega

def Copied (s t : MachineState) (a b n : Nat) : Prop :=
  ∀ k < n, cell t (b+8*k) = cell s (a+8*k)

theorem move_run (hc : CodeAt im pc moveCode) (hp : s.pc = pc) (len : 0 < n)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    (z : s.getReg .x12 = w (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (sep : a+8*n ≤ b ∨ b+8*n ≤ a) (lo : a+8*n ≤ MEMORY_BYTES) (hi : b+8*n ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8*n)] s t ∧ Copied s t a b n := by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩ := turn hc hp x y z aa ba (by omega) lo (by omega)
    by_cases h : n = 0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩ := ih pos (by omega) src dst
      (by rw [reg _ (by decide),z]; congr 1; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(n+1) = 5+5*n by omega]
    refine ⟨_,su.trans uv,pv,reg.trans rv (by decide) (by decide),?_,?_⟩
    · intro p out
      simp only [List.forall_mem_singleton] at out
      rw [mv p (by simp; omega),mem p (by simp; omega)]
    · unfold MEMORY_BYTES at hi lo
      rintro (_|k) hk
      · exact (mv (w b) (by simp only [List.forall_mem_singleton,w,bv_ofNat_toNat_of_lt (by omega : b < 2^64)]; omega)).trans get
      · rw [show b + 8*(k+1) = b+8+8*k by omega,show a + 8*(k+1) = a+8+8*k by omega,cp k (by omega)]
        apply mem
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp; omega

def depth : Tr → Nat
  | .tip _ => 0
  | .join _ _ l r => max (depth l) (depth r) + 1

theorem depth_shape {l : Nat} (hl : l < 4) (m d i : Nat) :
    depth (shape l (htDeep l) m d i) ≤ m := by
  induction m generalizing d i with
  | zero => rw [shape,if_neg (by omega)]; exact le_rfl
  | succ m ih =>
    rw [shape]
    split
    · exact Nat.zero_le _
    · change max (depth _) (depth _) + 1 ≤ _
      exact Nat.succ_le_succ (max_le (ih _ _) (ih _ _))

theorem depth_ht {l : Nat} (hl : l < 4) : depth (htShape l) ≤ htHeight l :=
  depth_shape hl _ _ _

variable {l : Nat}
theorem relocate {N : Nat} (cp : Copied s t a b (8*N)) :
    ∀ (v : VT) (tr : Tr) (i m : Nat), depth tr ≤ m → Fit tr v →
      (i+1)*2^m ≤ 2*N → VTAt s (w a) v i → VTAt t (w b) v i := by
  have move : ∀ i, i+1 ≤ 2*N → ∀ j < 4,
      cell t (b+(32*i+8*j)) = cell s (a+(32*i+8*j)) := by
    intro i hi j hj
    rw [show 32*i+8*j = 8*(4*i+j) by omega]
    exact cp _ (by omega)
  have node : ∀ i, i+1 ≤ 2*N → ∀ x, NodeAt s (w a+w (32*i)) x → NodeAt t (w b+w (32*i)) x := by
    intro i hi x h
    simp only [NodeAt,w,bv_ofNat_add,Nat.add_assoc] at h ⊢
    exact ⟨(move i hi 0 (by decide)).trans h.1,(move i hi 1 (by decide)).trans h.2.1,
      (move i hi 2 (by decide)).trans h.2.2⟩
  have small : ∀ i m, (i+1)*2^m ≤ 2*N → i+1 ≤ 2*N :=
    fun i m h => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans h
  intro v
  induction v with
  | low x n mid =>
    intro tr i m _ _ hi h
    have le := small i m hi
    refine ⟨node i le x h.1,?_⟩
    have read := h.2
    simp only [w,bv_ofNat_add] at read ⊢
    exact (move i le 3 (by decide)).trans read
  | up x vl vr mid ihl ihr =>
    intro tr i m hd hf hi h
    cases tr with
    | tip => exact hf.elim
    | join w n tl tr =>
      simp only [depth] at hd
      obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
      have le := small i _ hi
      rw [Nat.pow_succ] at hi
      have right : (2*i+1+1)*2^m ≤ 2*N := by
        rw [show (2*i+1+1)*2^m = (i+1)*(2^m*2) by ring]
        exact hi
      exact ⟨node i le x h.1,ihl tl _ m (by omega) hf.2.1
        ((Nat.mul_le_mul_right _ (by omega)).trans right) h.2.1,
        ihr tr _ m (by omega) hf.2.2 right h.2.2⟩

abbrev words (l : Nat) := 8 * 2 ^ htHeight l

theorem pair {q : VT × VT} (hl : l < 4) (cp : Copied s t a b (words l))
    (h : PairAt s (w a) (htShape l) q) : PairAt t (w b) (htShape l) q := by
  obtain ⟨fit,left,right⟩ := h
  have dep := depth_ht hl
  have ht : 0 < htHeight l := by interval_cases l <;> decide
  have eq : 2 * 2 ^ htHeight l = 4 * 2 ^ (htHeight l - 1) := by
    obtain ⟨m,hm⟩ : ∃ m, htHeight l = m+1 := ⟨htHeight l-1,by omega⟩
    rw [hm,Nat.add_sub_cancel,Nat.pow_succ]; ring
  refine ⟨fit,?_,?_⟩
  all_goals
    revert fit dep
    cases htShape l with
    | tip => exact fun h => h.elim
    | join w n tl tr =>
      intro f d
      simp only [depth] at d
      first
      | exact relocate cp q.1 tl 2 (htHeight l-1) (by omega) f.1 (by omega) left
      | exact relocate cp q.2 tr 3 (htHeight l-1) (by omega) f.2 (by omega) right

theorem retry_room {i : Nat} (hi : i ≤ REJ_CAP) (hl : l < 3) :
    0xb80000 ≤ Retry.heap l i ∧ Retry.heap l i % 8 = 0 ∧
    Retry.heap l i + 8*words l ≤ (if l = 2 then Retry.recordAt 0 i else Retry.heap (l+1) i) ∧
    Retry.recordAt 0 i + 4096 = SFit.retry (i+1) ∧ SFit.retry (i+1) ≤ 0xeda000 := by
  change i ≤ 25 at hi
  interval_cases l <;>
    simp [Retry.heap,Retry.recordAt,Retry.base,SFit.retry,words,htHeight] <;> omega

theorem save_retry {i : Nat} {q : VT × VT} (hi : i ≤ REJ_CAP) (hl : l < 3)
    (hc : CodeAt im pc moveCode) (hp : s.pc = pc)
    (src : s.getReg .x10 = 0x60000) (dst : s.getReg .x11 = w (Retry.heap l i))
    (stop : s.getReg .x12 = w (0x60000+8*words l)) (h : PairAt s 0x60000 (htShape l) q) :
    ∃ t, Steps im s (5*words l) (5*words l) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl s t ∧ MemEqOutside [(Retry.heap l i,Retry.heap l i+8*words l)] s t ∧
      PairAt t (w (Retry.heap l i)) (htShape l) q := by
  obtain ⟨low,al,_⟩ := retry_room hi hl
  have bound : 0 < words l ∧ words l ≤ 8192 := by interval_cases l <;> decide
  have up : Retry.heap l i + 8*words l ≤ MEMORY_BYTES := by
    change i ≤ 25 at hi
    unfold Retry.heap Retry.base SFit.retry MEMORY_BYTES
    split_ifs <;> omega
  obtain ⟨t,run,pos,regs,fr,cp⟩ := move_run (a := 0x60000) hc hp bound.1 src dst stop
    (by decide) al (Or.inl (by omega)) (by unfold MEMORY_BYTES; omega) up
  exact ⟨_,run,pos,regs,fr,pair (by omega) cp h⟩

def prepH5 : List (BitVec 32) := [0x00759593#32,0x0075d593#32,0x0500006f#32]
def moveCallCode : List (BitVec 32) :=
  [0xae0fd0ef#32,0x0100006f#32] ++ prepH5
def gate : List (BitVec 32) := [0x00051863#32]
def fail : List (BitVec 32) := [0x00100513#32,0x00100293#32,0x00000073#32]
def args : List (BitVec 32) := [0x00060537#32,0x000205b7#32,0x00068637#32]
def setup : List (BitVec 32) := [0x00010337#32,0x000183b7#32,0x06838393#32]
def code := gate ++ (fail ++ (args ++ (moveCallCode ++ (setup ++ Sr.Packed.clearCode))))
shrincs_block gateBlock := symRun {} gate 0x1000#64 1
shrincs_block failBlock := symRun {} (fail.take 2) 0x1000#64 2
shrincs_block argsBlock := symRun {} args 0x1000#64 3
shrincs_block setupBlock := symRun {} setup 0x1000#64 3

theorem dispatch (hc : CodeAt im pc gate) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x10 = 0 then pc+4 else pc+16) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_reloc gateBlock rfl hc s hp trivial,?_,rfl,fun _ => rfl⟩
  simp only [SymState.toState_pc,gateBlock.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  change (if s.getReg .x10 = 0 then 4100#64 else 4112#64) + (pc - 4096#64) = _
  split
  · exact bv_reloc_pc0 pc 4
  · exact bv_reloc_pc0 pc 16

theorem failure (hc : CodeAt im pc fail) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ fetch im t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 := by
  have h := CodeAt.sub hc 0 2 (by decide)
  rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero _] at h
  refine ⟨_,symRun_reloc failBlock rfl h s hp trivial,?_,rfl,rfl⟩
  exact (CodeAt.fetch_at hc 2 0x73#32 rfl _ (bv_reloc_pc0 pc 8)).trans decode_ecall

def frame := [(0x10000,0x18068),(0x20000,0x28000)]

theorem cleared (hc : CodeAt im pc (setup ++ Sr.Packed.clearCode)) (hp : s.pc = pc) :
    ∃ t, Steps im s 12330 12330 t ∧ t.pc = pc+24 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(0x10000,0x18068)] s t ∧ PrefixAt t 0 {} := by
  obtain ⟨h,c⟩ := Fold91.split_code hc
  let u := setupBlock.res.st.toState s (setupBlock.res.pc.eval s + (pc - 0x1000#64))
  have start : Steps im s 3 3 u := symRun_reloc setupBlock rfl h s hp trivial
  obtain ⟨t,run,pos,_,reg,zero,mem⟩ := Sr.Packed.clear_run c 4109 (by decide)
    0x10000 0x18068 (by decide) (by decide) rfl u (bv_reloc_pc0 pc 12) rfl rfl
  refine ⟨_,start.trans run,pos.trans (BitVec.add_assoc pc 12 12),reg _ (by decide),mem,?_⟩
  apply PrefixAt.empty
  · intro i hi
    unfold Retry.bit cell
    rw [zero _ (by omega)]
    simp
  · intro i hi
    unfold Retry.bit cell
    rw [show 0x10040+8*(i/64) = 0x10000+8*(8+i/64) by omega,zero _ (by omega)]
    simp
  · intro i hi
    unfold cell
    rw [show 0x18040+8*i = 0x10000+8*(4104+i) by omega]
    exact zero _ (by omega)

theorem saved (hcpy : CodeAt im 0x1410 (moveCode ++ [0x00008067#32]))
    (hc : CodeAt im 0x4124 (args ++ (moveCallCode ++ (setup ++ Sr.Packed.clearCode))))
    (hp : s.pc = 0x4124) {q : VT × VT} (h : PairAt s 0x60000 (htShape 3) q) :
    ∃ t, Steps im s 32816 32816 t ∧ t.pc = 0x415c ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside frame s t ∧ PrefixAt t 0 {} ∧ PairAt t 0x20000 (htShape 3) q := by
  obtain ⟨a,c⟩ := Fold91.split_code hc
  obtain ⟨m,b⟩ := Fold91.split_code c
  change CodeAt im 0x4130 moveCallCode at m
  change CodeAt im 0x4144 (setup ++ Sr.Packed.clearCode) at b
  let v := argsBlock.res.st.toState s (argsBlock.res.pc.eval s + (0x4124#64 - 0x1000#64))
  have init : Steps im s 3 3 v := symRun_reloc argsBlock rfl a s hp trivial
  obtain ⟨hmc,hmr⟩ := Fold91.split_code hcpy
  change CodeAt im 0x1424 [0x00008067#32] at hmr
  have hfJal : fetch im v = some (.base (.JAL .x1 (BitVec.ofInt 21 (-0x2d20)))) :=
    (CodeAt.fetch_at m 0 0xae0fd0ef#32 rfl v rfl).trans rfl
  have sJal := Steps.of_jal_ra hfJal
  let v1 := (v.setReg .x1 0x4134#64).setPC 0x1410#64
  have hv1 : Steps im v 1 1 v1 := by
    simpa only [show v.pc = 0x4130#64 from rfl,
      show (0x4130#64 : Word) + 4#64 = 0x4134#64 from rfl,
      show (0x4130#64 : Word) + signExtend21 (BitVec.ofInt 21 (-0x2d20)) = 0x1410#64 from rfl] using sJal
  have hv1r : RegsPreserved [.x1] v v1 := fun r hr => by
    have hne : r ≠ .x1 := fun e => hr (by simp [e])
    exact MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hne.symm)
  obtain ⟨u0,run,pos0,reg,mem,cp⟩ := move_run (s := v1) (a := 0x60000) (b := 0x20000) (n := 4096)
    hmc rfl (by decide) ((hv1r .x10 (by decide)).trans rfl) ((hv1r .x11 (by decide)).trans rfl)
    ((hv1r .x12 (by decide)).trans rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have sRet := Steps.of_ret hmr 0 rfl u0 (pos0.trans (by decide))
  have hu0x1 : u0.getReg .x1 &&& ~~~1#64 = 0x4134#64 := by
    rw [reg .x1 (by decide)]
    have h1 : v1.getReg .x1 = 0x4134#64 :=
      MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq (by decide))
    rw [h1]; decide
  rw [hu0x1] at sRet
  let u1 := u0.setPC 0x4134#64
  have sJmp := Sr.UO.Retry.jump (CodeAt.sub m 1 1 (by decide)) 0x10#21 rfl (show u1.pc = 0x4134#64 from rfl)
  let u := u1.setPC 0x4144#64
  obtain ⟨t,ut,last,sp,fr,empty⟩ := cleared b (show u.pc = 0x4144#64 from rfl)
  refine ⟨_,((((init.trans hv1).trans run).trans sRet).trans sJmp).trans ut,last.trans rfl,
    sp.trans ((reg .x2 (by decide)).trans (hv1r .x2 (by decide))),?_,empty,
    pair (a := 0x60000) (b := 0x20000) (by decide) ?_ h⟩
  · intro a ha
    exact (fr a fun r hr => ha r (by rw [List.mem_singleton] at hr; exact List.mem_cons.mpr (.inl hr))).trans
      (mem a fun r hr => ha r (List.mem_cons_of_mem _ hr))
  · intro k hk
    change k < 4096 at hk
    exact (fr (w (0x20000+8*k)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (cp k hk)

open Starts (Parts)
open Sr.UO.Retry (Lower.route)
open ShrincsGolfCandidate.S2795.Machine.Specs

def entry (children : List (BitVec 32)) : Word := Fold91.next 0x3964 children

structure At (im : Image) (pc : Word) : Prop where
  enter : ∀ s : MachineState, s.pc = 0x3424 → Steps im s 1 1 (s.setPC pc)
  body : CodeAt im pc code

variable {p : Parts} {sk : SecretKey} {msg : Message}

theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (code ++ tail)) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = entry children) :
    At p.image (entry children) ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (entry children+72) tail := by
  have link := p.link h
  have gate := (Sr.UO.Retry.Lower.routed link.lower link.route).1
  have after := link.rest
  rw [rest] at after
  obtain ⟨child,q⟩ := Fold91.split_code after
  obtain ⟨copy,next⟩ := Fold91.split_code q
  refine ⟨⟨fun s hp => ?_,copy⟩,child,next⟩
  have go := Sr.UO.Retry.jump gate d dec hp
  rwa [target] at go

theorem size (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (code ++ tail)) :
    p.image.byteSize = 12220+4*(children.length+tail.length)+p.extra.length := by
  rw [p.byteSize h,rest,List.length_append,List.length_append,show code.length = 18 from rfl]
  omega

theorem inputs (h : p.Fits) (inp : p.Inputs s sk msg)
    (mem : ∀ a : Word, a.toNat < 80 ∨ 0xfa0000 ≤ a.toNat → t.getMem a = s.getMem a) :
    p.Inputs t sk msg := by
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  refine ⟨fun i hi => (mem _ ?_).trans (inp.1 i hi),fun i hi => (mem _ ?_).trans (inp.2.1 i hi),
    fun i hi => (mem _ ?_).trans (inp.2.2.1 i hi),fun i hi => (mem _ ?_).trans (inp.2.2.2 i hi)⟩
  all_goals rw [bv_ofNat_toNat_of_lt (by omega)]; omega

structure Ready (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) : Prop where
  stack : s.getReg .x2 = 0xfa0000
  inp : p.Inputs s sk msg
  heap : PairAt s 0x20000 (htShape 3) top.pair
  cache : Fold91.Trace.TopLoop.CacheAt s top.cache
  empty : PrefixAt s 0 {}

theorem Ready.preserve {top : Scheme.Top} (h : p.Fits) (r : Ready p s sk msg top)
    (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ a : Word, a.toNat < 0x1000 ∨ (0x1060 ≤ a.toNat ∧ a.toNat < 0x19000) ∨
      0x19ce0 ≤ a.toNat → t.getMem a = s.getMem a) :
    Ready p t sk msg top := by
  refine ⟨sp.trans r.stack,inputs h r.inp (fun a ha => mem a (by omega)),
    pair (a := 0x20000) (b := 0x20000) (by decide) ?_ r.heap,
    r.cache.keep fun a lo _ => mem a (by omega),?_⟩
  · intro k hk
    change k < 4096 at hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · apply PrefixAt.empty
    · intro i hi
      have e := r.empty.b3 i hi
      unfold Retry.bit cell at *
      rw [mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact e
    · intro i hi
      have e := r.empty.b2 i hi
      unfold Retry.bit cell at *
      rw [mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact e
    · intro i hi
      unfold cell
      rw [mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      by_cases hl : i < 3
      · exact (r.empty.win i hl).2.1
      rcases (show i = 3 ∨ i = 4 by omega) with rfl | rfl
      · exact r.empty.b1.2.1
      · exact r.empty.b0.2.1

theorem Ready.keep {top : Scheme.Top} (h : p.Fits) (r : Ready p s sk msg top)
    (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat → t.getMem a = s.getMem a) :
    Ready p t sk msg top := by
  exact r.preserve h sp (fun a ha => mem a (by omega))

def ResultAt (p : Parts) (pc : Word) (sk : SecretKey) (msg : Message)
    (t : MachineState) (z : TreeOut × Sparse.Cache) : Prop :=
  match z.1.top with
  | none => fetch p.image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1
  | some q => t.pc = pc+72 ∧ Ready p t sk msg ⟨q,z.2⟩

theorem release_run (h : p.Fits) (hc : At p.image 0x4114)
    {z : TreeOut × Sparse.Cache} (picked : Sr.TopE.Picked 0x3424 0xfa0000 s z.1.top)
    (fit : ∀ q, z.1.top = some q → FitPair (htShape 3) q)
    (cache : Fold91.Trace.TopLoop.CacheAt s z.2) (inp : p.Inputs s sk msg) :
    ∃ k t, k ≤ 32818 ∧ Steps p.image s k k t ∧ ResultAt p 0x4114 sk msg t z := by
  obtain ⟨g,c⟩ := Fold91.split_code hc.body
  obtain ⟨f,m⟩ := Fold91.split_code c
  obtain ⟨pos,stack,flag⟩ := picked
  have start := hc.enter _ pos
  obtain ⟨u,run,up,sp,mem⟩ := dispatch (s := s.setPC 0x4114) g rfl
  change u.pc = (if s.getReg .x10 = 0 then 0x4114+4 else 0x4114+16) at up
  unfold ResultAt
  cases eq : z.1.top with
  | none =>
    rw [eq] at flag
    change s.getReg .x10 = 0 at flag
    rw [if_pos flag] at up
    obtain ⟨t,ut,exit⟩ := failure f up
    exact ⟨4,_,by decide,(start.trans run).trans ut,exit⟩
  | some q =>
    rw [eq] at flag
    obtain ⟨one,left,right⟩ := flag
    rw [if_neg (by rw [one]; decide)] at up
    have old : PairAt s 0x60000 (htShape 3) q := ⟨fit q eq,left,right⟩
    have kept : PairAt u 0x60000 (htShape 3) q :=
      pair (s := s) (a := 0x60000) (b := 0x60000) (by decide) (fun _ _ => mem _) old
    change CodeAt p.image 0x4124 _ at m
    have hcpy : CodeAt p.image 0x1410 (moveCode ++ [0x00008067#32]) := p.memcpySub_at
    obtain ⟨t,ut,last,stack',fr,empty,heap⟩ := saved hcpy m up kept
    refine ⟨_,_,le_rfl,(start.trans run).trans ut,last,
      stack'.trans (sp.trans stack),inputs h inp ?_,heap,cache.keep ?_,empty⟩
    · intro a ha
      exact (fr a (by simp [frame]; omega)).trans (mem a)
    · intro a ha _
      exact (fr a (by simp [frame]; omega)).trans (mem a)

def budget := Starts.Parts.preSteps+(Starts.steps 3+(12585569+3)+SFit.lists 3)+32818

theorem start_run (h : p.Fits) (embeddedAt : CodeAt p.image 0x4e68 DpBoot.embedded) (hc : At p.image 0x4114) {sub : Submission}
    (lay : sub.layout = layout69) (image : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3428 0xfa0000) (sk : SecretKey) (msg : Message) :
    SimRun p.image (initialState sub .sign (sk,msg)) (Sparse.treeM searchP (skSeedOf sk)) budget
      fun t z c => ResultAt p 0x4114 sk msg t z ∧ c.blocks ≤ 492598 ∧ c.cycles ≤ SFit.layer 3+13625056 := by
  refine (p.sparseTree_spec h embeddedAt lay image children sk msg).then_steps_var ?_
  rintro s z c ⟨pick,fit,cache,inp,_,blocks,cap⟩ _
  have bootCap : Starts.Parts.preCycles = 13592238 := by decide
  obtain ⟨k,t,hk,run,post⟩ := release_run h hc pick fit cache inp
  refine ⟨k,k,t,hk,run,post,?_,?_⟩ <;> simp only [ExecCost.add,Nat.add_zero] <;> omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Release
