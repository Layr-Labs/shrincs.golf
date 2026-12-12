import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.SearchUP

/-!
# Statements of the routines that the sign program calls

`SignTop` takes these as hypotheses, so that the routines can be proved apart. Each one becomes one theorem:

* `MsSpec3 image pc` (`ms_search`): prover of the tree search, for both images;
* `HtTreeSpec3 image pc` (`ht_tree`): prover of keygen and the tree routines, from `MsSpec3`;
* `BgsSpec` (`bgs_sign`): from `MsUFSpec` (2,760: the few-time top offers);
* `MsUSpec` (`ms_search` with `match_u.s`): the joint search of trees 0 to 2, in the sign image;
* `HtTreeUSpec` (`ht_tree` for trees 0 to 2): from `MsUSpec`;
* `HtSignSpec` (`ht_sign`): from `HtTreeUSpec`;
* `PackSpec` (`pack_sig`): the signature writer. No hash calls.

**Stack.** The search uses the memory up to `MS_TAB_END`, so the old `StackOK` (stack above `0x200000`) is too weak: `StackMS`.

**Heap.** Node 1 is the root, node `i` has the children `2 i` and `2 i + 1`, and lies at `heap + 32 i`. A nonce node has its nonce at offset 24.

**2,760.** The few-time top offers its top pairs to the message hash of leaf `lf0` of layer 0 too (`ftsOfferU`, at most `mTop 4` offers), and no layer has a
counter search: `hs_pre0` makes the sibling leaf of layer 0 and the block `UB` of the offers, then enters `bgs_sign`; round 0 of `ht_sign` only asks the
accepted pair once more (`againS0`). A failed few-time top fails leaf `lf0` (code 0).

**Cycles.** The own cycles of a search (`msCyc`, `Next60Num.msCyc`) are added to those of its caller: `ht_sign` has 430,000,000 without its three searches,
with 100 per offered pair (`PC`; counted: 68 on the longest path, measured 56 on average with the reads of the root), `bgs_sign` 90,000,000 without its one,
plus 100 per offer. `sg_sum` checks the sum for 26 attempts.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stack and tables -/

/-- `n` free bytes of stack above the memory of the search. -/
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ MS_TAB_END + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; simp only [MS_TAB_END] at this; omega, h.2.2⟩

/-- Row count, word count, and byte count of search table `k`. -/
def msRows (k : Nat) : Nat := if k = 1 then 11 else if k < 4 then 10 else 8
def msWordsLen (k : Nat) : Nat := 8 * msRows k
def msTabBytes (k : Nat) : Nat := 64 * msRows k

/-- Search table `k` at `a`: layers 0 to 3 (11 rows = 88 words = 704 B), then the few-time top with `2 ^ k` owners (`k` = 4, 5, 6; 8 rows = 64 words = 512 B). -/
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop :=
  ∀ i < msWordsLen k, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (msWordOff k + i) 0
/-- All seven tables, where the sign image has them. -/
def MsTabs (s : MachineState) : Prop := ∀ k < 7, MsTabAt s (BitVec.ofNat 64 (RO_MS + msByteOff k)) k

/-! ### A chosen tree in memory -/

/-- The chosen tree `x` has the shape `t`, its nonces are in range, and all values are Merkle nodes. -/
def Fit : Tr → VT → Prop
  | .tip r, .low v n => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
/-- The same for the two children of the root. -/
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False

def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3

/-- The top tree: chosen nodes at `ADDR_L3_HEAP_2757`. -/
structure TopTreeAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  pair : PairAt s ADDR_L3_HEAP_2757 (htShape 3) t3.pair

/-! ### The search -/

/-- First nonce node of tree `k` (`htN k` for H0-LN HT layers, `2 ^ k` for FTS). -/
def tip0 (k : Nat) : Nat := if k < 4 then htN k else 2 ^ k
theorem tip0_tab : ∀ k < 7, msWords.getD (msWordOff k) 0 = BitVec.ofNat 64 (tip0 k) := by decide
/-- Own cycles of one search without its offers: `Next60Num.msCyc`. -/
def msCyc : Nat → Nat | 0 => 93000000 | 1 => 112000000 | 2 => 89000000 | 3 => 73000000 | _ => 59000000
/-- Own cycles per offered pair, trees 0 to 2 and the few-time top. -/
def PC : Nat := 100

/-- The trees that are searched: hash context, shape, height, number of the table, second word of the hash blocks. -/
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (tips : List (List Node)) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree tips) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops) (ftsShape u) u u pos

/-- The two inputs of the nonce node `i` of the heap, for a tree of height `H`. -/
def msLv (c : Ctx) (H i : Nat) : Node × Node := c.lv (H - Nat.log2 i) (i - 2 ^ Nat.log2 i)
/-- Word `j` of the 8-word H0-LN leaf hash block at heap tip `i` (`nonce = 0`). -/
def msTipBlk (c : Ctx) (H i j : Nat) : Word := unpackWord (c.ask (H - Nat.log2 i) (i - 2 ^ Nat.log2 i) 0 0 0).2 j
/-- Tip inputs in the heap for tree `k`: 8-word H0-LN blocks for HT (`k < 4`), or two 3-word nodes for FTS (`k ≥ 4`). -/
def TipInputsAt (s : MachineState) (heap : Word) (c : Ctx) (H k : Nat) : Prop :=
  ∀ i, tip0 k ≤ i → i < 2 * tip0 k →
    if k < 4 then ∀ j < 8, s.getMem (heap + BitVec.ofNat 64 (64 * i + 8 * j)) = msTipBlk c H i j
    else NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧ NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2

/-- `ms_search` for the table without offers, the top tree (table 3): a0 = table, a1 = heap, a2 = second word of the hash blocks. -/
def MsSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → MsCase c t H k w → k = 3 →
    MsTabAt s tab k → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + msTabBytes k ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 k ≤ MS_STATE →
    TipInputsAt s heap c H k →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP c t H) (msCyc k + t.hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk s 144] ∧ Cost cst (msCyc k) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p)

/-! ### The joint search of trees 0 to 2 -/

/-- Block of the message call, and the state of the offers. -/
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB + i)
/-- What `ht_sign` writes before the search in tree `l`: leaf `lf` of tree `tr` of layer `l + 1`, its carry `cr`, its metadata row `m`; offers and refused words left. -/
structure UBAt (s : MachineState) (l tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop l)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64
/-- `ht_sign` takes `mTop l` from word 7 of the metadata row of layer `l + 1`; `hs_pre0` takes `mTop 4` from word 7 of row 0. -/
theorem offers_tab : (∀ l < 3, roWords.getD (16 * (l + 1) + 7) 0 = BitVec.ofNat 64 (mTop l)) ∧ roWords.getD 7 0 = BitVec.ofNat 64 (mTop 4) := by decide
/-- Row 0 of a search table has the flag of the joint search at offset 24: all but the top tree offer their pairs. -/
theorem flag_tab : ∀ k < 7, msWords.getD (msWordOff k + 3) 0 = if k = 3 then 0#64 else 1#64 := by decide

/-- Metadata row and counting table of the layer above tree `l`. -/
structure UpAt (s : MachineState) (l : Nat) (m : Word) : Prop where
  row : MetaAt s m (l + 1)
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA (l + 1)) (htW (l + 1)) (htV (l + 1))

/-- What a joint search writes besides heap, tables and stack: hash buffer, digits, `UB`. -/
def uMem : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8)]

/-- `ms_search` for tree `l`, 0 to 2. It leaves the digits of the accepted word. 144 bytes of stack, and 48 for `unrank_wots`. -/
def MsUSpec : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (tips : List (List Node)) (m tab heap : Word), s.pc = SG_PC_ms_search → s.getReg .x3 = 0x1000#64 → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + msTabBytes l ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 l ≤ MS_STATE →
    TipInputsAt s heap (htCtx l tree tips) (htHeight l) l →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun signImage s (fullUP (upCtx (htCtx l tree tips) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC * mTop l + (mTop l + (htShape l).hard)) (fun u r cst =>
      Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### The joint search of the few-time top -/

/-- What `hs_ub` writes before the search of the few-time top: leaf `lf` of tree `tr` of layer 0, its carry `cr`, metadata row 0 at `m`; `mTop 4` offers. -/
structure UBFAt (s : MachineState) (tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64

/-- Metadata row and counting table of layer 0. -/
structure Up0At (s : MachineState) (m : Word) : Prop where
  row : MetaAt s m 0
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA 0) (htW 0) (htV 0)

/-- `ms_search` for the few-time top with `2 ^ u` owners and offers to the message hash of leaf `lf` of layer 0 (table flag 1, block `UBFAt`). -/
def MsUFSpec : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word), s.pc = SG_PC_ms_search → s.getReg .x3 = 0x1000#64 → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + msTabBytes u ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 u ≤ MS_STATE →
    TipInputsAt s heap (ftsCtx pos tops) u u →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun signImage s (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (msCyc 4 + PC * mTop 4 + (mTop 4 + (ftsShape u).hard)) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc 4 + PC * mTop 4) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! ### One tree -/

/-- Own cycles of the leaves of a tree, and all its blocks (H0-LN: 1 folding block per leaf). -/
def trCyc (l : Nat) : Nat := nGrps l * 226173 + 1000
def trBl (l : Nat) : Nat := nGrps l * (4 * (htL l * (htW l - 1) + 1) + 5) + (htShape l).hard

/-- A leaf number or -1. The same as `optReg` (`S2795/Machine/TreeAll.lean`). -/
def optR (o : Option Nat) : Word := match o with | none => -1 | some x => BitVec.ofNat 64 x

/-- Saved intermediate chain values of the active leaf of layer `l` at `buf`: `htL l` chains of `htW l` nodes (32 bytes each). -/
def SavedAt (s : MachineState) (buf : Word) (l : Nat) (saved : List (List Node)) : Prop :=
  ∀ c < htL l, ∀ step < htW l, NodeAt s (buf + BitVec.ofNat 64 (32 * (htW l * c + step))) ((saved.getD c []).getD step 0)

/-- `ht_tree` for the top tree (layer 3) in sign: a0 = layer (3), a1 = tree (0), a2 = heap, a3 = saveLf (-1), a4 = saveBuf (0), a5 = meta row, a6 = table. -/
def HtTreeSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (heap m tab : Word), s.pc = pc → s.getReg .x3 = 0x1000#64 → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP_2757 ∨ heap = ADDR_HT_HEAP_2757) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + msTabBytes l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    StackMS s 272 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = heap → s.getReg .x13 = -1 →
    s.getReg .x14 = 0#64 → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun image s (htTreeS searchP seed l tree) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
        (heap.toNat + 64, heap.toNat + 128 * tip0 l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)

/-- `ht_tree` for trees 0 to 2 (joint search): saves active leaf `saveLf` chains to `saveBuf`, offers top pairs to layer `l + 1`. -/
def HtTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree saveLf tr lf cr : Nat) (saveBuf m mu tab : Word), s.pc = SG_PC_ht_tree → s.getReg .x3 = 0x1000#64 → l < 3 → tree < 2 ^ 64 →
    saveLf < htN l → tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + msTabBytes l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    saveBuf.toNat % 32 = 0 → 0x70000 ≤ saveBuf.toNat → saveBuf.toNat + 32 * htL l * htW l ≤ 0x90000 →
    StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP_2757 → s.getReg .x13 = BitVec.ofNat 64 saveLf →
    s.getReg .x14 = saveBuf → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun signImage s (htTreeU fullUP seed l tree saveLf tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
        (saveBuf.toNat, saveBuf.toNat + 32 * htL l * htW l),
        (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 l), (MS_STATE, MS_TAB_END), stk s 304]) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ SavedAt t saveBuf l r.saved ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP_2757 (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### `bgs_sign` -/

/-- Nonce of tree `t` (layers 0 to 3, then the few-time top): small digit `4 + t`, at `0x1a20 + 8 t`. -/
def NonceAt (s : MachineState) (t n : Nat) : Prop := s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 n

structure FtsInMem (s : MachineState) (gd : GoodDigest) (f : FtsOut) : Prop where
  guard : NodeAt s (BitVec.ofNat 64 (slotA 0)) f.guard
  edges : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (f.edges.getD i 0)
  path : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)
  nonce : NonceAt s 4 f.nonce

/-- Blocks of `bgs_sign`: chains of the few-time layer, the lists of the top with 64 owners and the offers. -/
def BG_BL : Nat := 2000000
theorem bg_bl : 896540 + 74680 + mTop 4 ≤ BG_BL := by decide

/-- `bgs_sign`, with the block `UB` of layer 0 in place. The result code is in a6; the word of the accepted pair is at `0x1260`. -/
def BgsSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word), s.pc = SG_PC_bgs_sign → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m → StackMS s 272 → (s.getReg .x2).toNat ≤ RO_R0 →
    SimRun signImage s (ftsOfferU fullUP seed gd sib) (90000000 + msCyc 4 + PC * mTop 4 + BG_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (90000000 + msCyc 4 + PC * mTop 4) BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

/-! ### `ht_sign` (top-down: `T2 -> T1 -> T0 -> FTS -> openLayerM / signTopM`, with `c2`/`c1` caches) -/

/-- What layer `l` leaves in memory. The sibling leaf is sent as `rem`; layer 3 also writes its top node, to slot 36. -/
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  path : ∀ j < pathLen l (p.leafAt l) - 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.path.getD (j + 1) 0)

/-- RAM cache of succeeded layer-2 trees (`ADDR_C2`, up to `REJ_CAP` entries, stride `C2_STRIDE`). -/
def Cache2At (s : MachineState) (c2 : List (Nat × TreeCache)) : Prop :=
  c2.length ≤ REJ_CAP ∧ s.getMem (BitVec.ofNat 64 ADDR_C2_CNT) = BitVec.ofNat 64 c2.length ∧
  ∀ idx < c2.length, let ent := c2.getD idx (0, ⟨(.low 0 0, .low 0 0), []⟩); let base := ADDR_C2 + idx * C2_STRIDE
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 ent.1 ∧
    (∀ c < htL 3, s.getMem (BitVec.ofNat 64 (base + 8 + 8 * c)) = BitVec.ofNat 64 (ent.2.dsUp.getD c 0)) ∧
    PairAt s (BitVec.ofNat 64 (base + 256)) (htShape 2) ent.2.pair

/-- RAM cache of succeeded layer-1 trees (`ADDR_C1`, up to `REJ_CAP` entries, stride `C1_STRIDE`). -/
def Cache1At (s : MachineState) (c1 : List ((Nat × Nat) × TreeCache)) : Prop :=
  c1.length ≤ REJ_CAP ∧ s.getMem (BitVec.ofNat 64 ADDR_C1_CNT) = BitVec.ofNat 64 c1.length ∧
  ∀ idx < c1.length, let ent := c1.getD idx ((0, 0), ⟨(.low 0 0, .low 0 0), []⟩); let base := ADDR_C1 + idx * C1_STRIDE
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 (ent.1.1 * 2 ^ 16 + ent.1.2) ∧
    (∀ c < htL 2, s.getMem (BitVec.ofNat 64 (base + 8 + 8 * c)) = BitVec.ofNat 64 (ent.2.dsUp.getD c 0)) ∧
    PairAt s (BitVec.ofNat 64 (base + 256)) (htShape 1) ent.2.pair

/-- Own cycles and blocks of one full top-down attempt (`ht_sign`, including `bgs_sign`). -/
def ATT_OWN : Nat := 430000000
def ATT_CYC : Nat := ATT_OWN + msCyc 0 + msCyc 1 + msCyc 2 + 90000000 + msCyc 4 + PC * mTop 4
def ATT_BL : Nat := 7500000

/-! ### `pack_sig` -/

/-- What `pack_sig` reads: 96-bit salt, counters, carried parts, chains, full leaf nonces (`0..3`) and FTS nonce (`4`), and the 36 sent nodes `nds`. -/
structure PackMem (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (nds : List Node) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 32).setWidth 64
  ctr : ∀ l < 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (if h : l < 4 then p.ctr ⟨l, h⟩ else 0)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, NonceAt s t (if t < 4 then nonFull gd.pos p t else p.non 4)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)

/-- `pack_sig`. `nds` are the 36 sent path nodes. -/
def PackSpec : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → s.getReg .x3 = 0x1000#64 → s.getReg .x4 = 0x1000000#64 → Encodable p → padOK gd.pos p = true →
    (∀ x ∈ nds, InMerkle x) → (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) →
    p.stream = streamOf gd.pos nds (nonFull gd.pos p 1) (nonFull gd.pos p 3) → RodataAt s → PackMem s gd p nds → DigestInMem s gd →
    StackMS s 80 → (s.getReg .x2).toNat ≤ RO_R0 →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

/-! ### The cycle sum -/

/-- One attempt with its hash calls. -/
def SG_TRY : Nat := 130 * ATT_BL + ATT_CYC + 2000
/-- Top tree, two counting tables, `pack_sig`, the rest of the main program. -/
def SG_ONCE : Nat := 130 * trBl 3 + trCyc 3 + msCyc 3 + 46200 + 80000 + 5000
theorem sg_sum : 2 ^ 26 * 260 + 26 * SG_TRY + SG_ONCE < CYCLE_LIMIT := by decide +kernel

end ShrincsGolfCandidate.S2769.Machine
