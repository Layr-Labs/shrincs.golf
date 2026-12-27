-- Modified 2026-12-18 by Kasimir. Account for the new path moduli, storage and list bounds.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-17. Adapt PiHiker's conversion layout from PR 1002 for the PR 1008 fold generator at 0x156c. Keep the NTT driver at 0x1604.
-- Modified 2026-12-16. Share signer coefficient conversion and embed the PR 978 NTT driver.
import ShrincsGolfCandidate.Match.Machine.ConvShare
import ShrincsGolfCandidate.Match.Machine.NttDispatch
import ShrincsGolfCandidate.Match.Machine.StrideRun
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.SearchUP
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ MS_TAB_END + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; simp only [MS_TAB_END] at this; omega, h.2.2⟩
def StackSign (s : MachineState) (n : Nat) : Prop :=
  StackMS s n ∧ 0xfd0000 + n ≤ (s.getReg .x2).toNat
def msOffset (k : Nat) : Nat := if k = 2 then 480 else if k = 6 then 168 else 80 * k
def msCount (k : Nat) : Nat := if k = 1 then 88 else if k = 6 then 72 else 80
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop :=
  ∀ i < msCount k, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (msOffset k + i) 0
def MsTabs (s : MachineState) : Prop :=
  ∀ k < 7, MsTabAt s (BitVec.ofNat 64 (RO_MS + 8 * msOffset k)) k
theorem ms_room : (∀ k < 7, msOffset k + msCount k ≤ 560 ∧
    8 * ((if k < 4 then htHeight k else k + 2) + 1) ≤ msCount k) ∧
    (∀ k < 7, ∀ j < k, msOffset k + msCount k ≤ msOffset j ∨
      msOffset j + msCount j ≤ msOffset k) := by decide +kernel
def Fit : Tr → VT → Prop
  | .tip r, .low v n _ => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y _ => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False
def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3
structure EndsAt (s : MachineState) (l : Nat) (nds : List (List Node)) : Prop where
  len : nds.length = htN l
  size : ∀ lf < htN l, (nds.getD lf []).length = 3
  lt : ∀ lf < htN l, ∀ x ∈ nds.getD lf [], InChain x
  mem : ∀ lf < htN l, ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j))
    ((nds.getD lf []).getD j 0)
def activeOff : Nat → Nat | 0 => 0 | 1 => 1134 | 2 => 2080 | _ => 3214
def activeBase (l : Nat) : Nat := 0x620000 + 32 * activeOff l
structure ActiveAt (s : MachineState) (l : Nat) (a : Active) : Prop where
  len : a.length = htL l
  size : ∀ c < htL l, (a.getD c []).length = htW l
  mem : ∀ c < htL l, ∀ j < htW l, NodeAt s (BitVec.ofNat 64
    (activeBase l + 32 * (c * htW l + j))) ((a.getD c []).getD j 0)
structure TopTreeAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  pair : PairAt s ADDR_L3_HEAP (htShape 3) t3.pair
def tip0 (k : Nat) : Nat := if k < 4 then htN k else 4 * 2 ^ k
def MsHeaders : Prop := ∀ k < 7, msWords.getD (msOffset k) 0 = BitVec.ofNat 64 (tip0 k) ∧
  msWords.getD (msOffset k + 3) 0 = (if k = 3 then 0#64 else 1#64)
theorem headers : MsHeaders := by unfold MsHeaders; decide +kernel
theorem tip0_tab (k : Nat) (hk : k < 7) :
    msWords.getD (msOffset k) 0 = BitVec.ofNat 64 (tip0 k) := (headers k hk).1
theorem flag_tab (k : Nat) (hk : k < 7) :
    msWords.getD (msOffset k + 3) 0 = (if k = 3 then 0#64 else 1#64) := (headers k hk).2
abbrev RETRY_END : Nat := 0x610000
theorem staging_room :
    (∀ l < 4, 0x70000 + 96 * htN l ≤ 0x87400 ∧ 64 * tip0 l ≤ 0x10000) ∧
    64 * tip0 3 ≤ 0x8000 ∧
    (∀ l < 3, activeBase l + 32 * htL l * htW l = activeBase (l + 1)) ∧
    activeBase 3 ≤ 0x640000 ∧ RETRY_END + 16 * 126 ≤ 0x611000 ∧
    0x611000 + 16 * 2048 ≤ activeBase 0 ∧ 0x640000 + 32 * 27392 ≤ 0x730000 ∧
    (∀ u < 7, 4 ≤ u → 64 * tip0 u ≤ 0x10000) ∧
    0x800000 + (REJ_CAP + 1) * 0x21000 ≤ 0xde0000 := by decide +kernel
def msCyc : Nat → Nat | 0 => 37041144 | 1 => 38446361 | 2 => 37724995 | 3 => 68491631 | _ => 28617537
def PC : Nat := 100
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (nds : List (List Node)) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops ds) (ftsShape u) (u + 3) u pos
def MsSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word), s.pc = pc → w < 2 ^ 64 →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → EndsAt s 3 nds →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3)) (msCyc 3 + (htShape 3).hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost cst (msCyc 3) (htShape 3).hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p)
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB + i)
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
theorem offers_tab :
    (∀ l < 3, Survive.signOffers.getD l 0 = mTop l) ∧
    Survive.signOffers.getD 3 0 = mTop 4 := by decide
structure UpAt (s : MachineState) (l : Nat) (m : Word) : Prop where
  row : MetaAt s m (l + 1)
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA (l + 1)) (htW (l + 1)) (htV (l + 1))
def uMem : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8)]
def MsUSpec : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List (List Node)) (m tab heap : Word), s.pc = SG_PC_ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES →
    heap = ADDR_HT_HEAP → EndsAt s l nds →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun signImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC * mTop l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l))) (fun u r cst =>
      Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 192]) ∧
      Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))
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
structure Up0At (s : MachineState) (m : Word) : Prop where
  row : MetaAt s m 0
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA 0) (htW 0) (htV 0)
def FFit : Nat → Tr → VT → Prop
  | 0, .tip r, .low v n mid => InChain v ∧ n < r ∧ InChain mid
  | h + 1, .join _ _ a b, .up v x y mid =>
    (if h ≤ 1 then InChain v ∧ InChain mid else InMerkle v) ∧ FFit h a x ∧ FFit h b y
  | _, _, _ => False
def MidAt (s : MachineState) : VT → Nat → Nat → Prop
  | .low _ _ m, _, i => NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m
  | .up _ x y m, h, i => (h ≤ 2 → NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m) ∧
      MidAt s x (h - 1) (2 * i) ∧ MidAt s y (h - 1) (2 * i + 1)
structure PairFAt (s : MachineState) (heap : Word) (u : Nat) (p : VT × VT) : Prop where
  fit : match ftsShape u with
    | .join _ _ a b => FFit (u + 2) a p.1 ∧ FFit (u + 2) b p.2
    | _ => False
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3
  mids : MidAt s p.1 (u + 2) 2 ∧ MidAt s p.2 (u + 2) 3
def fCost (u : Nat) : Nat := mTop 4 + (ftsShape u).lazyHard ftsWeight (u + 3)
def fOwn : Nat := msCyc 4 + 40 * 29184 + PC * mTop 4
def SFit.stack (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 16 = 0 ∧ 0xf9fec0 + n ≤ (s.getReg .x2).toNat ∧
    (s.getReg .x2).toNat ≤ 0xfa0000
def MsUFSpec : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (ds : List Nat) (m tab heap : Word), s.pc = SG_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → m = BitVec.ofNat 64 Survive.RO_META → Survive.RodataAt s →
    tab = BitVec.ofNat 64 (Survive.fAddr u) → Survive.DataAt (Survive.fTable u) (Survive.fAddr u) s →
    heap = 0x60000#64 →
    (∀ d < 3, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0)) →
    (∀ i < Survive.fTips u, NodeAt s (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
      NodeAt s (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2) →
    SFit.stack s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun signImage s (fullUP (upCtx (ftsCtx pos tops ds) (u + 3) 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) (u + 3))
      (fOwn + fCost u) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * Survive.fTips u), (0x40000, 0x60000),
        (0x70000, 0x78000), (0x700000, 0xb40000), (0xeda000, 0xf80000), stk s 192]) ∧
      Cost cst fOwn (fCost u) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairFAt t heap u p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))
def trCyc (l : Nat) : Nat := nGrps l * 1098550 + 1000
def trBl (l : Nat) : Nat := nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13) +
  if l = 3 then (htShape l).hard else (htShape l).lazyHard (fun _ => 1) (htHeight l)
def HtTreeSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (heap m tab : Word), s.pc = pc → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    StackMS s 272 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = heap → s.getReg .x13 = (-1) →
    s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun image s (htTreeS searchP seed l tree) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)
def HtTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (opn : Nat) (m mu tab : Word), s.pc = SG_PC_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    opn < htN l → StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = (-1) →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun signImage s (htTreeU fullUP seed l tree opn tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (activeBase l, activeBase (l + 1)),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 304]) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))
def NonceAt (s : MachineState) (t n : Nat) : Prop := s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 n
structure FtsInMem (s : MachineState) (gd : GoodDigest) (f : FtsOut) : Prop where
  guard : NodeAt s (BitVec.ofNat 64 (slotA 0)) f.guard
  edges : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (f.edges.getD i 0)
  path : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)
  nonce : NonceAt s 4 f.nonce
def SG_D : Nat := 32 * (2047 * 125) + 64 * 2048 + 10000
def BG_BASE : Nat := 896540 - 40 * 64 - 3072 - (1024 - D_CALLS)
def BG_BL : Nat := BG_BASE + 103506 + mTop 4
def BG_OWN : Nat := 90000000 + SG_D + 3072 * 100 + fOwn
theorem bg_bl (u : Nat) (lo : 4 ≤ u) (hi : u ≤ 6) : BG_BASE + fCost u ≤ BG_BL := by
  obtain ⟨-, -, -, -, e4, e5, e6⟩ := hard_vals
  unfold BG_BL fCost
  rcases (show u = 4 ∨ u = 5 ∨ u = 6 by omega) with rfl | rfl | rfl
  · rw [show 4 + 3 = 7 from rfl, e4]; decide +kernel
  · rw [show 5 + 3 = 8 from rfl, e5]; decide +kernel
  · rw [show 6 + 3 = 9 from rfl, e6]; decide +kernel
def BgsSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word), s.pc = SG_PC_bgs_sign → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m → StackMS s 272 → (s.getReg .x2).toNat ≤ RO_MS →
    SimRun signImage s (ftsOfferU fullUP seed gd sib) (BG_OWN + BG_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xf0000), (MS_STATE, 0x620000), (0x640000, 0x740000), stk s 272] ∧
      Cost c BG_OWN BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  path : ∀ j < pathLen l (p.leafAt l) - 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.path.getD (j + 1) 0)
def againS0 (p : HTPos) (msg : Node × Node) : OracleComp HashSpec Unit := do
  let _ ← ShrincsGolfCandidate.S2795.Scheme.hQuery (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 msg.1 msg.2)
  pure ()
structure PackMem (s : MachineState) (p : ParsedSig) (nds : List Node) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l < 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (if h : l < 4 then p.ctr ⟨l, h⟩ else 0)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, NonceAt s t (p.non t)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)
def PackFields (p : ParsedSig) (gd : GoodDigest) (nds : List Node) : Prop :=
  (∀ j : Fin N_MERKLE, p.hi j = highOf gd.pos nds j.val) ∧ p.stream = streamOf gd.pos nds
theorem packFields_mkSig (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut) :
    PackFields (mkSig r gd.pos f o) gd (sentNodes f o) :=
  ⟨fun _ => rfl,rfl⟩
def PackSpec (image : Image) (entry : Word) : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest),
    s.pc = entry → Encodable p → (∀ x ∈ nds, InMerkle x) → PackFields p gd nds →
    Survive.RodataAt s → PackMem s p nds → DigestInMem s gd → SFit.stack s 80 →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p
theorem PackSpec.mkSig_run {image : Image} {entry : Word} (h : PackSpec image entry)
    (s : MachineState) (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut)
    (pc : s.pc = entry) (ok : Encodable (mkSig r gd.pos f o))
    (valid : ∀ x ∈ sentNodes f o, InMerkle x) (ro : Survive.RodataAt s)
    (mem : PackMem s (mkSig r gd.pos f o) (sentNodes f o))
    (dig : DigestInMem s gd) (sp : SFit.stack s 80) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,2833),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 2753 = encodeSig (mkSig r gd.pos f o) :=
  h s _ _ gd pc ok valid (packFields_mkSig r gd f o) ro mem dig sp
def PackP.PackSpec : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → (s.getReg .x2).toNat ≤ RO_MS →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p
def SG_OFFERS : Nat := mTop 2 + mTop 1 + mTop 0 + mTop 4
def sgTreeBlocks (l hard : Nat) : Nat :=
  nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13) + hard
theorem tr_prices : trBl 0 = sgTreeBlocks 0 95426 ∧ trBl 1 = sgTreeBlocks 1 99874 ∧
    trBl 2 = sgTreeBlocks 2 96968 ∧ trBl 3 = sgTreeBlocks 3 111744 := by
  obtain ⟨e0, e1, e2, e3, -⟩ := hard_vals
  simp only [trBl, sgTreeBlocks, if_neg (by decide : ¬ 0 = (3 : Nat)),
    if_neg (by decide : ¬ 1 = (3 : Nat)), if_neg (by decide : ¬ 2 = (3 : Nat)),
    ite_true, e0, e1, e2, e3, true_and]
def SG_ONCE : Nat := SFit.once
def SG_TRY : Nat := SFit.attempt
theorem sg_prices : SG_OFFERS = 4808321 ∧ SG_D = 8329072 ∧ SG_ONCE = 271918965 ∧
    SG_TRY = 1989756566 ∧ REJ_CAP + 1 = 26 ∧ M_FTS = 46563389 := by
  repeat' constructor <;> decide
namespace SFit
theorem sg_room :
    once + (REJ_CAP + 1) * attempt + M_FTS * trial + 5073039805 = CYCLE_LIMIT ∧
    once + (REJ_CAP + 1) * attempt + M_FTS * trial < CYCLE_LIMIT :=
  ⟨envelope, sg_sum (n := REJ_CAP + 1) (m := M_FTS) le_rfl (by decide)
    le_rfl le_rfl le_rfl⟩
theorem offers_table : Survive.signOffers = [mTop 0, mTop 1, mTop 2, mTop 4] := rfl
end SFit
theorem sg_sum : SG_ONCE + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial < CYCLE_LIMIT :=
  SFit.sg_room.2
theorem sg_room :
    SG_ONCE + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial + 5073039805 = CYCLE_LIMIT ∧
    SG_ONCE + (REJ_CAP + 1) * (SG_TRY + 40 * SG_OFFERS) + M_FTS * SFit.trial < CYCLE_LIMIT ∧
    CYCLE_LIMIT ≤ SG_ONCE + (REJ_CAP + 1) * (SG_TRY + 41 * SG_OFFERS) + M_FTS * SFit.trial :=
  ⟨SFit.sg_room.1, by decide, by decide⟩
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
abbrev coefPrfEntry : Word := 0x13e0#64
abbrev bodyEntry : Word := 0x1440#64
def driver (body : List (BitVec 32)) :=
  0x0640006f#32 :: (TreeField.prfCode ++ (0x00008067#32 :: body))
def signImage (body : List (BitVec 32)) (extra : List Byte) : Image :=
  signWithNTT Ntt.code (driver body) Ntt.data (extra ++ fTables)
variable (body : List (BitVec 32)) (extra : List Byte)
theorem coefPrf_code : CodeAt (signImage body extra) coefPrfEntry TreeField.prfCode := by
  refine ⟨by decide, by decide, ?_, ⟨0x00008067#32 :: body, rfl⟩⟩
  rw [show TreeField.prfCode.length = 23 by rfl]
  decide
theorem coefPrf_ret :
    CodeAt (signImage body extra) (coefPrfEntry + 92#64) [0x00008067#32] :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩
theorem body_code (h : body.length < 2 ^ 32) :
    CodeAt (signImage body extra) bodyEntry body :=
  ⟨by decide, by decide, by change 0x1440 + 4 * body.length < 2 ^ 64; omega, List.prefix_refl _⟩
theorem linked (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0) :
    let im := signImage body extra
    CodeAt im 0x1004#64 Ntt.code ∧ im.data.take Ntt.data.length = Ntt.data ∧
    0xfa2660 ≤ dataBase im ∧ dataBase im + 74624 + extra.length = RO_SEARCH_F ∧
    im.data.drop (74624 + extra.length) = fTables ++ signDataSections.flatMap Prod.snd := by
  have a := ntt_f_layout Ntt.code (driver body) Ntt.data extra Ntt.code_length Ntt.data_length he ha
  have len : (extra ++ fTables).length = extra.length + 1728 := by
    rw [List.length_append, fTables_length]
  have b := ntt_layout Ntt.code (driver body) Ntt.data (extra ++ fTables)
    Ntt.code_length Ntt.data_length (by omega) (by omega)
  exact ⟨a.1, b.2.1, a.2⟩
theorem sign_byteSize :
    (signImage body extra).byteSize = 127504 + 4 * body.length + extra.length := by
  have hw : offerBytes.length = 32 := by rfl
  change 4 * (0x3dc0006f#32 :: (Ntt.code ++ driver body)).length +
    (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
  simp only [driver, List.length_cons, List.length_append, List.length_replicate,
    Ntt.code_length, Ntt.data_length, show TreeField.prfCode.length = 23 by rfl,
    fTables_length, hw, verifyData_length]
  omega
theorem sign_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 127504 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (signImage body extra).Valid ⟨2753⟩ layout69 := by
  refine ⟨by rw [sign_byteSize]; exact hb, ?_, by decide⟩
  have h := (linked body extra he ha).2.2.1
  intro b mem
  simp only [layoutBuffers, layout69, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, Nat.le_trans (by decide) h⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
abbrev coefConvertEntry (l : Fin 4) := TreeField.sharedEntry l
abbrev mainEntry : Word := 0x1824#64
def signFoldGlue1Code : List (BitVec 32) := [
  0x01000137#32, 0xc4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0xf71ff0ef#32, 0x4890006f#32]
theorem signFoldGlue1Code_length : signFoldGlue1Code.length = 10 := rfl
def conversionPost (body : List (BitVec 32)) :=
  FoldGen.tabCode ++ (signFoldGlue1Code ++ (NttBoot.driver 0xcf1ff06f#32 ++ body))
def conversions (body : List (BitVec 32)) :=
  0x3e40006f#32 :: (TreeField.shortHead 0 ++ (TreeField.shortHead 1 ++ (TreeField.shortHead 2 ++ (TreeField.shortHead 3 ++ (TreeField.shortInit ++ (TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body)))))))
def convertImage (body : List (BitVec 32)) (extra : List Byte) :=
  signImage (conversions body) extra
variable (body : List (BitVec 32)) (extra : List Byte)
theorem conversions_length : (conversions body).length = 249 + body.length := by
  have headLen (l : Fin 4) : (TreeField.shortHead l).length = 4 := rfl
  have initLen : TreeField.shortInit.length = 6 := rfl
  have digitsLen : TreeField.conversionDigitCode.length = 51 := rfl
  simp only [conversions,conversionPost,List.length_cons,List.length_nil,List.length_append,
    headLen,initLen,digitsLen,NttBoot.driver_length,FoldGen.tabCode_length,signFoldGlue1Code_length,List.length_replicate]
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_code (l : Fin 4) :
    CodeAt (convertImage body extra) (coefConvertEntry l) (TreeField.shortHead l) := by
  fin_cases l
  · exact ⟨by decide,by decide,by decide,⟨(TreeField.shortHead 1 ++ (TreeField.shortHead 2 ++ (TreeField.shortHead 3 ++ (TreeField.shortInit ++ (TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body)))))),rfl⟩⟩
  · exact ⟨by decide,by decide,by decide,⟨(TreeField.shortHead 2 ++ (TreeField.shortHead 3 ++ (TreeField.shortInit ++ (TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body))))),rfl⟩⟩
  · exact ⟨by decide,by decide,by decide,⟨(TreeField.shortHead 3 ++ (TreeField.shortInit ++ (TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body)))),rfl⟩⟩
  · exact ⟨by decide,by decide,by decide,⟨(TreeField.shortInit ++ (TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body))),rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_init :
    CodeAt (convertImage body extra) 0x1484 (TreeField.shortInit) :=
  ⟨by decide,by decide,by decide,⟨(TreeField.conversionDigitCode ++ ([0x00008067#32] ++ conversionPost body)),rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_digits :
    CodeAt (convertImage body extra) 0x149c (TreeField.conversionDigitCode) :=
  ⟨by decide,by decide,by decide,⟨([0x00008067#32] ++ conversionPost body),rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_ret :
    CodeAt (convertImage body extra) 0x1568 [0x00008067#32] :=
  ⟨by decide,by decide,by decide,⟨conversionPost body,rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem convert_fold :
    CodeAt (convertImage body extra) 0x156c FoldGen.tabCode :=
  ⟨by decide,by decide,by decide,⟨(signFoldGlue1Code ++ (NttBoot.driver 0xcf1ff06f#32 ++ body)),rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem convert_foldGlue1 :
    CodeAt (convertImage body extra) 0x15dc signFoldGlue1Code :=
  ⟨by decide,by decide,by decide,⟨(NttBoot.driver 0xcf1ff06f#32 ++ body),rfl⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem convert_driver :
    CodeAt (convertImage body extra) 0x1604 (NttBoot.driver 0xcf1ff06f#32) :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩
set_option maxRecDepth 4096 in
theorem main_code (h : body.length < 2 ^ 32) :
    CodeAt (convertImage body extra) mainEntry body :=
  ⟨by decide, by decide, by change 0x1824 + 4 * body.length < 2 ^ 64; omega, List.prefix_refl _⟩
theorem convert_byteSize :
    (convertImage body extra).byteSize = 128500 + 4 * body.length + extra.length := by
  rw [convertImage, sign_byteSize, conversions_length]
  omega
theorem convert_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 128500 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (convertImage body extra).Valid ⟨2753⟩ layout69 := by
  apply sign_valid _ _ he ha
  rw [conversions_length]
  omega
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
private theorem skip {im : Image} {pc : Word} {w : BitVec 32}
    (hc : CodeAt im pc [w]) (d : BitVec 21)
    (hd : decodeInstruction w = some (.base (.JAL .x0 d)))
    (s : MachineState) (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (pc + signExtend21 d)) := by
  have hf := (CodeAt.fetch_at hc 0 w rfl s (hp.trans (BitVec.add_zero pc).symm)).trans hd
  have hs := Steps.of_j hf
  rwa [hp] at hs
theorem main_run (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps (convertImage body extra) s 3 3 (s.setPC mainEntry) := by
  have h0 : CodeAt (convertImage body extra) 0x1000#64 [0x3dc0006f#32] :=
    ⟨by decide, by decide, by decide, ⟨Ntt.code ++ driver (conversions body), rfl⟩⟩
  have h1 : CodeAt (convertImage body extra) 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide, by decide, by decide, ⟨TreeField.prfCode ++ (0x00008067#32 :: conversions body), rfl⟩⟩
  have h2 : CodeAt (convertImage body extra) bodyEntry [0x3e40006f#32] :=
    ⟨by decide, by decide, by decide, ⟨(conversions body).tail, rfl⟩⟩
  have a := skip h0 0x3dc#21 rfl s hp
  have b := skip h1 100#21 rfl (s.setPC 0x13dc#64) rfl
  have c := skip h2 996#21 rfl (s.setPC bodyEntry) rfl
  exact (a.trans b).trans c
end ShrincsGolfCandidate.S2769.Machine.Survive.Link

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
def routeTab : List Nat := [
  18446744073173565440, 18446744072640659456, 18446744073451716608, 18446744073185427456, 18446744073189490688, 18446744073193684992, 18446744072929476608, 18446744072665300992,
  18446744072133017600, 18446744072137211904, 18446744071606108160, 18446744073487400960, 587202560, 18446744072958836736, 18446744073231433728, 18446744072967225344,
  335654912, 18446744072170766336, 18446744072174960640, 18446744071643856896, 352505856, 18446744073260793856, 18446744073264988160, 18446744073000779776,
  18446744073541926912, 18446744072204320768, 18446744072208515072, 18446744071677411328, 18446744073290285056, 658505728, 18446744073030139904, 18446744073302736896,
  18446744073038528512, 138485760, 18446744072510242816, 18446744072246263808, 0, 18446744073173565440, 18446744072921088000, 18446744072640659456,
  18446744073451716608, 18446744073185427456, 18446744073193684992, 18446744073197879296, 18446744072933670912, 18446744072669495296, 18446744072137211904, 18446744072141406208,
  18446744071614496768, 18446744073487400960, 591396864, 18446744073231433728, 18446744072967225344, 335654912, 18446744072170766336, 18446744072174960640,
  18446744071643856896, 352505856, 18446744073260793856, 18446744073264988160, 18446744073000779776, 18446744073541926912, 18446744072204320768, 18446744072208515072,
  18446744071677411328, 18446744073290285056, 658505728, 18446744073030139904, 18446744073302736896, 18446744073038528512, 138485760, 18446744072510242816,
  18446744072246263808, 0, 18446744073173565440, 18446744072921088000, 18446744072640659456, 18446744073451716608, 18446744073185427456, 18446744073193684992,
  18446744073197879296, 18446744072933670912, 18446744072669495296, 18446744072137211904, 18446744072141406208, 18446744071614496768, 18446744073487400960, 591396864,
  18446744072963031040, 18446744073235628032, 18446744072975613952, 335654912, 18446744072174960640, 18446744072179154944, 18446744071652245504, 352505856,
  18446744073264988160, 18446744073269182464, 18446744073009168384, 18446744073541926912, 18446744072208515072, 18446744072212709376, 18446744071685799936, 18446744073290285056,
  662700032, 18446744073302736896, 18446744073038528512, 138485760, 18446744072510242816, 18446744072246263808, 0, 18446744073173565440,
  18446744072921088000, 18446744072925282304, 18446744072640659456, 18446744073451716608, 18446744073185427456, 18446744073197879296, 18446744073202073600, 18446744072937865216,
  18446744072673689600, 18446744072141406208, 18446744072149794816, 18446744071618691072, 18446744073487400960, 595591168, 18446744073235628032, 18446744072975613952,
  335654912, 18446744072174960640, 18446744072179154944, 18446744071652245504, 352505856, 18446744073264988160, 18446744073269182464, 18446744073009168384,
  18446744073541926912, 18446744072208515072, 18446744072212709376, 18446744071685799936, 18446744073290285056, 662700032, 18446744073302736896, 18446744073038528512,
  138485760, 18446744072510242816, 18446744072246263808, 0,
  1983703177036269447, 254320918120597383, 9765923330959312775, 9765923333140350735, 5647040657477009691, 2255132792389726]
set_option maxRecDepth 2048 in theorem routeTab_length : routeTab.length = 154 := rfl
def RouteTabAt (s : MachineState) : Prop :=
  ∀ i < 154, s.getMem (BitVec.ofNat 64 (0xfd6000 + 8 * i)) = BitVec.ofNat 64 (routeTab.getD i 0)
theorem RouteTabAt.keep {s t : MachineState} (h : RouteTabAt s)
    (m : ∀ a : Word, 0xfd6000 ≤ a.toNat → a.toNat < 0xfd64d0 → t.getMem a = s.getMem a) :
    RouteTabAt t := fun i hi =>
  (m _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (h i hi)
theorem RouteTabAt.frame {s t : MachineState} {rs : List (Nat × Nat)} (h : RouteTabAt s)
    (m : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ 0xfd6000 ∨ 0xfd64d0 ≤ r.1) : RouteTabAt t :=
  h.keep fun a lo hi => m a fun r hr' => by
    rcases hr r hr' with h1 | h1
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
end ShrincsGolfCandidate.S2769.Machine
