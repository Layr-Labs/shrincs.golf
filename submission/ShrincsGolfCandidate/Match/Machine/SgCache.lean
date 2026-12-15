import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.HybridSafe

/-! # Checkpoints preserved between the top tree and each signing attempt -/
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe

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

/-- Signer's initial call with the top heap, no opening and tree index zero. -/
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

/-- Each layer appends to its own array. Index zero is the oldest entry.
The heap stride reserves one slot per layer even when only one layer wins. -/
def base (i : Nat) : Nat := 0x800000 + 0x21000 * i
def heap (l i : Nat) : Nat := base i + (if l = 0 then 0 else if l = 1 then 0x8000 else 0x18000)
def recordAt (l i : Nat) : Nat := base i + 0x20000 + 256 * l

theorem record_room {i : Nat} (hi : i ≤ REJ_CAP) :
    0x750000 ≤ heap 0 i ∧ heap 0 i + 64 * tip0 0 ≤ heap 1 i ∧
    heap 1 i + 64 * tip0 1 ≤ heap 2 i ∧ heap 2 i + 64 * tip0 2 ≤ recordAt 0 i ∧
    (∀ l < 3, recordAt l i + 8 * (1 + htL (l + 1)) ≤ recordAt (l + 1) i) ∧
    recordAt 3 i ≤ base (i + 1) ∧ base (i + 1) ≤ 0xde0000 := by
  have words : ∀ l < 3, 8 * (1 + htL (l + 1)) ≤ 256 := by decide
  unfold heap recordAt base
  simp only [tip0, htN, ite_true, ite_false, Nat.reduceLT, Nat.reduceEqDiff] at *
  unfold REJ_CAP at hi
  refine ⟨by omega, by omega, by omega, by omega, fun l hl => ?_, by omega, by omega⟩
  have := words l hl
  omega

theorem separate {i j : Nat} (h : i < j) : base (i + 1) ≤ base j := by unfold base; omega

/-- Project the chronological log to one layer without changing lookup order. -/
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

/-- The upper bans bypass attempts. Lower lists are checked only after admission. -/
structure PrefixAt (s : MachineState) (n : Nat) (c : PrefixCache) : Prop where
  count : n ≤ REJ_CAP + 1
  b3 : ∀ i < 512, bit s 0x60000 i = c.bad3.contains i
  b2 : ∀ i < 2 ^ 18, bit s 0x61000 i = c.bad2.contains (i / 512, i % 512)
  b1 : c.bad1.length ≤ n ∧ cell s 0x740018 = BitVec.ofNat 64 c.bad1.length ∧ BadList s 0x740100 c.bad1
  b0 : c.bad0.length ≤ n ∧ cell s 0x740020 = BitVec.ofNat 64 c.bad0.length ∧ BadList s 0x740200 c.bad0
  win : ∀ l < 3, (wins l c.wins).length ≤ n ∧
    cell s (0x740000 + 8 * l) = BitVec.ofNat 64 (wins l c.wins).length ∧ WinList s l (wins l c.wins)

theorem lower_room :
    0x740100 + 8 * (REJ_CAP + 1) ≤ 0x740200 ∧ 0x740200 + 8 * (REJ_CAP + 1) ≤ 0x750000 ∧
    0x61000 + 8 * (2 ^ 18 / 64) ≤ 0x70000 ∧ 0xfcfb00 ≤ 0xfd0000 ∧ 0xfd0000 + 528 ≤ RO_R0 := by decide

theorem PrefixAt.banned {s : MachineState} {n : Nat} {c : PrefixCache} (hc : PrefixAt s n c) (p : HTPos) :
    (bit s 0x60000 p.lf3.val || bit s 0x61000 (512 * p.lf3.val + p.lf2.val)) = c.banned p := by
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  rw [hc.b3 _ (by omega), hc.b2 _ (by omega), show (512 * p.lf3.val + p.lf2.val) / 512 = p.lf3.val by omega,
    show (512 * p.lf3.val + p.lf2.val) % 512 = p.lf2.val by omega]
  rfl

theorem PrefixAt.empty {s : MachineState} (h3 : ∀ i < 512, bit s 0x60000 i = false)
    (h2 : ∀ i < 2 ^ 18, bit s 0x61000 i = false)
    (hz : ∀ i < 5, cell s (0x740000 + 8 * i) = 0#64) : PrefixAt s 0 {} :=
  ⟨Nat.zero_le _, h3, h2, ⟨le_rfl, hz 3 (by decide), trivial⟩, ⟨le_rfl, hz 4 (by decide), trivial⟩,
    fun l hl => ⟨le_rfl, hz l (by omega), trivial⟩⟩

/-- Scan exactly the initialized prefix, newest first. -/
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
    Found s l tree (scan s (recordAt l) (BitVec.ofNat 64 tree) (cell s (0x740000 + 8 * l)).toNat)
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
    (lowerHit s 0x740018 0x740100 (htTree 0 p.nat) || lowerHit s 0x740020 0x740200 p.nat) =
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
/-- Allow the caller 1,000 cycles of the per-attempt glue. Charge the
final pack only once, on a successful return. -/
def attemptBlocks : Nat := 8129762
def attemptOwn : Nat := 912895067

theorem attempt_price : 130 * attemptBlocks + attemptOwn + 1000 = SG_TRY ∧
    130 * trBl 3 + trCyc 3 + msCyc 3 + 47000 + 80000 = SG_ONCE := by
  rw [tr_prices.2.2.2]
  decide +kernel

/-- The signer keeps the three selected heaps, sparse slots and top tree
across retries. Work memory may be recycled as soon as the attempt ends. -/
def SparseHtSignSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (n : Nat) (cache : PrefixCache), s.pc = SG_PC_ht_sign →
    RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 →
    SparseCacheAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) →
    StackSign s 640 → (s.getReg .x2).toNat ≤ RO_MS →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 → s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 →
    s.getReg .x20 = BitVec.ofNat 64 n → n ≤ REJ_CAP → Retry.PrefixAt s n cache → cache.banned gd.pos = false →
    SimRun signImage s (signAttemptS searchP (againU fullUP) seed t3 r gd cache)
      (attemptOwn + attemptBlocks + 80000) (fun t out c =>
      Ret s t callerClob [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640] ∧
      match out with
      | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c attemptOwn attemptBlocks
      | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (attemptOwn + 80000) attemptBlocks)

/-! ### Hybrid VM (`ColdSteps` / `HybRun`) safety helpers and lifted specs -/

theorem SparseCacheAt.of_memEqOutside {s t : MachineState} {t3 : Scheme.Top} {rs : List (Nat × Nat)}
    (h : SparseCacheAt s t3) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 0xde0000 ∨ 0xfcfb00 ≤ r.1) : SparseCacheAt t t3 :=
  h.frame fun a ha => hm a fun r hr => by
    rcases hdisj r hr with h1 | h2
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem SparseCacheAt.safe_addr {lf c k : Nat} (hl : lf < htN 3) (hc : c < htL 3) (hk : k < 7) :
    safeAccessValid (BitVec.ofNat 64 (SparseAt.addr lf c k)) 8 = true ∧
    safeAccessValid (BitVec.ofNat 64 (SparseAt.addr lf c k) + 8#64) 8 = true ∧
    safeAccessValid (BitVec.ofNat 64 (SparseAt.addr lf c k) + 16#64) 8 = true := by
  have hb := SparseAt.bounds hl hc hk
  have hmod := hb.1
  have hhi := hb.2.2.1
  have hvm : 0xfcfb00 ≤ VM_LO := by decide
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  refine ⟨safeAccessValid_of_nat _ 8 ?_ ?_ (Or.inl ?_),
    safeAccessValid_of_nat _ 8 ?_ ?_ (Or.inl ?_),
    safeAccessValid_of_nat _ 8 ?_ ?_ (Or.inl ?_)⟩ <;>
    (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem Retry.safe_base {i : Nat} (hi : i ≤ REJ_CAP) : Retry.base (i + 1) ≤ VM_LO := by
  have h := (Retry.record_room hi).2.2.2.2.2.2
  have hvm : 0xde0000 ≤ VM_LO := by decide
  omega

theorem Retry.safe_lower : 0x70000 ≤ VM_LO ∧ 0x750000 ≤ VM_LO := by decide

theorem Retry.safe_record_word {l i w : Nat} (hl : l < 3) (hi : i ≤ REJ_CAP) (hw : w < 1 + htL (l + 1)) :
    safeAccessValid (BitVec.ofNat 64 (Retry.recordAt l i + 8 * w)) 8 = true := by
  have hr := Retry.record_room hi
  have hbound : Retry.recordAt l i + 8 * (1 + htL (l + 1)) ≤ Retry.recordAt (l + 1) i := hr.2.2.2.2.1 l hl
  have htop : Retry.recordAt (l + 1) i ≤ Retry.recordAt 3 i := by
    unfold Retry.recordAt; omega
  have hle : Retry.recordAt 3 i ≤ 0xde0000 := le_trans hr.2.2.2.2.2.1 hr.2.2.2.2.2.2
  have hmod : Retry.recordAt l i % 8 = 0 := by unfold Retry.recordAt Retry.base; omega
  have hvm : 0xde0000 ≤ VM_LO := by decide
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  refine safeAccessValid_of_nat _ 8 ?_ ?_ (Or.inl ?_) <;>
    (simp only [BitVec.toNat_ofNat]; omega)

/-- Signer stack that clears both the persistent sparse cache and `[VM_LO, VM_HI)`. -/
def StackSignSafe (s : MachineState) (n : Nat) : Prop :=
  StackSign s n ∧ VM_HI + n ≤ (s.getReg .x2).toNat

theorem StackSignSafe.stackSign {s : MachineState} {n : Nat} (h : StackSignSafe s n) : StackSign s n := h.1
theorem StackSignSafe.stackMS {s : MachineState} {n : Nat} (h : StackSignSafe s n) : StackMS s n := h.1.1

theorem StackSignSafe.safe_slot {s : MachineState} {n N o : Nat} (h : StackSignSafe s n)
    (hsp : (s.getReg .x2).toNat = N + n) (hn8 : n % 8 = 0) (ho8 : o % 8 = 0) (ho : o + 8 ≤ n) :
    safeAccessValid (BitVec.ofNat 64 (N + o)) 8 = true := by
  have h8 := h.1.1.1
  have hhi := h.1.1.2.2
  have hlo := h.2
  have hmb : MEMORY_BYTES = 0x1000000 := rfl
  refine safeAccessValid_of_nat _ 8 ?_ ?_ (Or.inr ?_) <;>
    (simp only [BitVec.toNat_ofNat]; omega)

theorem StackSignSafe.ro_r0 {s : MachineState} {n : Nat}
    (hsp : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hn : n ≤ 0x1e000) :
    StackSignSafe s n := by
  have hto : (s.getReg .x2).toNat = RO_R0 := by rw [hsp]; decide
  refine ⟨⟨⟨by rw [hto]; decide, by rw [hto]; unfold MS_TAB_END RO_R0; omega,
    by rw [hto]; unfold RO_R0 MEMORY_BYTES; omega⟩,
    by rw [hto]; unfold RO_R0; omega⟩,
    by rw [hto]; unfold VM_HI RO_R0; omega⟩

/-- Hybrid VM budget constants for top-tree construction and `pack_sig`. -/
def TR_OWN_HYB3 : Nat := 112000000 + msCyc 3
def TR_STEPS_HYB3 : Nat := 114000000 + msCyc 3 + trBl 3
def ATT_PACK_HYB : Nat := 1680000

/-- Signer's initial top-tree call lifted to `HybRun` (parameterized by own cycles and step fuel). -/
def SparseTreeSpecHybAt (treeOwn treeSteps : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word), s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = (-1) → s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (Sparse.treeM searchP seed) treeSteps (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (0x70000, 0x87400), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c treeOwn (trBl 3) ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨p, r.2⟩)

abbrev SparseTreeSpecHyb : Prop := SparseTreeSpecHybAt TR_OWN_HYB3 TR_STEPS_HYB3

theorem SparseTreeSpecHybAt.mono {o1 o2 s1 s2 : Nat} (ho : o1 ≤ o2) (hs : s1 ≤ s2)
    (h : SparseTreeSpecHybAt o1 s1) : SparseTreeSpecHybAt o2 s2 :=
  fun s seed m tab hpc hm1 hm2 hm3 hm4 ht1 ht2 ht3 ht4 hsd hx2 h10 h11 h12 h13 h14 h15 h16 =>
    (h s seed m tab hpc hm1 hm2 hm3 hm4 ht1 ht2 ht3 ht4 hsd hx2 h10 h11 h12 h13 h14 h15 h16).conseq hs
      fun _ _ _ ⟨hret, ⟨hc1, hc2⟩, hout⟩ _ => ⟨hret, ⟨by omega, hc2⟩, hout⟩

/-- Per-attempt signing contract lifted to `HybRun` (parameterized by own/pack cycles and step fuel). -/
def SparseHtSignSpecHybAt (attOwn attPack attSteps : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (n : Nat) (cache : PrefixCache), s.pc = SG_PC_ht_sign →
    RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 →
    SparseCacheAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) →
    StackSignSafe s 640 → (s.getReg .x2).toNat ≤ RO_MS →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 → s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 →
    s.getReg .x20 = BitVec.ofNat 64 n → n ≤ REJ_CAP → Retry.PrefixAt s n cache → cache.banned gd.pos = false →
    HybRun s (signAttemptS searchP (againU fullUP) seed t3 r gd cache)
      attSteps (fun t out c =>
      Ret s t callerClob [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640] ∧
      match out with
      | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c attOwn attemptBlocks
      | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (attOwn + attPack) attemptBlocks)

abbrev SparseHtSignSpecHyb (attOwn attSteps : Nat) : Prop :=
  SparseHtSignSpecHybAt attOwn ATT_PACK_HYB attSteps

theorem SparseHtSignSpecHybAt.mono {o1 o2 p1 p2 s1 s2 : Nat} (ho : o1 ≤ o2) (hp : p1 ≤ p2) (hs : s1 ≤ s2)
    (h : SparseHtSignSpecHybAt o1 p1 s1) : SparseHtSignSpecHybAt o2 p2 s2 :=
  fun s seed t3 gd r n cache hpc hro htb hdg hsd ht3 hsc hdp hsp hms hr0 hr1 hcar h20 hn hpr hban =>
    (h s seed t3 gd r n cache hpc hro htb hdg hsd ht3 hsc hdp hsp hms hr0 hr1 hcar h20 hn hpr hban).conseq hs
      fun t out c ⟨hret, hout⟩ _ => ⟨hret, by
        cases out with
        | inl cache' => exact ⟨hout.1, hout.2.1, ⟨by have := hout.2.2.1; omega, hout.2.2.2⟩⟩
        | inr sig => exact ⟨hout.1, hout.2.1, ⟨by have := hout.2.2.1; omega, hout.2.2.2⟩⟩⟩


end ShrincsGolfCandidate.S2769.Machine
