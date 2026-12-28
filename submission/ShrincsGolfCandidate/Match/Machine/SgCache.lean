import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Machine.SparseAt
set_option debug.skipKernelTC true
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
def attemptBlocks : Nat := 8129762
def attemptOwn : Nat := 912895067
theorem attempt_price :
    SFit.layer 2 + SFit.layer 1 + SFit.layer 0 + SFit.few +
      SG_OFFERS * (130 + 104) + 4 * 14 * 13000 + 3000000 = SG_TRY ∧
    SFit.layer 3 + 1000000 + 130 + 51 = SG_ONCE := by
  constructor
  · unfold SG_TRY SFit.attempt SFit.offers SG_OFFERS
    rw [Nat.add_comm (mTop 2) (mTop 1), Nat.add_comm (mTop 1 + mTop 2) (mTop 0),
      ← Nat.add_assoc]
  · rfl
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
def gate : List (BitVec 32) := [0x00051863#32]
def fail : List (BitVec 32) := [0x00100513#32,0x00100293#32,0x00000073#32]
def args : List (BitVec 32) := [0x00060537#32,0x000205b7#32,0x00068637#32]
def setup : List (BitVec 32) := [0x00010337#32,0x000183b7#32,0x06838393#32]
def code := gate ++ (fail ++ (args ++ (moveCode ++ (setup ++ Sr.Packed.clearCode))))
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
theorem saved (hc : CodeAt im pc (args ++ (moveCode ++ (setup ++ Sr.Packed.clearCode))))
    (hp : s.pc = pc) {q : VT × VT} (h : PairAt s 0x60000 (htShape 3) q) :
    ∃ t, Steps im s 32813 32813 t ∧ t.pc = pc+56 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside frame s t ∧ PrefixAt t 0 {} ∧ PairAt t 0x20000 (htShape 3) q := by
  obtain ⟨a,c⟩ := Fold91.split_code hc
  obtain ⟨m,b⟩ := Fold91.split_code c
  let v := argsBlock.res.st.toState s (argsBlock.res.pc.eval s + (pc - 0x1000#64))
  have init : Steps im s 3 3 v := symRun_reloc argsBlock rfl a s hp trivial
  obtain ⟨u,run,pos,reg,mem,cp⟩ := move_run (s := v) (a := 0x60000) (b := 0x20000) (n := 4096)
    m (bv_reloc_pc0 pc 12) (by decide) rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨t,ut,last,sp,fr,empty⟩ := cleared b pos
  refine ⟨_,(init.trans run).trans ut,last.trans ?_,sp.trans (reg _ (by decide)),?_,empty,
    pair (a := 0x60000) (b := 0x20000) (by decide) ?_ h⟩
  · change pc+12+20+24 = pc+56
    rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  · intro a ha
    exact (fr a fun r hr => ha r (by rw [List.mem_singleton] at hr; exact List.mem_cons.mpr (.inl hr))).trans
      (mem a fun r hr => ha r (List.mem_cons_of_mem _ hr))
  · intro k hk
    change k < 4096 at hk
    exact (fr (w (0x20000+8*k)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (cp k hk)
open Starts (Parts)
open ShrincsGolfCandidate.S2795.Machine.Specs
variable {p : Parts} {sk : SecretKey} {msg : Message}
theorem inputs (h : p.Fits) (inp : p.Inputs s sk msg)
    (mem : ∀ a : Word, a.toNat < 80 ∨ 0xfa0000 ≤ a.toNat → t.getMem a = s.getMem a) :
    p.Inputs t sk msg := by
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  refine ⟨fun i hi => (mem _ ?_).trans (inp.1 i hi),fun i hi => (mem _ ?_).trans (inp.2.1 i hi),
    fun i hi => (mem _ ?_).trans (inp.2.2.1 i hi),
    inp.2.2.2.of_mem_ge (fun a ha => mem a (Or.inr ha))⟩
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
section SignVmGuest
open SignVmSafe
theorem turn_safe (hc : CodeAt im pc moveCode) (hp : s.pc = pc)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    {d : Nat} (z : s.getReg .x12 = w d) (aa : a%8 = 0) (ba : b%8 = 0)
    (len : a+8 ≤ d) (lo : d ≤ MEMORY_BYTES) (hi : b+8 ≤ MEMORY_BYTES)
    (ha_safe : a < VM_LO ∨ VM_HI ≤ a) (hb_safe : b < VM_LO ∨ VM_HI ≤ b) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = (if a+8 = d then pc+20 else pc) ∧
      t.getReg .x10 = w (a+8) ∧ t.getReg .x11 = w (b+8) ∧ cell t b = cell s a ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8)] s t := by
  have bound : MEMORY_BYTES = 2^24 := rfl
  have e : s.getReg .x10 + 8#64 = w (a+8) := by rw [x]; exact bv_ofNat_add _ 8
  have f : s.getReg .x11 + 8#64 = w (b+8) := by rw [y]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_safe_reloc moveBlock rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [obligsSafe,moveBlock.res,obligAllSafe,obligHoldsSafe,Addr.eval,E.eval,x,y,
      BitVec.add_zero]
    exact ⟨safeAccessValid_of_align8 ba (by omega) hb_safe,
      safeAccessValid_of_align8 aa (by omega) ha_safe⟩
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
theorem move_run_safe (hc : CodeAt im pc moveCode) (hp : s.pc = pc) (len : 0 < n)
    (x : s.getReg .x10 = w a) (y : s.getReg .x11 = w b)
    (z : s.getReg .x12 = w (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (sep : a+8*n ≤ b ∨ b+8*n ≤ a) (lo : a+8*n ≤ MEMORY_BYTES) (hi : b+8*n ≤ MEMORY_BYTES)
    (ha_safe : a+8*n ≤ VM_LO ∨ VM_HI ≤ a) (hb_safe : b+8*n ≤ VM_LO ∨ VM_HI ≤ b) :
    ∃ t, SafeSteps im s (5*n) (5*n) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8*n)] s t ∧ Copied s t a b n := by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩ := turn_safe hc hp x y z aa ba (by omega) lo (by omega)
      (by omega) (by omega)
    by_cases h : n = 0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩ := ih pos (by omega) src dst
      (by rw [reg _ (by decide),z]; congr 1; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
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
theorem save_retry_safe {i : Nat} {q : VT × VT} (hi : i ≤ REJ_CAP) (hl : l < 3)
    (hc : CodeAt im pc moveCode) (hp : s.pc = pc)
    (src : s.getReg .x10 = 0x60000) (dst : s.getReg .x11 = w (Retry.heap l i))
    (stop : s.getReg .x12 = w (0x60000+8*words l)) (h : PairAt s 0x60000 (htShape l) q) :
    ∃ t, SafeSteps im s (5*words l) (5*words l) t ∧ t.pc = pc+20 ∧
      RegsPreserved cl s t ∧ MemEqOutside [(Retry.heap l i,Retry.heap l i+8*words l)] s t ∧
      PairAt t (w (Retry.heap l i)) (htShape l) q := by
  obtain ⟨low,al,hnext,hrec,hmax⟩ := retry_room hi hl
  have bound : 0 < words l ∧ words l ≤ 8192 := by interval_cases l <;> decide
  have up : Retry.heap l i + 8*words l ≤ VM_LO := by
    change i ≤ 25 at hi
    unfold Retry.heap Retry.base SFit.retry VM_LO
    split_ifs <;> omega
  obtain ⟨t,run,pos,regs,fr,cp⟩ := move_run_safe (a := 0x60000) hc hp bound.1 src dst stop
    (by decide) al (Or.inl (by omega)) (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES VM_LO at *; omega)
    (Or.inl (by unfold VM_LO; omega)) (Or.inl up)
  exact ⟨_,run,pos,regs,fr,pair (by omega) cp h⟩
theorem clear_turn_safe (hc : CodeAt im pc Sr.Packed.clearCode) (s : MachineState) (hp : s.pc = pc)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (hl : a+8 ≤ z)
    (ha_safe : a < VM_LO ∨ VM_HI ≤ a)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = (if a+8 = z then pc + 12 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (a+8) ∧ RegsPreserved [.x6] s t ∧
      t.getMem (BitVec.ofNat 64 a) = 0 ∧
      ∀ p, p ≠ BitVec.ofNat 64 a → t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hv : safeAccessValid (s.getReg .x6) 8 = true := by
    rw [start]; exact safeAccessValid_of_align8 ha (by omega) ha_safe
  have e : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (a+8) := by rw [start]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_safe_reloc Sr.Packed.clearBlock (by decide) hc s hp ?_,?_,e,SymState.regsPreserved rfl s _,?_,?_⟩
  · simpa only [obligsSafe, Sr.Packed.clearBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BitVec.add_zero] using hv
  · simp only [SymState.toState_pc, Sr.Packed.clearBlock.res, E.eval, BinOp.eval, CmpOp.eval, e, stop]
    have iff : BitVec.ofNat 64 (a+8) = BitVec.ofNat 64 z ↔ a+8 = z := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [bne_iff_ne, ne_eq, iff]
    by_cases h : a+8 = z
    · rw [if_neg (by simp [h]), if_pos h]; exact bv_reloc_pc0 pc 12
    · rw [if_pos h, if_neg h]; simp
  · simp [SymState.toState_getMem,Sr.Packed.clearBlock.res,memEval,Addr.eval,E.eval,start]
  · intro p h
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv he
    simp only [Sr.Packed.clearBlock.res, List.mem_singleton] at he
    subst kv
    simpa only [Addr.eval, E.eval, start, BitVec.add_zero] using h
theorem clear_run_safe (hc : CodeAt im pc Sr.Packed.clearCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (len : a+8*n = z)
    (hz_safe : z ≤ VM_LO ∨ VM_HI ≤ a)
    (s : MachineState) (hp : s.pc = pc)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, SafeSteps im s (3*n) (3*n) t ∧ t.pc = pc + 12 ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x6] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a+8*i)) = 0) ∧
      MemEqOutside [(a,z)] s t := by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have hm : MEMORY_BYTES = 2^24 := rfl
    obtain ⟨u,run,pu,ru,gu,zero,mem⟩ := clear_turn_safe hc s hp a z ha hz (by omega) (by omega) start stop
    have away : ∀ p : Word, p.toNat < a ∨ z ≤ p.toNat → u.getMem p = s.getMem p := by
      intro p h; apply mem; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega
    by_cases h : n = 0
    · subst n
      have e : a+8 = z := by omega
      rw [if_pos e] at pu
      refine ⟨u, run, pu, by rw [ru,e], gu, ?_, fun p h => away p (h _ (List.mem_cons_self ..))⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact zero
    rw [if_neg (by omega)] at pu
    obtain ⟨v,r,p,g,keep,cl,out⟩ := ih (by omega) (a+8) (by omega) (by omega) (by omega) u pu ru
      ((gu _ (by decide)).trans stop)
    rw [show 3*(n+1) = 3+3*n by omega]
    refine ⟨v,run.trans r,p,g,gu.trans keep (by decide) (by decide),?_,?_⟩
    · rintro (_|i) hi
      · rw [out]; · exact zero
        simp only [List.mem_singleton, forall_eq, Nat.mul_zero, Nat.add_zero]
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · rw [show a+8*(i+1) = a+8+8*i by omega]; exact cl i (by omega)
    · intro p h
      have he : p.toNat < a ∨ z ≤ p.toNat := h _ (List.mem_cons_self ..)
      rw [out, away _ he]; simp only [List.mem_singleton, forall_eq]; omega
theorem dispatch_safe (hc : CodeAt im pc gate) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = (if s.getReg .x10 = 0 then pc+4 else pc+16) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_safe_reloc gateBlock rfl hc s hp trivial,?_,rfl,fun _ => rfl⟩
  simp only [SymState.toState_pc,gateBlock.res,E.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  change (if s.getReg .x10 = 0 then 4100#64 else 4112#64) + (pc - 4096#64) = _
  split
  · exact bv_reloc_pc0 pc 4
  · exact bv_reloc_pc0 pc 16
theorem failure_safe (hc : CodeAt im pc fail) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 2 2 t ∧ fetch im t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 := by
  have h := CodeAt.sub hc 0 2 (by decide)
  rw [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero _] at h
  refine ⟨_,symRun_safe_reloc failBlock rfl h s hp trivial,?_,rfl,rfl⟩
  exact (CodeAt.fetch_at hc 2 0x73#32 rfl _ (bv_reloc_pc0 pc 8)).trans decode_ecall
theorem cleared_safe (hc : CodeAt im pc (setup ++ Sr.Packed.clearCode)) (hp : s.pc = pc) :
    ∃ t, SafeSteps im s 12330 12330 t ∧ t.pc = pc+24 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(0x10000,0x18068)] s t ∧ PrefixAt t 0 {} := by
  obtain ⟨h,c⟩ := Fold91.split_code hc
  let u := setupBlock.res.st.toState s (setupBlock.res.pc.eval s + (pc - 0x1000#64))
  have start : SafeSteps im s 3 3 u := symRun_safe_reloc setupBlock rfl h s hp trivial
  obtain ⟨t,run,pos,_,reg,zero,mem⟩ := clear_run_safe c 4109 (by decide)
    0x10000 0x18068 (by decide) (by decide) rfl (Or.inl (by decide)) u (bv_reloc_pc0 pc 12) rfl rfl
  refine ⟨_,start.trans run,pos.trans (BitVec.add_assoc pc 12 12),reg _ (by decide),mem,?_⟩
  apply PrefixAt.empty
  · intro i hi; unfold Retry.bit cell; rw [zero _ (by omega)]; simp
  · intro i hi; unfold Retry.bit cell; rw [show 0x10040+8*(i/64) = 0x10000+8*(8+i/64) by omega,zero _ (by omega)]; simp
  · intro i hi; unfold cell; rw [show 0x18040+8*i = 0x10000+8*(4104+i) by omega]; exact zero _ (by omega)
theorem saved_safe (hc : CodeAt im pc (args ++ (moveCode ++ (setup ++ Sr.Packed.clearCode))))
    (hp : s.pc = pc) {q : VT × VT} (h : PairAt s 0x60000 (htShape 3) q) :
    ∃ t, SafeSteps im s 32813 32813 t ∧ t.pc = pc+56 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside frame s t ∧ PrefixAt t 0 {} ∧ PairAt t 0x20000 (htShape 3) q := by
  obtain ⟨a,c⟩ := Fold91.split_code hc
  obtain ⟨m,b⟩ := Fold91.split_code c
  let v := argsBlock.res.st.toState s (argsBlock.res.pc.eval s + (pc - 0x1000#64))
  have init : SafeSteps im s 3 3 v := symRun_safe_reloc argsBlock rfl a s hp trivial
  obtain ⟨u,run,pos,reg,mem,cp⟩ := move_run_safe (s := v) (a := 0x60000) (b := 0x20000) (n := 4096)
    m (bv_reloc_pc0 pc 12) (by decide) rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t,ut,last,sp,fr,empty⟩ := cleared_safe b pos
  refine ⟨_,(init.trans run).trans ut,last.trans ?_,sp.trans (reg _ (by decide)),?_,empty,
    pair (a := 0x60000) (b := 0x20000) (by decide) ?_ h⟩
  · change pc+12+20+24 = pc+56; rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  · intro a ha
    exact (fr a fun r hr => ha r (by rw [List.mem_singleton] at hr; exact List.mem_cons.mpr (.inl hr))).trans
      (mem a fun r hr => ha r (List.mem_cons_of_mem _ hr))
  · intro k hk
    change k < 4096 at hk
    exact (fr (w (0x20000+8*k)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; simp; omega)).trans (cp k hk)
end SignVmGuest
end ShrincsGolfCandidate.S2769.Machine.Survive.Release
