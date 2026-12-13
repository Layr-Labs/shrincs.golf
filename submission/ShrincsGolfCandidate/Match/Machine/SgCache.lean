import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.SparseAt
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb

/-! # Checkpoints preserved between the top tree and each signing attempt (Hybrid VM) -/
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000

def TR_CYC_HYB3 : Nat := 112000000
def TR_STEPS_HYB3 : Nat := 114000000 + msCyc 3 + trBl 3
def HS_OWN_HYB : Nat := 471400000
def HS_CYC_HYB : Nat := HS_OWN_HYB + msCyc 0 + msCyc 1 + msCyc 2
def HS_STEPS_HYB : Nat := HS_CYC_HYB + HS_BL

structure SparseCacheAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  range : SgTop.CacheRange t3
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

/-- Signer's initial call with the top heap, no opening and tree index zero (Hybrid VM). -/
def SparseTreeSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word), s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = optR none → s.getReg .x14 = optR none → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (Sparse.treeM searchP seed) TR_STEPS_HYB3 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c (TR_CYC_HYB3 + msCyc 3) (trBl 3) ∧ LeavesAt t ADDR_L3_HEAP 3 r.1.nds ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds, p, r.2⟩)

def SparseHtSignSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (s0 : Pre) (d0 : List Nat) (msg : Node × Node), s.pc = SG_PC_ht_sign → RodataAt s → MsTabs s →
    DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 → SparseCacheAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) → StackMS s 528 → 0xfcfb00 + 528 ≤ (s.getReg .x2).toNat → (s.getReg .x2).toNat ≤ RO_MS →
    s0.lf = gd.pos.leafAt 0 ^^^ 1 → InLeaf 0 s0.nd → NodeAt s ADDR_AUTH0 s0.nd → CoefAt s 0x6400#64 s0.coefs → WDigs s d0 (htL 0) → (∀ c, d0.getD c 0 < htW 0) →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 → InMerkle msg.1 → InMerkle msg.2 →
    HybRun s (signLayers60S (againU fullUP) seed t3 gd.pos s0 d0 msg) HS_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20, 0x1a40),
        (slotA 47, slotA 133), (mnodeA gd.pos.uLog, mnodeA 37), (0x4000, 0x41a0), (0x5c00, 0x6328), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 0xb8), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), stk s 528] ∧
      Cost c HS_CYC_HYB HS_BL ∧
      match r with
      | .inl k => k < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 k
      | .inr os => t.getReg .x10 = -1 ∧ os.length = 4 ∧ ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩))

end ShrincsGolfCandidate.S2769.Machine
