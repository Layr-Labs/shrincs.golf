import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.HybridSafe

set_option Elab.async false

/-! # Hybrid-VM statements of PR 898's signer composition (unit HT-3)

898's signer is `sign_ok sparseTree_spec mainCode htSign_spec` with
- `SparseTreeSpec` (SgCache): the top tree and its sparse checkpoints, once per signature;
- `SparseHtSignSpec` (SgCache): one attempt of `ht_sign` with the retry cache (screen, lookup, descend, commit,
  publish, fail), from entry to the restoring return (it absorbs our old `hs_pre0` / `Pre0SpecHyb`).

Here both are restated with `HybRun` (the Hybrid VM run on `emuSignImage`) in place of `SimRun signImage`.
`SparseTreeSpecHyb` is proved in `SparseTree.lean` (`sparseTree_spec`). `SparseHtSignSpecHyb K P B` takes its
budget as arguments: the proof (`SparseAttempt.htSign_spec`) fixes them. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

/-- Own cycles (beyond the oracle price of each block) of the cold top tree: LEAF's `guest_ht_tree_3` budget with
    `coldMs3`'s `K3Cold` (`SparseTree.sparse_budget` checks the match). -/
def SPARSE_CYC_HYB : Nat := 600 + 35 * 2744880 + 120 + ((msCyc 3 + (htShape 3).hard + 60) + 390)
/-- Blocks of the cold top tree. -/
def SPARSE_BL_HYB : Nat := 35 * 11101 + (htShape 3).hard

/-- **898's `SparseTreeSpec` under the Hybrid VM.** Hypotheses are 898's verbatim; the run is a `HybRun` with
    `Cost c SPARSE_CYC_HYB SPARSE_BL_HYB` (the step bound is `SPARSE_CYC_HYB`, as in every `GuestRun`). -/
def SparseTreeSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (m tab : Word), s.pc = SG_PC_ht_tree →
    MetaAt s m 3 → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    SkSeedInMem s seed → s.getReg .x2 = BitVec.ofNat 64 RO_R0 →
    s.getReg .x10 = 3#64 → s.getReg .x11 = 0#64 → s.getReg .x12 = ADDR_L3_HEAP →
    s.getReg .x13 = (-1) → s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (Sparse.treeM searchP seed) SPARSE_CYC_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (0x70000, 0x87400), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk s 272] ∧
      Cost c SPARSE_CYC_HYB SPARSE_BL_HYB ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt t ⟨p, r.2⟩)

/-- **898's `SparseHtSignSpec` under the Hybrid VM**, with own cycles `K` and blocks `B` per attempt (898: `attemptOwn`,
    `attemptBlocks`); the successful pack is charged `P` more (898: `80000`). Hypotheses are 898's verbatim
    (`StackSign s 640` implies `VM_HI + 640 ≤ sp`). `htSign_spec` (SparseAttempt) proves it for
    `K = ATT_K KB`, `P = ATT_P`, `B = ATT_B BB` from FTS-G's `HtS.Offer.ColdBgsSpec KB BB`. -/
def SparseHtSignSpecHyb (K P B : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (n : Nat) (cache : PrefixCache), s.pc = SG_PC_ht_sign →
    RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 →
    SparseCacheAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) →
    StackSign s 640 → (s.getReg .x2).toNat ≤ RO_MS →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 → s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 →
    s.getReg .x20 = BitVec.ofNat 64 n → n ≤ REJ_CAP → Retry.PrefixAt s n cache → cache.banned gd.pos = false →
    HybRun s (signAttemptS searchP (againU fullUP) seed t3 r gd cache) (K + B + P) (fun t out c =>
      Ret s t callerClob [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640] ∧
      match out with
      | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c K B
      | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (K + P) B)

end ShrincsGolfCandidate.S2769.Machine
