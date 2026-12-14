import ShrincsGolfCandidate.Match.Machine.SignFold
import ShrincsGolfCandidate.Match.Machine.SgSearchFrame
import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly

/-!
# Native Hot Routine Specifications on `emuSignImage` (`SgNat.lean`)

Instantiates core hot native routines in `emuSignImage.code` (C4-Aligned):
- `srAt_nat`, `ms_spec_nat : MsSpec3 emuSignImage NAT_PC_ms_search` (same search body);
- `PC_NAT := 70`, `MS_CB_EXTRA := 4500000`, `MsUSpecNat`, `MsUFSpecNat`;
- `foldAt_nat`, `runFoldLow_nat`, `runFoldHigh_nat`, `foldBuf_nat`;
- `fieldAt_nat : FieldAt emuSignImage NAT_PC_mulmod`, `polyAt_nat`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.S2769.Machine.Sr.TopE
open ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### `ms_search` on `emuSignImage` (shared entry stores and two-word state clearing) -/

theorem srAt_nat : SrAt emuSignImage NAT_PC_ms_search :=
  ⟨codeAt_NAT_ms_go, SavedEntry.coreAt codeAt_NAT_ms_search, codeAt_NAT_ms_base, codeAt_NAT_ms_kids,
   codeAt_NAT_ms_hjoin, codeAt_NAT_ms_htip, codeAt_NAT_ms_append, .inr codeAt_NAT_ms_link,
   codeAt_NAT_ms_mark, .inr codeAt_NAT_ms_twins, codeAt_NAT_ms_pair, codeAt_NAT_ms_next_pair,
   codeAt_NAT_ms_read, .inr codeAt_NAT_hout_nodem, codeAt_NAT_hash_merge_m⟩

/-- Top-tree (`k = 3`) native `ms_search` on `emuSignImage`. -/
theorem ms_spec_nat : MsSpec3 emuSignImage NAT_PC_ms_search :=
  ms_core srAt_nat (SavedEntry.frameIn_sg codeAt_NAT_ms_search) (SavedEntry.frameOut_sg codeAt_NAT_ms_search) (batch_all srAt_nat (by decide)) pos40

/-! ### Offer-search interfaces on `emuSignImage` (`PC_NAT := 70`, `MS_CB_EXTRA := 4500000`) -/

def PC_NAT : Nat := 70
def MS_CB_EXTRA : Nat := 4500000

def MsUSpecNat : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
    s.pc = NAT_PC_ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 l ≤ MS_STATE →
    (∀ i, tip0 l ≤ i → i < 2 * tip0 l → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2) →
    StackMS s 192 → VM_HI + 192 ≤ (s.getReg .x2).toNat →
    UopsAt s → s.getMem SG_CB_REGS = 0#64 →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun emuSignImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard)) (fun u r cst =>
      Ret s u callerClob ((0xfd8208, 0xfd8320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

def MsUFSpecNat : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word),
    s.pc = NAT_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 u ≤ MS_STATE →
    (∀ i, tip0 u ≤ i → i < 2 * tip0 u → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2) →
    StackMS s 192 → VM_HI + 192 ≤ (s.getReg .x2).toNat →
    UopsAt s → s.getMem SG_CB_REGS = 0#64 →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun emuSignImage s (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard)) (fun t r cst =>
      Ret s t callerClob ((0xfd8208, 0xfd8320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! ### `FoldAt`, `runFoldLow`, `runFoldHigh`, `foldBuf`, `fieldAt` on `emuSignImage` -/

theorem foldAt_nat : SharedSign.Layout emuSignImage NAT_PC_run_fold NAT_PC_run_chain :=
  ⟨codeAt_NAT_run_fold, codeAt_NAT_foldTail, by decide, codeAt_NAT_run_chain, codeAt_NAT_worker⟩

theorem runFoldLow_nat : SharedSign.Low emuSignImage NAT_PC_run_fold :=
  SharedSign.runFoldLow_of foldAt_nat

theorem runFoldHigh_nat : SharedSign.NativeHigh emuSignImage NAT_PC_run_fold :=
  SharedSign.runFoldHigh_of foldAt_nat

private theorem mulmodC_eq_CODE : mulmodC = CODE_mulmod := by decide +kernel
private theorem coefsC_eq_CODE : nativeCoefs = NAT_CODE_coefs := by decide +kernel
private theorem saveTen_eq_CODE : treeSaveCode = NAT_CODE_saveTen := by decide +kernel
private theorem eNine_eq_CODE : (leafStartCode.drop 3).take 10 = NAT_CODE_eNine := by decide +kernel
private theorem seedInit_eq_CODE : treeSeedCode = (NAT_CODE_bbo.drop 39).take 12 := by decide +kernel

theorem fieldAt_nat : FieldAt emuSignImage NAT_PC_mulmod :=
  ⟨mulmodC_eq_CODE ▸ codeAt_NAT_mulmod,
   coefsC_eq_CODE ▸ (by simpa only [show NAT_PC_mulmod + FIELD_coefs = NAT_PC_coefs from by decide] using codeAt_NAT_coefs),
   rfl,
   saveTen_eq_CODE ▸ codeAt_NAT_saveTen,
   eNine_eq_CODE ▸ (by simpa only [show NAT_PC_eNine = 0x216c#64 from rfl] using codeAt_NAT_eNine),
   seedInit_eq_CODE ▸ (by simpa only [show (0x2784#64 : Word) + BitVec.ofNat 64 (4 * 39) = 0x2820#64 from by decide] using codeAt_NAT_bbo.piece 39 12 (by decide)),
   by simpa only [show NAT_PC_mulmod + FIELD_poly_at = NAT_PC_poly_at from by decide] using codeAt_NAT_poly_at⟩

end ShrincsGolfCandidate.S2769.Machine.SgNat
