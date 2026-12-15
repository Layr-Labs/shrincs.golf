import ShrincsGolfCandidate.Match.Machine.SignFold
import ShrincsGolfCandidate.Match.Machine.SrchSite
import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
import ShrincsGolfCandidate.Match.Machine.SgNatTree

/-!
# Native Hot Routine Specifications on `emuSignImage` (`SgNat.lean`)

Instantiates core hot native routines in `emuSignImage.code` (C4-Aligned):
- `ms_spec_nat hs hn : MsSpec3 emuSignImage NAT_PC_ms_search` (898's search body, our frame);
- `PC_NAT`, `MS_CB_EXTRA`, `fOwnNat`, `MsUSpecNat`, `MsUFSpecNat` (898 shapes plus the VM frame);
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

/-! ### `ms_search` on `emuSignImage` (PR 898 port, SRCH unit)

The search body is 898's sign search (`SrAtSign emuSignImage sgB`, SR unit); the frame is ours (`NatSite`:
shared saves, two state words per iteration, 898's call into `ms_fix` for the clear bound). Unit D proves
both hypotheses for the final native layout. -/

/-- Top-tree (`k = 3`) native `ms_search` on `emuSignImage`. -/
theorem ms_spec_nat (hs : SrAtSign emuSignImage sgB) (hn : SavedEntry.NatSite emuSignImage) : MsSpec3 emuSignImage NAT_PC_ms_search :=
  ms_spec_sign_of hs (SavedEntry.frameIn_sg hn hs) (SavedEntry.frameOut_sg hn) le_rfl

/-- The same, with unit D's sites (`SrchSite`). -/
theorem ms_spec_natD : MsSpec3 emuSignImage NAT_PC_ms_search := ms_spec_nat srAt_nat natSite

/-! ### Offer-search interfaces on `emuSignImage` (898's `MsUSpec`/`MsUFSpec` plus the VM frame)

Differences from 898's statements: the native search (`NAT_PC_ms_search`, `emuSignImage`), the stack above the VM
(`VM_HI + 192 ≤ sp`), the uop table and the callback word (`UopsAt`, `SG_CB_REGS`), the callback registers in
the written ranges (`0xfd9208..0xfd9320`), and the cycle constants `PC_NAT`, `MS_CB_EXTRA` (cold `u_word`/`u_hit`
through the VM, `cWd = 370200` per refused word instead of 13900). -/

/-- Own cycles allotted per offer of a native search: 58 used by the offer itself, 18 spare for the merges and the
    tip rows (`USearch.extra` / `allowance` check the spare per table; PR 898 port, TOP-C: was 100). -/
def PC_NAT : Nat := 76
def MS_CB_EXTRA : Nat := 5200000

def MsUSpecNat : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List (List Node)) (m tab heap : Word),
    s.pc = NAT_PC_ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES →
    heap = ADDR_HT_HEAP → EndsAt s l nds →
    StackMS s 192 → VM_HI + 192 ≤ (s.getReg .x2).toNat →
    UopsAt s → s.getMem SG_CB_REGS = 0#64 →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun emuSignImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l))) (fun u r cst =>
      Ret s u callerClob ((0xfd9208, 0xfd9320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 192]) ∧
      Cost cst (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l) (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-- Own cycles of the few-time search on `emuSignImage`. -/
def fOwnNat : Nat := msCyc 4 + 40 * 17280 + MS_CB_EXTRA + PC_NAT * mTop 4

def MsUFSpecNat : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (ds : List Nat) (m tab heap : Word),
    s.pc = NAT_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount u ≤ MEMORY_BYTES →
    heap = 0xb0000#64 →
    (∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0)) →
    (∀ i < tip0 u, NodeAt s (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
      NodeAt s (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2) →
    StackMS s 192 → VM_HI + 192 ≤ (s.getReg .x2).toNat →
    UopsAt s → s.getMem SG_CB_REGS = 0#64 →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun emuSignImage s (fullUP (upCtx (ftsCtx pos tops ds) (u + 2) 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) (u + 2))
      (fOwnNat + fCost u) (fun t r cst =>
      Ret s t callerClob ((0xfd9208, 0xfd9320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, RETRY_END), (0x640000, 0x740000), stk s 192]) ∧
      Cost cst fOwnNat (fCost u) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairFAt t heap u p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! `foldAt_nat`, `runFoldLow_nat`, `runFoldHigh_nat` moved to `SgNatTree.lean` (LEAF). -/

/-! `fieldAt_nat` (restored by FTS-N2: `nativeCoefs` words 3 and 75 now equal unit A's `NAT_CODE_coefs`; the fixed
addresses 0x1fd8 (coefs), 0x2778 (saveTen), 0x216c (eNine), 0x281c (bbo word 39) are unchanged in A's layout). -/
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
   seedInit_eq_CODE ▸ (by simpa only [show (0x2780#64 : Word) + BitVec.ofNat 64 (4 * 39) = 0x281c#64 from by decide] using codeAt_NAT_bbo.piece 39 12 (by decide)),
   by simpa only [show NAT_PC_mulmod + FIELD_poly_at = NAT_PC_poly_at from by decide] using codeAt_NAT_poly_at⟩


end ShrincsGolfCandidate.S2769.Machine.SgNat
