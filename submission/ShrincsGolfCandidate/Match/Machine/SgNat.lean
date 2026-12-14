import ShrincsGolfCandidate.Match.Machine.SignFold
import ShrincsGolfCandidate.Match.Machine.SgSearchFrame
import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldCoef
import ShrincsGolfCandidate.Match.Machine.Hash

/-!
# Native Hot Routine & Custom VM Specifications on `emuSignImage` (`SgNat.lean`)

Instantiates core hot native routines and custom VM helpers on `emuSignImage`:
- `srAt_nat`, `ms_spec_nat : MsSpec3 emuSignImage NAT_PC_ms_search`;
- `PC_NAT := 70`, `MS_CB_EXTRA := 4500000`, `MsUSpecNat`, `MsUFSpecNat`;
- `foldAt_nat`, `runFoldLow_nat`, `runFoldHigh_nat`;
- `vm_saveTen_run`, `vm_cf_exit_run` (shared VM prologue/epilogue in `VM_CODE_sgMerge1`);
- `hyb_dbl_exit`, `hyb_hout_c7`, `hyb_hash_merge_m`;
- `hyb_poly_at` (native `NAT_CODE_poly_at`), `hyb_cf_digs_nat` (native `NAT_CODE_cf_digs_nat`);
- `hyb_coefs_nat` (custom VM `VM_CODE_coefs` + native `cf_digs_nat`);
- `hyb_run_fold_low`, `hyb_run_fold_high`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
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
set_option maxHeartbeats 1200000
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

/-! ### `mulmodC` equivalence -/

private theorem mulmodC_eq_CODE : mulmodC = CODE_mulmod := by decide +kernel

/-! ### Universal `HybRun` native-call bridges for Guest VM tree routines -/

private theorem natExitClob_sub : ∀ r ∈ natExitClob, r ∈ natEntryRegs := by decide

theorem natPostGuest_ret' {h0 h_nat h_ret g : MachineState} {clob : List Reg} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatches h0 g)
    (hregs : ∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hret_mem : MemEqOutside rs h_nat h_ret) :
    Ret g (natPostGuest g h_ret) clob rs := by
  refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
  · by_cases hcl : r ∈ natExitClob
    · rw [natPostGuest_getReg_clob hcl, hret_regs r hr, hregs r (natExitClob_sub r hcl)]
    · exact natPostGuest_getReg_keep hcl
  · by_cases hsa : SafeWord a
    · rw [natPostGuest_getMem_safe hsa, hret_mem a ha, hmem a, hm0.memH a hsa]
    · exact natPostGuest_getMem_unsafe hsa

theorem memEqOutside_vm_safe' {h_nat h_ret : MachineState} {rs : List (Nat × Nat)}
    (hmem : MemEqOutside rs h_nat h_ret)
    (hdisj : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) :
    ∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a := fun a hns => by
  unfold SafeWord at hns
  apply hmem a
  intro r hr
  rcases hdisj r hr with h1 | h2
  · right; omega
  · left; omega

theorem vm_regs_of_ret' {h_nat h_ret : MachineState} {clob : List Reg}
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hcl : ∀ r ∈ clob, r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x20)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_HANDLERS_BASE) :
    h_ret.getReg .x8 = 0xfce000#64 ∧ h_ret.getReg .x9 = SG_VM_REGS ∧
    h_ret.getReg .x20 = SG_PC_HANDLERS_BASE :=
  ⟨(hret_regs .x8 fun h => (hcl .x8 h).1 rfl).trans hs0,
   (hret_regs .x9 fun h => (hcl .x9 h).2.1 rfl).trans hs1,
   (hret_regs .x20 fun h => (hcl .x20 h).2.2 rfl).trans hs4⟩

theorem h_nat_mem_safe' {h0 h_nat g : MachineState} (hm0 : SgHostMatches h0 g)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a) {a : Word} (ha : SafeWord a) :
    h_nat.getMem a = g.getMem a := (hmem a).trans (hm0.memH a ha)

theorem nodeAt_safe' {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

theorem coefAt_safe' {s t : MachineState} {a : Word} {cs : List Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : CBuf a) (hcs : CoefAt s a cs) : CoefAt t a cs := by
  have halo : a.toNat ≤ 0x6400 := by rcases ha with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, ?_⟩
  · apply nodeAt_safe' hmem _ (hcs.mem i hi)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega
  · have hsf : SafeWord (a + 800#64) := Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega)
    exact (hmem _ hsf).trans hcs.last

theorem endsIn_safe' {s t : MachineState} {l : Nat} {es : List Node} (hl : l < 4)
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (h24 : t.getReg .x24 = s.getReg .x24)
    (h : EndsIn s l es) : EndsIn t l es := by
  have hM : 2 * ShrincsGolfCandidate.S2769.Fold.foldM l ≤ 20 := by interval_cases l <;> decide
  refine ⟨fun i hi => ⟨?_, ?_⟩, h24.trans h.hi⟩
  · exact (hmem _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (h.mem i hi).1
  · exact (hmem _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (h.mem i hi).2

theorem pairBlk_safe' {s t : MachineState} {l tree : Nat} {es : List Node} (hl : l < 4)
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (h : PairBlk s l tree es) : PairBlk t l tree es := fun p hp => by
  have hM : ShrincsGolfCandidate.S2769.Fold.foldM l ≤ 10 := by interval_cases l <;> decide
  have k : ∀ z < 72, t.getMem (BitVec.ofNat 64 (pairA p + z)) = s.getMem (BitVec.ofNat 64 (pairA p + z)) := fun z hz =>
    hmem _ (Or.inl (by unfold pairA VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  have k0 := k 0 (by omega); rw [Nat.add_zero] at k0
  rw [k0, k 16 (by omega), k 40 (by omega), k 48 (by omega), k 56 (by omega), k 64 (by omega)]
  exact h p hp

private theorem safe8_nat {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) (hs : a + 8 ≤ VM_LO ∨ VM_HI ≤ a) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_nat _ 8
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact hhi)
    (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; exact h8)
    (by unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]; omega)

/-! ### Shared VM prologue/epilogue helpers (`vm_saveTen` @ `0x42b8`, `cf_exit` @ `0x42a8`) -/

private abbrev m1Cut (off n : Nat) := (VM_CODE_sgMerge1.drop off).take n

shrincs_block vmSaveTenBlk := symRun {} (m1Cut 105 11) 0x42b8#64 20
shrincs_block vmCfPopBlk := symRun {} (m1Cut 101 1) 0x42a8#64 10
shrincs_block vmLeafReloadBlk := symRun {} (m1Cut 116 10) 0x42e4#64 20
shrincs_block vmCfRetBlk := symRun {} (m1Cut 102 3) 0x42ac#64 10

/-- Shared VM `vm_saveTen` (`0x42b8`, `11w`): stores `x1, x8, x9, x18..x24` at `[q, q+80)`, returns via `x5`. -/
theorem vm_saveTen_run {s : MachineState} {q : Nat} (hpc : s.pc = 0x42b8#64)
    (hq8 : q % 8 = 0) (hqlo : VM_HI ≤ q) (hqhi : q + 80 ≤ MEMORY_BYTES)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) :
    ∃ t, VmSteps s 11 11 t ∧ t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧ MemEqOutside [(q, q + 80)] s t ∧
      (t.getMem (BitVec.ofNat 64 q) = s.getReg .x1 ∧
       t.getMem (BitVec.ofNat 64 (q + 8)) = s.getReg .x8 ∧
       t.getMem (BitVec.ofNat 64 (q + 16)) = s.getReg .x9 ∧
       t.getMem (BitVec.ofNat 64 (q + 24)) = s.getReg .x18 ∧
       t.getMem (BitVec.ofNat 64 (q + 32)) = s.getReg .x19 ∧
       t.getMem (BitVec.ofNat 64 (q + 40)) = s.getReg .x20 ∧
       t.getMem (BitVec.ofNat 64 (q + 48)) = s.getReg .x21 ∧
       t.getMem (BitVec.ofNat 64 (q + 56)) = s.getReg .x22 ∧
       t.getMem (BitVec.ofNat 64 (q + 64)) = s.getReg .x23 ∧
       t.getMem (BitVec.ofNat 64 (q + 72)) = s.getReg .x24) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvm : VmCodeAt 0x42b8#64 (m1Cut 105 11) := by
    have h := vmCodeAt_sgMerge1.sub 105 11 (by decide +kernel)
    rwa [show (0x4114#64 : Word) + BitVec.ofNat 64 (4 * 105) = 0x42b8#64 from by decide] at h
  have st := symRun_vm_sound vmSaveTenBlk hvm s hpc (by
    simp only [Result.obligsSafe, vmSaveTenBlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h2, BitVec.add_zero, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact safe8_nat (by omega) (by omega) (Or.inr (by omega)))
  have hne : ∀ a b : Nat, a < 80 → b < 80 → a ≠ b → BitVec.ofNat 64 (q + a) ≠ BitVec.ofNat 64 (q + b) := fun a b ha hb hneq heq => by
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hmem : ∀ a, (vmSaveTenBlk.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (q + 72) then s.getReg .x24
      else if a = BitVec.ofNat 64 (q + 64) then s.getReg .x23
      else if a = BitVec.ofNat 64 (q + 56) then s.getReg .x22
      else if a = BitVec.ofNat 64 (q + 48) then s.getReg .x21
      else if a = BitVec.ofNat 64 (q + 40) then s.getReg .x20
      else if a = BitVec.ofNat 64 (q + 32) then s.getReg .x19
      else if a = BitVec.ofNat 64 (q + 24) then s.getReg .x18
      else if a = BitVec.ofNat 64 (q + 16) then s.getReg .x9
      else if a = BitVec.ofNat 64 (q + 8) then s.getReg .x8
      else if a = BitVec.ofNat 64 (q + 0) then s.getReg .x1
      else s.getMem a := fun a => by
    simp only [Result.toState_getMem, vmSaveTenBlk.res, memEval, Addr.eval, E.eval, RegFile.get, h2, bv_ofNat_add, BitVec.add_zero, Nat.add_zero]
  refine ⟨_, st, rfl, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ha0 := ha _ (List.mem_singleton_self _)
    have hna : ∀ k < 80, a ≠ BitVec.ofNat 64 (q + k) := fun k hk eq => by
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at ha0; simp only at ha0; omega
    rw [hmem]
    repeat' rw [if_neg (hna _ (by decide))]
  all_goals
    try rw [show BitVec.ofNat 64 q = BitVec.ofNat 64 (q + 0) from rfl]
    rw [hmem]
    repeat first | (rw [if_pos rfl]) | rw [if_neg (hne _ _ (by decide) (by decide) (by decide))]

/-- Shared VM `vm_leafReload` (`0x42e4`, `10w`): restores `x1, x8, x9, x18..x22, x24` from `[q, q+80)`, returns via `x5`. -/
theorem vm_leafReload_run {s0 s : MachineState} {q : Nat} (hpc : s.pc = 0x42e4#64)
    (hq8 : q % 8 = 0) (hqlo : VM_HI ≤ q) (hqhi : q + 80 ≤ MEMORY_BYTES)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q)
    (hS : s.getMem (BitVec.ofNat 64 q) = s0.getReg .x1 ∧
          s.getMem (BitVec.ofNat 64 (q + 8)) = s0.getReg .x8 ∧
          s.getMem (BitVec.ofNat 64 (q + 16)) = s0.getReg .x9 ∧
          s.getMem (BitVec.ofNat 64 (q + 24)) = s0.getReg .x18 ∧
          s.getMem (BitVec.ofNat 64 (q + 32)) = s0.getReg .x19 ∧
          s.getMem (BitVec.ofNat 64 (q + 40)) = s0.getReg .x20 ∧
          s.getMem (BitVec.ofNat 64 (q + 48)) = s0.getReg .x21 ∧
          s.getMem (BitVec.ofNat 64 (q + 56)) = s0.getReg .x22 ∧
          s.getMem (BitVec.ofNat 64 (q + 72)) = s0.getReg .x24) :
    ∃ t, VmSteps s 10 10 t ∧ t.pc = s.getReg .x5 &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] s t ∧
      (∀ r ∈ [Reg.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24], t.getReg r = s0.getReg r) ∧
      ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w24⟩ := hS
  have hvm : VmCodeAt 0x42e4#64 (m1Cut 116 10) := by
    have h := vmCodeAt_sgMerge1.sub 116 10 (by decide +kernel)
    rwa [show (0x4114#64 : Word) + BitVec.ofNat 64 (4 * 116) = 0x42e4#64 from by decide] at h
  have st := symRun_vm_sound vmLeafReloadBlk hvm s hpc (by
    simp only [Result.obligsSafe, vmLeafReloadBlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h2, BitVec.add_zero, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact safe8_nat (by omega) (by omega) (Or.inr (by omega)))
  refine ⟨vmLeafReloadBlk.res.toState s, st, rfl, SymState.regsPreserved rfl s _, ?_, fun _ => rfl⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Result.toState_getReg, vmLeafReloadBlk.res, RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_zero, bv_ofNat_add,
      w1, w8, w9, w18, w19, w20, w21, w22, w24]

/-- Shared VM `cf_exit` (`0x42a8` → `vm_leafReload` `0x42e4` → `0x42ac`, `14w`): restores `x1, x2, x8, x9, x18..x24` and returns. -/
theorem vm_cf_exit_run {s0 s : MachineState} {q : Nat} (hpc : s.pc = 0x42a8#64)
    (hq8 : q % 8 = 0) (hqlo : VM_HI ≤ q) (hqhi : q + 80 ≤ MEMORY_BYTES)
    (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (q + 80))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q)
    (hS : s.getMem (BitVec.ofNat 64 q) = s0.getReg .x1 ∧
          s.getMem (BitVec.ofNat 64 (q + 8)) = s0.getReg .x8 ∧
          s.getMem (BitVec.ofNat 64 (q + 16)) = s0.getReg .x9 ∧
          s.getMem (BitVec.ofNat 64 (q + 24)) = s0.getReg .x18 ∧
          s.getMem (BitVec.ofNat 64 (q + 32)) = s0.getReg .x19 ∧
          s.getMem (BitVec.ofNat 64 (q + 40)) = s0.getReg .x20 ∧
          s.getMem (BitVec.ofNat 64 (q + 48)) = s0.getReg .x21 ∧
          s.getMem (BitVec.ofNat 64 (q + 56)) = s0.getReg .x22 ∧
          s.getMem (BitVec.ofNat 64 (q + 64)) = s0.getReg .x23 ∧
          s.getMem (BitVec.ofNat 64 (q + 72)) = s0.getReg .x24) :
    ∃ t, VmSteps s 14 14 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧
      ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨w1, w8, w9, w18, w19, w20, w21, w22, w23, w24⟩ := hS
  have hvm1 : VmCodeAt 0x42a8#64 (m1Cut 101 1) := by
    have h := vmCodeAt_sgMerge1.sub 101 1 (by decide +kernel)
    rwa [show (0x4114#64 : Word) + BitVec.ofNat 64 (4 * 101) = 0x42a8#64 from by decide] at h
  have hvm2 : VmCodeAt 0x42e4#64 (m1Cut 116 10) := by
    have h := vmCodeAt_sgMerge1.sub 116 10 (by decide +kernel)
    rwa [show (0x4114#64 : Word) + BitVec.ofNat 64 (4 * 116) = 0x42e4#64 from by decide] at h
  have hvm3 : VmCodeAt 0x42ac#64 (m1Cut 102 3) := by
    have h := vmCodeAt_sgMerge1.sub 102 3 (by decide +kernel)
    rwa [show (0x4114#64 : Word) + BitVec.ofNat 64 (4 * 102) = 0x42ac#64 from by decide] at h
  have st1 := symRun_vm_sound vmCfPopBlk hvm1 s hpc trivial
  set u := vmCfPopBlk.res.toState s with hu
  have hu2 : u.getReg .x2 = BitVec.ofNat 64 q := h2
  have hum : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have st2 := symRun_vm_sound vmLeafReloadBlk hvm2 u rfl (by
    simp only [Result.obligsSafe, vmLeafReloadBlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2, BitVec.add_zero, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact safe8_nat (by omega) (by omega) (Or.inr (by omega)))
  set v := vmLeafReloadBlk.res.toState u with hv
  have hv2 : v.getReg .x2 = BitVec.ofNat 64 q := hu2
  have hvm_eq : ∀ a, v.getMem a = s.getMem a := fun _ => rfl
  have hvr : RegsPreserved [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] u v := SymState.regsPreserved rfl u _
  have hvp : v.pc = 0x42ac#64 := by
    simp only [hv, hu, Result.toState_pc, Result.toState_getReg, vmLeafReloadBlk.res, vmCfPopBlk.res, E.eval, RegFile.get, BinOp.eval]; decide
  have st3 := symRun_vm_sound vmCfRetBlk hvm3 v hvp (by
    simp only [Result.obligsSafe, vmCfRetBlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hv2, bv_ofNat_add]
    exact safe8_nat (by omega) (by omega) (Or.inr (by omega)))
  set t := vmCfRetBlk.res.toState v with ht
  have htr : RegsPreserved [.x2, .x23] v t := SymState.regsPreserved rfl v _
  have hvals : ∀ r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ht, hv, hu, Result.toState_getReg, Result.toState_getMem, vmCfRetBlk.res, vmLeafReloadBlk.res, vmCfPopBlk.res,
        memEval, RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_zero, bv_ofNat_add,
        w1, w8, w9, w18, w19, w20, w21, w22, w23, w24, hsp0]
  refine ⟨t, (st1.trans st2).trans st3, ?_, ?_, hvals, fun _ => rfl⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [hvals .x1 (by decide)]
  · exact (hur.trans hvr (c := [.x5, .x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]) (by decide) (by decide)).trans
      htr (fun _ h => h) (by decide)

/-! ### Native hot bridges for `dblExit`, `hout_c7`, `hash_merge_m` -/

shrincs_block dblExBlk := symRun {} NAT_CODE_dblExit 0x1d7c#64 8

/-- Native `dblExit` (`idx 863 -> 0x1d7c`): sets `x7 = 9`, jumps to `hout_nodem + 4`, returns via `x1`. -/
theorem hyb_dbl_exit (g : MachineState) (hpc : g.pc = 0x1d7c#64)
    (h12 : g.getReg .x12 = ADDR_HOUT) (ans : BitVec 256)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) (42 + 14 + 18) (fun u _ c =>
      Ret g u S2795.Machine.LeafHashSpecs.houtNodeC1Clob [] ∧
      u.getReg .x10 = ans.extractLsb' 0 64 ∧
      u.getReg .x11 = (((ans.extractLsb' 64 64) <<< 9) >>> 9) ||| ((rv64_remu (ans.extractLsb' 128 64) 135#64) <<< 55) ∧
      u.getReg .x12 = (rv64_remu (ans.extractLsb' 128 64) 135#64) >>> 9 ∧
      Cost c 77 0) :=
  HybRun.of_nat_steps (idx := 863) (npc := NAT_PC_dblExit) (k := 14) (cyc := 17)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0_h hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have st1 := symRun_sound dblExBlk codeAt_NAT_dblExit h_nat hnpc trivial
      set u1 := dblExBlk.res.toState h_nat
      have hu1_r : RegsPreserved [.x7] h_nat u1 := SymState.regsPreserved rfl h_nat _
      have hu1_m : ∀ a, u1.getMem a = h_nat.getMem a := fun _ => rfl
      have hsf0 : SafeWord ADDR_HOUT := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      have hsf8 : SafeWord (ADDR_HOUT + 8#64) := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      have hsf16 : SafeWord (ADDR_HOUT + 16#64) := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      obtain ⟨h_ret, st2, hp_ret, h10, h11, h12', hr2, hm2⟩ :=
        SignOut.houtCore_spec codeAt_NAT_hout_nodem u1 rfl
          ((hu1_r .x12 (by decide)).trans ((hregs .x12 (by decide)).trans h12)) 9 rfl ans
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf0).trans hm0))
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf8).trans hm8))
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf16).trans hm16))
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp_ret.trans (by rw [hu1_r .x1 (by decide), hx1]; decide)
      have hreg_all : RegsPreserved S2795.Machine.LeafHashSpecs.houtNodeC1Clob h_nat h_ret :=
        hu1_r.trans hr2 (by decide) (fun _ h => h)
      have hmem_all : MemEqOutside [] h_nat h_ret := fun a _ => (hm2 a).trans (hu1_m a)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hreg_all (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hmem_all (by simp)
      refine ⟨h_ret, 14, 17, le_rfl, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret' hm0_h hregs hmem hreg_all hmem_all,
         (natPostGuest_getReg_clob (by decide)).trans h10,
         (natPostGuest_getReg_clob (by decide)).trans h11,
         (natPostGuest_getReg_clob (by decide)).trans h12',
         ⟨by simp; omega, Nat.zero_le _⟩⟩⟩

shrincs_block houtC7Blk := symRun {} NAT_CODE_hout_c7 NAT_PC_hout_c7 8

/-- Native `hout_c7` (`idx 3386`, guest PC `0x44e8` → `NAT_PC_hout_c7 = 0x1c54`):
    sets `x7 = 7`, jumps to `hout_nodem + 4`, returns `chainNodeOf ans` in `(x10, x11, x12)`. -/
theorem hyb_hout_c7 (g : MachineState) (hpc : g.pc = 0x44e8#64)
    (h12 : g.getReg .x12 = ADDR_HOUT) (ans : BitVec 256)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) (42 + 14 + 18) (fun u _ c =>
      Ret g u callerClob [] ∧ NodeRegs u .x10 .x11 .x12 (chainNodeOf ans) ∧ Cost c 67 0) :=
  HybRun.of_nat_steps (idx := 3386) (npc := NAT_PC_hout_c7) (k := 14) (cyc := 17)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0_h hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have st1 := symRun_sound houtC7Blk codeAt_NAT_hout_c7 h_nat hnpc trivial
      set u1 := houtC7Blk.res.toState h_nat
      have hu1_r : RegsPreserved [.x7] h_nat u1 := SymState.regsPreserved rfl h_nat _
      have hu1_m : ∀ a, u1.getMem a = h_nat.getMem a := fun _ => rfl
      have hsf0 : SafeWord ADDR_HOUT := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      have hsf8 : SafeWord (ADDR_HOUT + 8#64) := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      have hsf16 : SafeWord (ADDR_HOUT + 16#64) := Or.inl (by unfold ADDR_HOUT VM_LO; decide)
      obtain ⟨h_ret, st2, hp_ret, h10, h11, h12', hr2, hm2⟩ :=
        SignOut.houtCore_chain_spec codeAt_NAT_hout_nodem u1 rfl
          ((hu1_r .x12 (by decide)).trans ((hregs .x12 (by decide)).trans h12)) rfl ans
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf0).trans hm0))
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf8).trans hm8))
          ((hu1_m _).trans ((h_nat_mem_safe' hm0_h hmem hsf16).trans hm16))
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp_ret.trans (by rw [hu1_r .x1 (by decide), hx1]; decide)
      have hreg_all : RegsPreserved callerClob h_nat h_ret :=
        hu1_r.trans hr2 (by decide) (by decide)
      have hmem_all : MemEqOutside [] h_nat h_ret := fun a _ => (hm2 a).trans (hu1_m a)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hreg_all (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hmem_all (by simp)
      refine ⟨h_ret, 14, 17, le_rfl, le_rfl, Steps.of_eq (st1.trans st2) rfl rfl, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret' hm0_h hregs hmem hreg_all hmem_all,
         ⟨(natPostGuest_getReg_clob (by decide)).trans h10,
          (natPostGuest_getReg_clob (by decide)).trans h11,
          (natPostGuest_getReg_clob (by decide)).trans h12'⟩,
         ⟨by simp; omega, Nat.zero_le _⟩⟩⟩

/-- Native `hash_merge_m` (`idx 3385`, guest PC `0x44e4` → `NAT_PC_hash_merge_m = 0x1db8`). -/
theorem hyb_hash_merge_m (g : MachineState) (hpc : g.pc = 0x44e4#64)
    (kind r w j d : Nat) (a b : Node)
    (h10 : g.getReg .x10 = packHdr0 0 kind r j d 0 0)
    (h11 : g.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs g .x12 .x13 .x14 a) (hb : NodeRegs g .x15 .x16 .x17 b) :
    HybRun g (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) (42 + 20 + 18) (fun u ans c =>
      Ret g u callerClob [(0x1000, 0x1060)] ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x12 = ADDR_HOUT ∧ Cost c 70 1) :=
  HybRun.of_nat_sim (idx := 3385) (npc := NAT_PC_hash_merge_m) (m := 20)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := hashMergePacket codeAt_NAT_hash_merge_m h_nat hnpc kind r w j d 0 a b
        ((hregs .x10 (by decide)).trans h10) ((hregs .x11 (by decide)).trans h11)
        ((hregs .x12 (by decide)).trans ha.1) ((hregs .x13 (by decide)).trans ha.2.1)
        ((hregs .x14 (by decide)).trans ha.2.2) ((hregs .x15 (by decide)).trans hb.1)
        ((hregs .x16 (by decide)).trans hb.2.1) ((hregs .x17 (by decide)).trans hb.2.2)
      refine hrun.conseq le_rfl fun h_ret ans k ⟨hp, w0, w1, w2, w3, hrr, hrm, _, _, _, hx12, _, hkeq⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp.trans (by rw [hx1]; decide)
      have hrr' : RegsPreserved callerClob h_nat h_ret := hrr.mono (by decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hrr' (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hrm (fun rng hr => by
        have h : rng = (0x1000, 0x1060) := List.mem_singleton.mp hr
        subst h; left; unfold VM_LO; decide)
      have hsf : ∀ o : Nat, o ≤ 24 → SafeWord (ADDR_HOUT + BitVec.ofNat 64 o) := fun o ho =>
        Or.inl (by simp only [ADDR_HOUT, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret' hm0 hregs hmem hrr' hrm,
         (natPostGuest_getMem_safe (Or.inl (by unfold ADDR_HOUT VM_LO; decide))).trans w0,
         (natPostGuest_getMem_safe (hsf 8 (by decide))).trans w1,
         (natPostGuest_getMem_safe (hsf 16 (by decide))).trans w2,
         (natPostGuest_getMem_safe (hsf 24 (by decide))).trans w3,
         (natPostGuest_getReg_clob (by decide)).trans hx12,
         ⟨by rw [hkeq]; simp [ExecCost.add]; omega, by rw [hkeq]; simp [ExecCost.add]⟩⟩⟩

/-- Native `run_chain` (`idx 1833`, guest PC `0x2ca4` → `NAT_PC_run_chain = 0x1e08`),
    supporting both fresh (`start = 0`, returning updated `x13`) and resumed (`start > 0`) calls. -/
theorem hyb_run_chain (g : MachineState) (hpc : g.pc = 0x2ca4#64)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : g.getReg .x10 = nodeLo0 nd)
    (ha1 : g.getReg .x11 = nodeLo1 nd)
    (ha2 : g.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3_or : g.getReg .x13 ||| (g.getReg .x15 <<< 33) = packHdr0 0 kind layer idx1 idx2 start 0)
    (ha3_z : start = 0 → g.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha4 : g.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : g.getReg .x15 = BitVec.ofNat 64 start)
    (ha6 : g.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : g.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    HybRun g (chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd)
      (42 + (28 + 21 * steps) + 18) (fun u res c =>
      Ret g u callerClob [(0x1000, 0x1060)] ∧
      NodeRegs u .x10 .x11 .x12 res ∧
      (start = 0 → u.getReg .x13 = packHdr0 0 kind layer idx1 idx2 steps 0) ∧
      Cost c (78 + 23 * steps) steps) :=
  HybRun.of_nat_sim (idx := 1833) (npc := NAT_PC_run_chain) (m := 28 + 21 * steps)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := (SharedSign.runChainHeader codeAt_NAT_run_chain codeAt_NAT_worker h_nat hnpc
        kind layer idx1 idx2 word1 start steps useStep1 nd start (by omega) (fun _ => rfl) hbound
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2)
        (by rw [hregs .x13 (by decide), hregs .x15 (by decide)]; exact ha3_or)
        (fun hz => (hregs .x13 (by decide)).trans (ha3_z hz))
        ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)).toSimRun
      refine hrun.conseq le_rfl fun h_ret res k ⟨hp, h10, h11, h12, h13, hrr, hrm, _, hkc, hkb, _⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp.trans (by rw [hx1]; decide)
      have hrr' : RegsPreserved callerClob h_nat h_ret := hrr.mono (by decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hrr' (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hrm (fun rng hr => by
        have h : rng = (0x1000, 0x1060) := List.mem_singleton.mp hr
        subst h; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret' hm0 hregs hmem hrr' hrm,
         ⟨(natPostGuest_getReg_clob (by decide)).trans h10,
          (natPostGuest_getReg_clob (by decide)).trans h11,
          (natPostGuest_getReg_clob (by decide)).trans h12⟩,
         fun hz => (natPostGuest_getReg_clob (by decide)).trans (h13 hz),
         ⟨by simp only [ExecCost.add, hkb, ORACLE_QUERY_RISCV_CYCLES] at hkc ⊢; omega,
          by simp only [ExecCost.add, hkb]; omega⟩⟩⟩

/-! ### Native `poly_at` (`idx 1094 -> NAT_PC_poly_at`) -/

shrincs_block paNatPre := symRun {} (NAT_CODE_poly_at.take 4) NAT_PC_poly_at 10
shrincs_block paNatPost := symRun {} ((NAT_CODE_poly_at.drop 16).take 5) (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 16)) 10

private theorem polyAt_nat_run (s : MachineState) (hpc : s.pc = NAT_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ Steps emuSignImage s k cyc t ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 808 ≤ VM_LO := by
    rcases ha with rfl | rfl | rfl <;> unfold VM_LO <;> decide
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  obtain ⟨q, hq⟩ : ∃ q, q + 32 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have h2neg : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have h2_8 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (q + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have h2_16 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (q + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have st1 := symRun_sound paNatPre (by
    have h := CodeAt.sub codeAt_NAT_poly_at 0 4 (by decide)
    rwa [show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 0) = NAT_PC_poly_at from BitVec.add_zero _] at h) s hpc (by
      simp only [Result.obligs, paNatPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg, h2_8, h2_16]
      refine ⟨?_, ?_, ?_⟩ <;> exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t1 := paNatPre.res.toState s with ht1
  have hr1 : RegsPreserved [.x2] s t1 := SymState.regsPreserved rfl s _
  have ht1_2 : t1.getReg .x2 = BitVec.ofNat 64 q := h2neg
  have hm1 : MemEqOutside [stk s 32] s t1 := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h0 := hm _ (List.mem_singleton_self _)
    simp only [stk] at h0
    simp only [paNatPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg, h2_8, h2_16] <;>
      (intro eq; rw [eq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega)
  have hne : ∀ i j : Nat, i < 32 → j < 32 → i ≠ j → BitVec.ofNat 64 (q + i) ≠ BitVec.ofNat 64 (q + j) := fun i j hi hj hneq heq => by
    have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hw1 : t1.getMem (BitVec.ofNat 64 q) = s.getReg .x1 ∧
      t1.getMem (BitVec.ofNat 64 (q + 8)) = s.getReg .x8 ∧
      t1.getMem (BitVec.ofNat 64 (q + 16)) = s.getReg .x9 := by
    have hm_t1 : ∀ b, t1.getMem b =
        if b = BitVec.ofNat 64 (q + 16) then s.getReg .x9
        else if b = BitVec.ofNat 64 (q + 8) then s.getReg .x8
        else if b = BitVec.ofNat 64 (q + 0) then s.getReg .x1
        else s.getMem b := fun b => by
      simp only [ht1, Result.toState_getMem, paNatPre.res, memEval, Addr.eval, E.eval, RegFile.get,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, h2neg, h2_8, h2_16, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [show BitVec.ofNat 64 q = BitVec.ofNat 64 (q + 0) from rfl, hm_t1,
          if_neg (hne 0 16 (by decide) (by decide) (by decide)),
          if_neg (hne 0 8 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [hm_t1, if_neg (hne 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [hm_t1, if_pos rfl]
  have hcs1 : CoefAt t1 a cs := by
    have hlo : a.toNat + 808 ≤ 0x200000 := by rcases ha with rfl | rfl | rfl <;> decide
    have hk : ∀ k < 808, t1.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk =>
      hm1 _ fun r hr => by rw [List.mem_singleton.1 hr, add_nat (by omega)]; simp only [stk]; omega
    refine ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => ?_, (hk 800 (by decide)).trans hcs.last⟩
    obtain ⟨n0, n1, n2⟩ := hcs.mem j hj
    have hlen := hcs.len
    rw [BitVec.add_assoc, bv_ofNat_add] at n1 n2
    exact ⟨(hk _ (by omega)).trans n0, by rw [BitVec.add_assoc, bv_ofNat_add]; exact (hk _ (by omega)).trans n1,
           by rw [BitVec.add_assoc, bv_ofNat_add]; exact (hk _ (by omega)).trans n2⟩
  have hA_c : CodeAt emuSignImage (NAT_PC_poly_at + 16#64) paInitKgC :=
    CodeAt.sub codeAt_NAT_poly_at 4 6 (by decide)
  have hB_c : CodeAt emuSignImage (NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 6)) paLoadKgC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 10 3 (by decide)
    rwa [show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 10) = NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 6) from by decide] at h
  have hJ_c : CallAt emuSignImage (NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 9)) NAT_PC_mulmod := by
    refine ⟨0xee5ff0ef#32, _, ?_, rfl, by decide⟩
    have h := CodeAt.sub codeAt_NAT_poly_at 13 1 (by decide)
    rwa [show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 13) = NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 9) from by decide] at h
  have hC_c : CodeAt emuSignImage (NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 10)) paStepKgC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 14 2 (by decide)
    rwa [show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 14) = NAT_PC_poly_at + 16#64 + BitVec.ofNat 64 (4 * 10) from by decide] at h
  obtain ⟨t2, st2, hp2, hr2, hm2, hv2⟩ :=
    pa_body_gen_safe (mulmodC_eq_CODE ▸ codeAt_NAT_mulmod) hA_c hB_c hJ_c hC_c (by decide)
      t1 rfl x a cs hx hA.1 hA.2.1 hA.2.2 hcs1 ha0 ha1
  have ht2_2 : t2.getReg .x2 = BitVec.ofNat 64 q := (hr2 .x2 (by decide)).trans ht1_2
  have hp2' : t2.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 16) := hp2.trans (by decide)
  have st3 := symRun_sound paNatPost (CodeAt.sub codeAt_NAT_poly_at 16 5 (by decide)) t2 hp2' (by
    simp only [Result.obligs, paNatPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht2_2, BitVec.add_zero, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t3 := paNatPost.res.toState t2 with ht3
  have hr3 : RegsPreserved [.x1, .x2, .x8, .x9] t2 t3 := SymState.regsPreserved rfl t2 _
  have hv3 : t3.getReg .x1 = s.getReg .x1 ∧ t3.getReg .x8 = s.getReg .x8 ∧
      t3.getReg .x9 = s.getReg .x9 ∧ t3.getReg .x2 = s.getReg .x2 := by
    have hsp_back : BitVec.ofNat 64 q + 32#64 = s.getReg .x2 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ofNat]; omega
    simp only [ht3, Result.toState_getReg, paNatPost.res, RegFile.get, E.eval, BinOp.eval, ht2_2, hm2, BitVec.add_zero,
      bv_ofNat_add, hw1.1, hw1.2.1, hw1.2.2, hsp_back, and_self]
  have hlen := hcs.len
  refine ⟨t3, _, _, ?_, ?_, (st1.trans st2.toSteps).trans st3, ?_, ?_, ?_, ?_⟩
  · simp only [paNatPre.res, paNatPost.res]; omega
  · simp only [paNatPre.res, paNatPost.res]; omega
  · refine nodeRegs_nat (polyAt_lt x cs) ⟨?_, ?_, ?_⟩
    · exact (hr3 .x10 (by decide)).trans hv2.1
    · exact (hr3 .x11 (by decide)).trans hv2.2.1
    · exact (hr3 .x12 (by decide)).trans hv2.2.2
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [hv3.1]
  · intro r hr
    by_cases hs : r ∈ [Reg.x1, .x2, .x8, .x9]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      exacts [hv3.1, hv3.2.2.2, hv3.2.1, hv3.2.2.1]
    · rw [hr3 r hs, hr2 r (by revert hr hs; cases r <;> decide), hr1 r (by revert hr hs; cases r <;> decide)]
  · intro m hm
    exact (hm2 m).trans (hm1 m hm)

/-- Native `poly_at` (`idx 1094 -> NAT_PC_poly_at`). -/
theorem hyb_poly_at (g : MachineState) (hpc : g.pc = SG_PC_mulmod + FIELD_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt g a cs)
    (hsp : StackOK g 32) (hvm_sp : VM_HI + 32 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 x) (ha1 : g.getReg .x11 = a) :
    HybRun g (pure ()) (42 + 1420 + 18) (fun u _ c =>
      NodeRegs u .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret g u callerClob [stk g 32] ∧ Cost c 2080 0) :=
  HybRun.of_nat_steps (idx := 1094) (npc := NAT_PC_poly_at) (k := 1420) (cyc := 2020)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hcs_n : CoefAt h_nat a cs := coefAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) ha hcs
      obtain ⟨h_ret, k, cyc, hk, hcyc, st, hnd, hret⟩ :=
        polyAt_nat_run h_nat hnpc x a cs hx ha hcs_n (by rwa [StackOK, hsp_eq])
          ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hret.2.2 (fun rng hr => by
        simp only [List.mem_singleton] at hr; subst hr; right; simp only [stk, hsp_eq]; omega)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob [stk g 32] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret' hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨h_ret, k, cyc, hk, hcyc, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨⟨(natPostGuest_getReg_clob (by decide)).trans hnd.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd.2.2⟩,
         hret_g, ⟨by simp; omega, Nat.zero_le _⟩⟩⟩

/-! ### Custom VM `run_fold` (`VM_CODE_run_fold` @ `0x3a5c` + native `NAT_CODE_fold_hot` @ `idx 2752`) -/

private abbrev rfCut (off n : Nat) := (VM_CODE_run_fold.drop off).take n
private abbrev rfPC (off : Nat) : Word := 0x3a5c#64 + BitVec.ofNat 64 (4 * off)

shrincs_block rfVmHead := symRun {} (rfCut 0 5) (rfPC 0) 12
shrincs_block rfVmSel  := symRun {} (rfCut 5 1) (rfPC 5) 6
shrincs_block rfVmIni  := symRun {} (rfCut 6 4) (rfPC 6) 10
shrincs_block rfVmPair := symRun { noAlias := true } (rfCut 10 17) (rfPC 10) 24
shrincs_block rfVmChkN := symRun {} (rfCut 27 1) (rfPC 27) 6
shrincs_block rfVmRet0 := symRun {} (rfCut 28 1) (rfPC 28) 6
shrincs_block rfVmSet  := symRun {} (rfCut 29 12) (rfPC 29) 20

private theorem rf_vm_at (off n : Nat) (hle : off + n ≤ VM_CODE_run_fold.length) :
    VmCodeAt (rfPC off) (rfCut off n) :=
  vmCodeAt_run_fold.sub off n hle

private theorem rf_vm_head (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32)
    (hpc : s.pc = SG_PC_run_fold) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, VmSteps s 5 5 u ∧ u.pc = (if c < ShrincsGolfCandidate.S2769.Fold.foldA l then 0x2ca4#64 else rfPC 5) ∧
      RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧
      u.getReg .x7 = BitVec.ofNat 64 (ShrincsGolfCandidate.S2769.Fold.foldA l) := by
  have hN := SharedSign.foNat l hl
  have hst := symRun_vm_sound rfVmHead (by simpa [rfPC] using rf_vm_at 0 5 (by decide)) s (hpc.trans (by decide)) trivial
  have e5 := SharedSign.hdr_chain KIND_F_HT l lf c hcL
  have e6 := SharedSign.hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (ShrincsGolfCandidate.S2769.Fold.foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, rfVmHead.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show ShrincsGolfCandidate.S2769.Fold.foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < ShrincsGolfCandidate.S2769.Fold.foldA l
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; decide
  · simp only [Result.toState_getReg, rfVmHead.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [Result.toState_getReg, rfVmHead.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [Result.toState_getReg, rfVmHead.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

private theorem rf_vm_pair_step (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat)
    (hp : p < 10) (hk : k < 10) (s : MachineState) (hpc : s.pc = rfPC 10)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p - 1536))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 →
      s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧
      s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, VmSteps s 17 17 t ∧ SharedSign.PB t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1) - 1536) ∧
      t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧
      t.pc = rfPC (if k = 0 then 27 else 10) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_vm_sound rfVmPair (rf_vm_at 10 17 (by decide)) s hpc (by
    simp only [Result.obligsSafe, rfVmPair.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h7, h28, pairA]
    interval_cases p <;> decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := SharedSign.hiMask_pair es p
    have e0 := SharedSign.pair_bits hH
    rw [hb] at e0
    simp only [SharedSign.PB, ShrincsGolfCandidate.S2769.Scheme.Fold.pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [Result.toState_getMem, rfVmPair.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfVmPair.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [Result.toState_getReg, rfVmPair.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [Result.toState_getReg, rfVmPair.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [Result.toState_getReg, rfVmPair.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [Result.toState_getReg, rfVmPair.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [Result.toState_pc, rfVmPair.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> decide

private theorem rf_vm_pair_loop (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = rfPC 10 →
      s.getReg .x7 = BitVec.ofNat 64 (pairA p - 1536) →
      s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) →
      s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧
        s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, VmSteps s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → SharedSign.PB t tree es q) ∧
        RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧ t.pc = rfPC 27 := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := rf_vm_pair_step tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, (fun q h1 h2 => by obtain rfl : q = p := (by omega); exact hpb), hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst, hpb, hr, hme, g7, g28, g29, g30, hpu⟩ := rf_vm_pair_step tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    rw [if_neg (by omega)] at hpu
    have hlow : ∀ i < 2 * M, ∀ d, d = 0x1610 ∨ d = 0x1618 → u.getMem (BitVec.ofNat 64 (d + 16 * i)) = s.getMem (BitVec.ofNat 64 (d + 16 * i)) := fun i hi d hd =>
      hme _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega)
    obtain ⟨t, hst', hpb', hr', hme', hpt⟩ := ih (p + 1) u (by omega) hpu g7 g28 g29 g30 (by rw [hr .x14 (by decide), h14])
      (fun i hi => by rw [hlow i hi _ (Or.inl rfl), hlow i hi _ (Or.inr rfl)]; exact hm i hi)
    refine ⟨t, VmSteps.of_eq (hst.trans hst') (by ring) (by ring), fun q h1 h2 => ?_, hr.trans hr' (by decide) (by decide), ?_, hpt⟩
    · by_cases h : q = p
      · subst h
        exact hpb.frame fun d hd => hme' _ (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · exact hpb' q (by omega) h2
    · refine (hme.mono ?_).trans (hme'.mono ?_) <;>
        (intro a ha rng hrng
         have h0 := ha _ (List.mem_singleton.2 rfl)
         rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

private theorem rf_vm_pairs (s : MachineState) (l tree c : Nat) (es : List Node)
    (hl : l < 4) (hcL : c < 32) (hes : es.length = ShrincsGolfCandidate.S2769.Fold.foldA l)
    (hpc : s.pc = rfPC 5) (h5 : s.getReg .x5 = BitVec.ofNat 64 c)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (ShrincsGolfCandidate.S2769.Fold.foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hE : if c = ShrincsGolfCandidate.S2769.Fold.foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k ≤ (if c = ShrincsGolfCandidate.S2769.Fold.foldA l then 175 else 1) ∧ VmSteps s k k u ∧
      u.pc = rfPC 27 ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧
      MemEqOutside SharedSign.foldRng s u ∧ ∀ p < ShrincsGolfCandidate.S2769.Fold.foldM l, SharedSign.PB u tree es p := by
  have hN := SharedSign.foNat l hl
  have hst := symRun_vm_sound rfVmSel (rf_vm_at 5 1 (by decide)) s hpc trivial
  set u := rfVmSel.res.toState s with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  by_cases h : c = ShrincsGolfCandidate.S2769.Fold.foldA l
  · rw [if_pos h] at hE ⊢
    have hupc : u.pc = rfPC 6 := by
      simp only [hu, Result.toState_pc, rfVmSel.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; decide
    have hst2 := symRun_vm_sound rfVmIni (rf_vm_at 6 4 (by decide)) u hupc trivial
    set v := rfVmIni.res.toState u with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := rf_vm_pair_loop tree (ShrincsGolfCandidate.S2769.Fold.foldM l) es (by omega) (by omega)
      (ShrincsGolfCandidate.S2769.Fold.foldM l - 1) 0 v (by omega) rfl rfl rfl
      (by simp only [hv, Result.toState_getReg, rfVmIni.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, Result.toState_getReg, rfVmIni.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 4 + 17 * (ShrincsGolfCandidate.S2769.Fold.foldM l - 1 + 1), by omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE ⊢
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (ShrincsGolfCandidate.S2769.Fold.foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, le_rfl, hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => SharedSign.PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, Result.toState_pc, rfVmSel.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; decide

/-- Native-call bridge to `NAT_CODE_fold_hot` (`idx 2752`, guest PC `0x3b00` → `NAT_PC_fold_hot`). -/
private theorem hyb_fold_hot (g : MachineState) (hpc : g.pc = 0x3b00#64)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hcA : ShrincsGolfCandidate.S2769.Fold.foldA l ≤ c) (hcL : c < htL l)
    (hn0 : 0 < n) (hst : st + n ≤ htW l - 1)
    (hnd : NodeRegs g .x10 .x11 .x12 x) (h13 : g.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0)
    (h14 : g.getReg .x14 = BitVec.ofNat 64 (72 * ShrincsGolfCandidate.S2769.Fold.foldM l))
    (h15 : g.getReg .x15 = BitVec.ofNat 64 st) (h16 : g.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : g.getReg .x17 = BitVec.ofNat 64 (pairA (ShrincsGolfCandidate.S2769.Scheme.Fold.foldIx l c st) + 8))
    (hpb : PairBlk g l tree es) :
    HybRun g (ShrincsGolfCandidate.S2769.Scheme.Fold.foldChainM l tree lf c es st n x)
      (42 + (22 + 26 * n) + 18) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
      Ret g u leafClob SharedSign.foldRng ∧ Cost k (82 + 28 * n) n) :=
  HybRun.of_nat_sim (idx := 2752) (npc := NAT_PC_fold_hot) (m := 22 + 26 * n)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := SharedSign.foldHot_nat h_nat l tree lf c st n x es hnpc hl hcA hcL hn0 hst
        ⟨(hregs .x10 (by decide)).trans hnd.1, (hregs .x11 (by decide)).trans hnd.2.1, (hregs .x12 (by decide)).trans hnd.2.2⟩
        ((hregs .x13 (by decide)).trans h13) ((hregs .x14 (by decide)).trans h14)
        ((hregs .x15 (by decide)).trans h15) ((hregs .x16 (by decide)).trans h16)
        ((hregs .x17 (by decide)).trans h17)
        (pairBlk_safe' hl (fun w hw => h_nat_mem_safe' hm0 hmem hw) hpb)
      refine hrun.conseq le_rfl fun h_ret y k ⟨hnd', hpair, hret, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hret.2.2 (fun rng hr => by
        simp only [SharedSign.foldRng, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (left; unfold VM_LO; decide))
      have hret_g : Ret g (natPostGuest g h_ret) leafClob SharedSign.foldRng := by
        refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
        · by_cases hcl : r ∈ natExitClob
          · rw [natPostGuest_getReg_clob hcl, hret.2.1 r (by revert hr hcl; cases r <;> decide),
                hregs r (natExitClob_sub r hcl)]
          · exact natPostGuest_getReg_keep hcl
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hret.2.2 a ha, hmem a, hm0.memH a hsa]
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨⟨(natPostGuest_getReg_clob (by decide)).trans hnd'.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd'.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd'.2.2⟩,
         pairBlk_safe' hl (fun _ hw => natPostGuest_getMem_safe hw) hpair,
         hret_g,
         ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

/-- VM `run_fold` for ordinary chains `c < foldA l` (`VM_CODE_run_fold[0..5]` → `NAT_CALL run_chain`). -/
theorem hyb_run_fold_low (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (hl : l < 4) (hc : c < ShrincsGolfCandidate.S2769.Fold.foldA l)
    (hb : st + n ≤ htW l - 1) (hA : ChainArgs g l tree lf c st n x) :
    HybRun g (htChainM l tree lf c st n x) (208 + 21 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ Ret g u leafClob [(0x1000, 0x1060)] ∧ Cost k (198 + 23 * n) n) := by
  have hN := SharedSign.foNat l hl
  obtain ⟨u, st1, upc, ur, um, -, -, -⟩ := rf_vm_head g l lf c hl (by omega) hpc hA.hdr
  rw [if_pos hc] at upc
  have hrc : HybRun u (htChainM l tree lf c st n x) (42 + (28 + 21 * n) + 18) (fun v y k =>
      NodeRegs v .x10 .x11 .x12 y ∧ Ret u v leafClob [(0x1000, 0x1060)] ∧ Cost k (78 + 23 * n) n) :=
    HybRun.of_nat_sim (idx := 1833) (npc := NAT_PC_run_chain) (m := 28 + 21 * n)
    (by rw [upc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := SharedSign.runChain_spec codeAt_NAT_run_chain codeAt_NAT_worker h_nat hnpc
        KIND_F_HT l lf c tree st n false x (by omega)
        ((hregs .x10 (by decide)).trans ((ur .x10 (by decide)).trans hA.node.1))
        ((hregs .x11 (by decide)).trans ((ur .x11 (by decide)).trans hA.node.2.1))
        ((hregs .x12 (by decide)).trans ((ur .x12 (by decide)).trans hA.node.2.2))
        ((hregs .x13 (by decide)).trans ((ur .x13 (by decide)).trans hA.hdr))
        ((hregs .x14 (by decide)).trans ((ur .x14 (by decide)).trans hA.tree))
        ((hregs .x15 (by decide)).trans ((ur .x15 (by decide)).trans hA.st))
        ((hregs .x16 (by decide)).trans ((ur .x16 (by decide)).trans hA.n))
        ((hregs .x17 (by decide)).trans ((ur .x17 (by decide)).trans hA.z))
      rw [chainIdeal_eq_htChainM] at hrun
      refine hrun.conseq le_rfl fun h_ret y k ⟨hp, h10, h11, h12, hrr, hrm, _, hkc, hkb, _⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp.trans (by rw [hx1]; decide)
      have hrr' : RegsPreserved leafClob h_nat h_ret := hrr.mono (by decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hrr' (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hrm (fun rng hr => by
        have h : rng = (0x1000, 0x1060) := List.mem_singleton.mp hr
        subst h; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨⟨(natPostGuest_getReg_clob (by decide)).trans h10,
          (natPostGuest_getReg_clob (by decide)).trans h11,
          (natPostGuest_getReg_clob (by decide)).trans h12⟩,
         natPostGuest_ret' hm0 hregs hmem hrr' hrm,
         ⟨by simp only [ExecCost.add, hkb, ORACLE_QUERY_RISCV_CYCLES] at hkc ⊢; omega,
          by simp only [ExecCost.add, hkb]; omega⟩⟩⟩
  refine (HybRun.vm_steps_then st1 hrc).conseq (by omega) ?_
  rintro v y c ⟨c0, c', _, hc0c, hc0b, _, ⟨hnd, ⟨hpv, hrv, hmv⟩, hcv⟩, _, rfl⟩ _
  refine ⟨hnd, ⟨hpv.trans (by rw [ur .x1 (by decide)]), ur.trans hrv (by decide) (fun _ h => h), fun a ha => (hmv a ha).trans (um a)⟩, ?_⟩
  have hvc := hcv.1; have hvb := hcv.2
  exact ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add]; omega⟩

/-- VM `run_fold` host-cycle overhead (for `c = foldA l` vs `foldA l < c`). -/
def foldVmOv (l c : Nat) : Nat := if c = ShrincsGolfCandidate.S2769.Fold.foldA l then 4725 else 549

/-- VM `run_fold` for absorbing chains `foldA l ≤ c < htL l` (`VM_CODE_run_fold` + `NAT_CODE_fold_hot`). -/
theorem hyb_run_fold_high (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hc1 : ShrincsGolfCandidate.S2769.Fold.foldA l ≤ c) (hc2 : c < htL l)
    (hb : st + n ≤ htW l - 1) (hes : es.length = ShrincsGolfCandidate.S2769.Fold.foldA l)
    (hA : ChainArgs g l tree lf c st n x)
    (hP : if c = ShrincsGolfCandidate.S2769.Fold.foldA l then EndsIn g l es else PairBlk g l tree es) :
    HybRun g (ShrincsGolfCandidate.S2769.Scheme.Fold.foldChainM l tree lf c es st n x)
      (foldVmOv l c + 26 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
      Ret g u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldVmOv l c + 28 * n) n) := by
  have hN := SharedSign.foNat l hl
  obtain ⟨u, st1, upc, ur, um, u5, u6, u7⟩ := rf_vm_head g l lf c hl (by omega) hpc hA.hdr
  rw [if_neg (by omega)] at upc
  obtain ⟨v, kp, hkp, st2, vpc, vr, vm, vpb⟩ := rf_vm_pairs u l tree c es hl (by omega) hes upc u5 u6 u7
    ((ur .x14 (by decide)).trans hA.tree) (by
      split_ifs at hP ⊢
      · exact ⟨fun i hi => by rw [um, um]; exact hP.mem i hi, by rw [ur .x24 (by decide)]; exact hP.hi⟩
      · exact fun p hp => SharedSign.PB.frame (hP p hp) fun d _ => um _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] g v := ur.trans vr (by decide) (by decide)
  have hmv : MemEqOutside SharedSign.foldRng g v := fun a ha => (vm a ha).trans (um a)
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := (vr .x5 (by decide)).trans u5
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := (vr .x6 (by decide)).trans u6
  have st3 := symRun_vm_sound rfVmChkN (rf_vm_at 27 1 (by decide)) v vpc trivial
  set w := rfVmChkN.res.toState v with hw
  have wr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := fun _ => rfl
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] g w := hsv.trans wr (fun _ h => h) (by decide)
  have hmw : MemEqOutside SharedSign.foldRng g w := fun a ha => (wm a).trans (hmv a ha)
  by_cases hn0 : n = 0
  · subst hn0
    have wpc : w.pc = rfPC 28 := by
      simp only [hw, Result.toState_pc, rfVmChkN.res, E.eval, hsv .x16 (by decide), hA.n, CmpOp.eval]; decide
    have st4 := symRun_vm_sound rfVmRet0 (rf_vm_at 28 1 (by decide)) w wpc trivial
    have hstAll := ((st1.trans st2).trans st3).trans st4
    refine (HybRun.of_vm_steps_val hstAll x).conseq (by unfold foldVmOv; simp only [rfVmChkN.res, rfVmRet0.res]; split_ifs at hkp ⊢ <;> omega) ?_
    rintro t y c ⟨rfl, rfl, _, hcc, hcb, _⟩ _
    have tr : RegsPreserved [] w (rfVmRet0.res.toState w) := SymState.regsPreserved rfl w _
    have tm : ∀ a, (rfVmRet0.res.toState w).getMem a = w.getMem a := fun _ => rfl
    refine ⟨⟨(tr .x10 (by simp)).trans ((hsw .x10 (by decide)).trans hA.node.1),
             (tr .x11 (by simp)).trans ((hsw .x11 (by decide)).trans hA.node.2.1),
             (tr .x12 (by simp)).trans ((hsw .x12 (by decide)).trans hA.node.2.2)⟩,
      fun p hp => SharedSign.PB.frame (vpb p hp) fun d _ => by rw [tm, wm],
      ⟨by change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)],
       (hsw.trans tr (fun _ h => h) (by simp)).mono (by decide),
       fun a ha => (tm a).trans (hmw a ha)⟩,
      ⟨by unfold foldVmOv; simp only [rfVmChkN.res, rfVmRet0.res] at hcc ⊢; split_ifs at hkp ⊢ <;> omega, by omega⟩⟩
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hn0 this
    have wpc : w.pc = rfPC 29 := by
      simp only [hw, Result.toState_pc, rfVmChkN.res, E.eval, hsv .x16 (by decide), hA.n, CmpOp.eval, bne_iff_ne, if_pos hne]; decide
    have st4 := symRun_vm_sound rfVmSet (rf_vm_at 29 12 (by decide)) w wpc trivial
    set z := rfVmSet.res.toState w with hz
    have zr : RegsPreserved [.x14, .x17, .x31] w z := SymState.regsPreserved rfl w _
    have zm : ∀ a, z.getMem a = w.getMem a := fun _ => rfl
    have hsz : RegsPreserved leafClob g z := hsw.trans zr (by decide) (by decide)
    have hmz : MemEqOutside SharedSign.foldRng g z := fun a ha => (zm a).trans (hmw a ha)
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := (wr .x5 (by simp)).trans v5
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := (wr .x6 (by simp)).trans v6
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := (hsw .x15 (by decide)).trans hA.st
    have hz14 : z.getReg .x14 = BitVec.ofNat 64 (72 * ShrincsGolfCandidate.S2769.Fold.foldM l) := by
      simp only [hz, Result.toState_getReg, rfVmSet.res, RegFile.get, E.eval, BinOp.eval, w6]
      clear * - hl; interval_cases l <;> decide
    have hz17 : z.getReg .x17 = BitVec.ofNat 64 (pairA (ShrincsGolfCandidate.S2769.Scheme.Fold.foldIx l c st) + 8) := by
      simp only [hz, Result.toState_getReg, rfVmSet.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      exact SharedSign.rfSet_ptr l c st hl hc1 hc2 (by omega)
    have hhot := hyb_fold_hot z rfl l tree lf c st n x es hl hc1 hc2 (by omega) hb
      ⟨(zr .x10 (by decide)).trans ((hsw .x10 (by decide)).trans hA.node.1),
       (zr .x11 (by decide)).trans ((hsw .x11 (by decide)).trans hA.node.2.1),
       (zr .x12 (by decide)).trans ((hsw .x12 (by decide)).trans hA.node.2.2)⟩
      ((zr .x13 (by decide)).trans ((hsw .x13 (by decide)).trans hA.hdr))
      hz14 ((zr .x15 (by decide)).trans w15)
      ((zr .x16 (by decide)).trans ((hsw .x16 (by decide)).trans hA.n))
      hz17 (fun p hp => SharedSign.PB.frame (vpb p hp) fun d _ => by rw [zm, wm])
    have hstAll := ((st1.trans st2).trans st3).trans st4
    refine (HybRun.vm_steps_then hstAll hhot).conseq (by unfold foldVmOv; simp only [rfVmChkN.res, rfVmSet.res]; split_ifs at hkp ⊢ <;> omega) ?_
    rintro t y c ⟨c0, c', _, hc0c, hc0b, _, ⟨hnd', hpair', ⟨hpt, hrt, hmt⟩, hct⟩, _, rfl⟩ _
    refine ⟨hnd', hpair', ⟨hpt.trans (by rw [hsz .x1 (by decide)]), hsz.trans hrt (fun _ h => h) (fun _ h => h),
      fun a ha => (hmt a ha).trans (hmz a ha)⟩, ?_⟩
    have htc := hct.1; have htb := hct.2
    exact ⟨by unfold foldVmOv; simp only [ExecCost.add, hc0b, Nat.zero_add, rfVmChkN.res, rfVmSet.res] at hc0c ⊢; split_ifs at hkp ⊢ <;> omega,
           by simp only [ExecCost.add, hc0b, Nat.zero_add]; exact htb⟩

/-! ### Custom VM `cf_digs` (`VM_CODE_cf_digs` @ `0x2084` + native `NAT_CODE_cf_div_loop` `8w` @ `idx 1077`) -/

private abbrev cdCut (off n : Nat) := (NAT_CODE_cf_div_loop.drop off).take n
private abbrev cdPC (off : Nat) : Word := NAT_PC_cf_div_loop + BitVec.ofNat 64 (4 * off)

shrincs_block cfDivPro   := symRun {} (cdCut 0 2) (cdPC 0) 8
shrincs_block cfDivDecBr := symRun {} (cdCut 5 2) (cdPC 5) 8
shrincs_block cfDivRet   := symRun {} (cdCut 7 1) (cdPC 7) 6

private def cfDivClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x24, .x28, .x29, .x30, .x31]
private def cfDivAllClob : List Reg := .x18 :: .x22 :: cfDivClob

private theorem decode_lwu_x14_x24 : decodeInstruction 0x000c6703#32 = some (.base (.LWU .x14 .x24 0#12)) := rfl
private theorem decode_sw_x24_x17  : decodeInstruction 0x011c2023#32 = some (.base (.SW .x24 .x17 0#12)) := rfl

private theorem alignToDword_lo_cd (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0) j hj

private theorem alignToDword_hi_cd (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1) j hj

private theorem step_lwu_x14_x24 {s : MachineState}
    (hf : fetch emuSignImage s = some (.base (.LWU .x14 .x24 0#12)))
    (hv : accessValid (s.getReg .x24) 4 = true) :
    Steps emuSignImage s 1 1 ((s.setReg .x14 ((s.getWord32 (s.getReg .x24)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x24 + signExtend12 0#12 = s.getReg .x24 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.LWU .x14 .x24 0#12)) =
      some ((s.setReg .x14 ((s.getWord32 (s.getReg .x24)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem step_sw_x17_x24 {s : MachineState}
    (hf : fetch emuSignImage s = some (.base (.SW .x24 .x17 0#12)))
    (hv : accessValid (s.getReg .x24) 4 = true) :
    Steps emuSignImage s 1 1 ((s.setWord32 (s.getReg .x24) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x24 + signExtend12 0#12 = s.getReg .x24 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.SW .x24 .x17 0#12)) =
      some ((s.setWord32 (s.getReg .x24) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem cf_div_half (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 52) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = cdPC 2)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    ∃ t, Steps emuSignImage s 55 79 t ∧
      t.pc = cdPC (if j = 0 ∧ hi = 0 then 7 else 2) ∧
      RegsPreserved cfDivClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo_cd j hj
    · simpa using alignToDword_hi_cd j hj
  have hfL : fetch emuSignImage s = some (.base (.LWU .x14 .x24 0#12)) := by
    rw [CodeAt.fetch_at codeAt_NAT_cf_div_loop 2 0x000c6703#32 rfl s hpc, decode_lwu_x14_x24]
  have s1 := step_lwu_x14_x24 hfL (by rw [h24]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x24)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = cdPC 3 := by change s.pc + 4#64 = _; rw [hpc]; decide
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h24]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch emuSignImage t1 = some (.base (.JAL .x1 2096940#21)) := by
    rw [CodeAt.fetch_at codeAt_NAT_cf_div_loop 3 0xf2dff0ef#32 rfl t1 p1]; rfl
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall_safe (mulmodC_eq_CODE ▸ codeAt_NAT_mulmod) hf1
    (by rw [p1]; decide) (by rw [p1]; decide) r (2 ^ 32) c hr le_rfl (small_lt hc32) (fun _ => hc32)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13) (small_regs hc32 v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  have p2' : t2.pc = cdPC 4 := p2.trans (by rw [p1]; decide)
  have r12 : RegsPreserved cfDivClob s t2 := r1.trans r2 (by decide) (by decide)
  have t2_24 : t2.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r2 .x24 (by decide)).trans ((r1 .x24 (by decide)).trans h24)
  have hfS : fetch emuSignImage t2 = some (.base (.SW .x24 .x17 0#12)) := by
    rw [CodeAt.fetch_at codeAt_NAT_cf_div_loop 4 0x011c2023#32 rfl t2 p2', decode_sw_x24_x17]
  have s3 := step_sw_x17_x24 hfS (by rw [t2_24]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x24) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = cdPC 5 := by change t2.pc + 4#64 = _; rw [p2']; decide
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => by rw [ht3, MachineState.getReg_setPC]; cases r <;> rfl
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_24, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2, m1]
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_24, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2, m1]
  have s4 := symRun_sound cfDivDecBr (CodeAt.sub codeAt_NAT_cf_div_loop 5 2 (by decide)) t3 p3 trivial
  have e24 : t3.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x24).trans t2_24
  have e18 : t3.getReg .x18 = 0x4000#64 := (r3 .x18).trans ((r12 .x18 (by decide)).trans h18)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨_, (((s1.trans s2.toSteps).trans s3).trans s4).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, cfDivDecBr.res, E.eval, BinOp.eval, CmpOp.eval, e24, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact (r12.trans (show RegsPreserved [] t2 t3 from fun r _ => r3 r) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x24]) rfl t3 _) (fun _ h => h) (by decide)
  · exact m3_eq
  · exact m3_ne
  · intro h1; subst h1
    simp only [Result.toState_getReg, cfDivDecBr.res, RegFile.get, E.eval, BinOp.eval, e24]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · intro i h0 hji; subst h0; subst hji
    simp only [Result.toState_getReg, cfDivDecBr.res, RegFile.get, E.eval, BinOp.eval, e24]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, cfDivDecBr.res, RegFile.get, E.eval, r3]
    exacts [v2.1, v2.2.1, v2.2.2]

private theorem cf_div_limb (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 52)
    (s : MachineState) (hpc : s.pc = cdPC 2)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps emuSignImage s 110 158 t ∧ t.pc = cdPC (if j = 0 then 7 else 2) ∧ RegsPreserved cfDivClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (∀ i, j = i + 1 → t.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hAl1 := alignToDword_hi_cd j hj
  have hval1 : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 1 = 0x4000 + 8 * j + 4 by omega, MachineState.getWord32, hAl1.1, hAl1.2, hn]
    exact lwu4_ofNat hw
  obtain ⟨u, su, pu, ru, mu_eq, mu_ne, u24, -, vu⟩ := cf_div_half r (w / 2 ^ 32) j 1 hr hhi hj (by omega) s hpc h24 h18 h13 h15 h16 hA hval1
  rw [if_neg (by omega)] at pu
  have hAl0 := alignToDword_lo_cd j hj
  have hval0 : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 0 = 0x4000 + 8 * j by omega, MachineState.getWord32, hAl0.1, hAl0.2, mu_eq, hn]
    exact lwu0_replace_hi
  obtain ⟨t, st, pt, rt, mt_eq, mt_ne, -, t24, vt⟩ := cf_div_half _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by omega) u pu
    (by simpa using u24 rfl) ((ru .x18 (by decide)).trans h18) ((ru .x13 (by decide)).trans h13)
    ((ru .x15 (by decide)).trans h15) ((ru .x16 (by decide)).trans h16) vu hval0
  rw [← (half_math r w).1] at vt
  refine ⟨t, (su.trans st).of_eq rfl rfl, ?_, ru.trans rt (fun _ h => h) (fun _ h => h), ?_, fun m hm => (mt_ne m hm).trans (mu_ne m hm), fun i hi => t24 i rfl hi, vt⟩
  · simpa using pt
  · rw [mt_eq, mu_eq, hn, (half_math r w).2]; exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo)

private theorem cf_div_limbs (n X : Nat) (hn : n ≤ 52) : ∀ j < n, ∀ s : MachineState, s.pc = cdPC 2 →
    s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
    s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
    ∃ t, Steps emuSignImage s (110 * (j + 1)) (158 * (j + 1)) t ∧ t.pc = cdPC 7 ∧ RegsPreserved cfDivClob s t ∧
      Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = cdPC 2 →
      s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps emuSignImage s 110 158 t ∧ t.pc = cdPC (if j = 0 then 7 else 2) ∧ RegsPreserved cfDivClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
        (∀ i, j = i + 1 → t.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h24 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA; rw [hY2]; generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := cf_div_limb _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h24 h18 h13 h15 h16 hA (hl.trans hw)
    rw [(limb_math Y).1] at vt; rw [(limb_math Y).2] at l1
    exact ⟨t, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h24 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h24 h18 h13 h15 h16 hA hL
    refine ⟨t, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl; have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h24 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h24 h18 h13 h15 h16 hA hL
    obtain ⟨u, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h; rw [mu, l1]; intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

/-- Full native spec of `NAT_CODE_cf_div_loop` (`8w` @ `NAT_PC_cf_div_loop`). -/
private theorem cf_div_loop_spec (s : MachineState) (hpc : s.pc = NAT_PC_cf_div_loop)
    (n X : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X)
    (h10 : s.getReg .x10 = 0#64) (h11 : s.getReg .x11 = 0#64) (h12 : s.getReg .x12 = 0#64)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4)) :
    ∃ t, Steps emuSignImage s (3 + 110 * n) (3 + 158 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved cfDivAllClob s t ∧
      Lims t n (X / P_F) ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x41a0)] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have st1 := symRun_sound cfDivPro (CodeAt.sub codeAt_NAT_cf_div_loop 0 2 (by decide)) s (by rw [hpc]; decide) trivial
  set u := cfDivPro.res.toState s with hu
  have hur : RegsPreserved [.x18, .x22] s u := SymState.regsPreserved rfl s _
  have hu22 : u.getReg .x22 = s.getReg .x1 := rfl
  have hdiv0 : X / 2 ^ (64 * (n - 1 + 1)) % P_F = 0 := by
    rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; rfl
  have hA0 : NatRegs u .x10 .x11 .x12 (X / 2 ^ (64 * (n - 1 + 1)) % P_F) := by
    rw [hdiv0]; exact ⟨h10, h11, h12⟩
  obtain ⟨v, st2, hp2, hr2, hLv, hmv, hNv⟩ := cf_div_limbs n X hn (n - 1) (by omega) u rfl h24 rfl h13 h15 h16 hA0 (by rwa [Nat.sub_add_cancel hn0])
  have st3 := symRun_sound cfDivRet (CodeAt.sub codeAt_NAT_cf_div_loop 7 1 (by decide)) v hp2 trivial
  set t := cfDivRet.res.toState v with ht
  have htr : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  refine ⟨t, ((st1.trans st2).trans st3).of_eq (by simp only [cfDivPro.res, cfDivRet.res]; rw [Nat.sub_add_cancel hn0]; omega)
      (by simp only [cfDivPro.res, cfDivRet.res]; rw [Nat.sub_add_cancel hn0]; omega),
    ?_, (hur.trans hr2 (by decide) (by decide)).trans htr (fun _ h => h) (by simp),
    by rwa [Nat.sub_add_cancel hn0] at hLv, nodeRegs_nat (Nat.mod_lt X hP) hNv, ?_⟩
  · change v.getReg .x22 &&& ~~~1#64 = _; rw [hr2 .x22 (by decide), hu22]
  · intro a ha; exact hmv a (by simp only [List.mem_singleton, forall_eq] at ha ⊢; omega)

/-- Native-call bridge to `NAT_CODE_cf_div_loop` (`idx 1077`, guest PC `0x20d4` → `NAT_PC_cf_div_loop`). -/
private theorem hyb_cf_div_loop (g : MachineState) (hpc : g.pc = 0x20d4#64)
    (n X : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hX : X < 2 ^ (64 * n)) (hL : Lims g n X)
    (h10 : g.getReg .x10 = 0#64) (h11 : g.getReg .x11 = 0#64) (h12 : g.getReg .x12 = 0#64)
    (h13 : g.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : g.getReg .x15 = 0#64) (h16 : g.getReg .x16 = 0#64)
    (h24 : g.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4)) :
    HybRun g (pure ()) (42 + (3 + 110 * n) + 18) (fun u _ c =>
      Ret g u [.x10, .x11, .x12, .x14, .x17] [(0x4000, 0x41a0)] ∧
      Lims u n (X / P_F) ∧
      NodeRegs u .x10 .x11 .x12 (BitVec.ofNat 129 (X % P_F)) ∧
      u.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      Cost c (63 + 158 * n) 0) :=
  HybRun.of_nat_steps (idx := 1077) (npc := NAT_PC_cf_div_loop) (k := 3 + 110 * n) (cyc := 3 + 158 * n)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hLn : Lims h_nat n X := fun j hj =>
        (h_nat_mem_safe' hm0 hmem (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hL j hj)
      obtain ⟨h_ret, st, hp_ret, hr_ret, hL_ret, hnd_ret, hm_ret⟩ :=
        cf_div_loop_spec h_nat hnpc n X hn0 hn hX hLn
          ((hregs .x10 (by decide)).trans h10) ((hregs .x11 (by decide)).trans h11) ((hregs .x12 (by decide)).trans h12)
          ((hregs .x13 (by decide)).trans h13) ((hregs .x15 (by decide)).trans h15) ((hregs .x16 (by decide)).trans h16)
          ((hregs .x24 (by decide)).trans h24)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hp_ret.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hr_ret (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe' hm_ret (fun rng hr => by rw [List.mem_singleton.mp hr]; left; unfold VM_LO; decide)
      have hret_g : Ret g (natPostGuest g h_ret) [.x10, .x11, .x12, .x14, .x17] [(0x4000, 0x41a0)] := by
        refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
        · by_cases hcl : r ∈ natExitClob
          · rw [natPostGuest_getReg_clob hcl, hr_ret r (by revert hr hcl; cases r <;> decide), hregs r (natExitClob_sub r hcl)]
          · exact natPostGuest_getReg_keep hcl
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hm_ret a ha, hmem a, hm0.memH a hsa]
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨h_ret, _, _, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g,
         fun j hj => (natPostGuest_getMem_safe (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hL_ret j hj),
         ⟨(natPostGuest_getReg_clob (by decide)).trans hnd_ret.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd_ret.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hnd_ret.2.2⟩,
         (natPostGuest_getReg_clob (by decide)).trans ((hr_ret .x13 (by decide)).trans ((hregs .x13 (by decide)).trans h13)),
         ⟨by simp; omega, Nat.zero_le _⟩⟩⟩

private abbrev cfdCut (off n : Nat) := (VM_CODE_cf_digs.drop off).take n
private abbrev cfdPC (off : Nat) : Word := 0x2084#64 + BitVec.ofNat 64 (4 * off)

shrincs_block cfdVmPre   := symRun {} (cfdCut 0 9)  (cfdPC 0)  14
shrincs_block cfdVmIterA := symRun {} (cfdCut 9 4)  (cfdPC 9)  10
shrincs_block cfdVmIterB := symRun {} (cfdCut 13 5) (cfdPC 13) 10
shrincs_block cfdVmPost  := symRun {} (cfdCut 18 2) (cfdPC 18) 8

private theorem cfd_vm_at (off n : Nat) (hle : off + n ≤ VM_CODE_cf_digs.length) :
    VmCodeAt (cfdPC off) (cfdCut off n) :=
  vmCodeAt_cf_digs.sub off n hle

private theorem cfd_vm_iter (n A N k X : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52)
    (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) (hk : k < N)
    (s : MachineState) (hpc : s.pc = cfdPC 9)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (A + 32 * k))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (A + 32 * N))
    (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    HybRun s (pure ()) (279 + 110 * n) (fun t _ c =>
      t.pc = cfdPC (if k + 1 = N then 18 else 9) ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x14, .x17, .x29] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      t.getReg .x29 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧
      Lims t n (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * (k + 1))] s t ∧
      Cost c (279 + 158 * n) 0) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st1 := symRun_vm_sound cfdVmIterA (cfd_vm_at 9 4 (by decide)) s hpc trivial
  set u := cfdVmIterA.res.toState s with hu
  have hur : RegsPreserved [.x1, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have hdiv := hyb_cf_div_loop u rfl n X hn0 hn hX hL rfl rfl rfl
    ((hur .x13 (by decide)).trans h13) ((hur .x15 (by decide)).trans h15)
    ((hur .x16 (by decide)).trans h16) ((hur .x24 (by decide)).trans h24)
  refine ((HybRun.vm_steps_then st1 hdiv).then_vm_steps_var (M := 5) fun v _ cv hv _ => ?_).conseq (by simp only [cfdVmIterA.res]; omega) (fun _ _ _ h _ => h)
  obtain ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨hpv, hrv, hmv⟩, hLv, hndv, hv13, hc1⟩, _, hceq⟩ := hv
  have hpv' : v.pc = cfdPC 13 := hpv.trans (by change (cfdPC 13) &&& ~~~1#64 = _; decide)
  have hv29 : v.getReg .x29 = BitVec.ofNat 64 (A + 32 * k) := (hrv .x29 (by decide)).trans ((hur .x29 (by decide)).trans h29)
  have hv30 : v.getReg .x30 = BitVec.ofNat 64 (A + 32 * N) := (hrv .x30 (by decide)).trans ((hur .x30 (by decide)).trans h30)
  have st3 := symRun_vm_sound cfdVmIterB (cfd_vm_at 13 5 (by decide)) v hpv' (by
    simp only [Result.obligsSafe, cfdVmIterB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hv29, BitVec.add_zero, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8_nat (by omega) (by omega) (Or.inl (by unfold VM_LO; omega)))
  set t := cfdVmIterB.res.toState v with ht
  have htr : RegsPreserved [.x29] v t := SymState.regsPreserved rfl v _
  have hne_a : ∀ a b : Nat, a < 24 → b < 24 → a ≠ b → BitVec.ofNat 64 (A + 32 * k + a) ≠ BitVec.ofNat 64 (A + 32 * k + b) := fun a b ha hb hneq heq => by
    have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have ht_mem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (A + 32 * k + 16) then BitVec.ofNat 64 (nodeHiBit (BitVec.ofNat 129 (X % P_F)))
      else if a = BitVec.ofNat 64 (A + 32 * k + 8) then nodeLo1 (BitVec.ofNat 129 (X % P_F))
      else if a = BitVec.ofNat 64 (A + 32 * k) then nodeLo0 (BitVec.ofNat 129 (X % P_F))
      else v.getMem a := fun a => by
    simp only [ht, Result.toState_getMem, cfdVmIterB.res, memEval, Addr.eval, E.eval, RegFile.get, hv29, BitVec.add_zero, bv_ofNat_add, hndv.1, hndv.2.1, hndv.2.2]
  have hm_vt : MemEqOutside [(A + 32 * k, A + 32 * (k + 1))] v t := fun a ha => by
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hna : ∀ o < 24, a ≠ BitVec.ofNat 64 (A + 32 * k + o) := fun o ho eq => by
      rw [eq, bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    rw [ht_mem, if_neg (hna 16 (by decide)), if_neg (hna 8 (by decide)), if_neg (by simpa using hna 0 (by decide))]
  refine ⟨5, 5, t, le_rfl, st3, fun hk3 hc3 hkle3 hcle3 => ?_⟩
  refine ⟨?_, ?_, (htr .x13 (by decide)).trans hv13, ?_, ?_, ?_, ?_, ?_⟩
  · have hadd : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := by
      rw [bv_ofNat_add]; congr 1
    have hult : (BitVec.ofNat 64 (A + 32 * (k + 1))).ult (BitVec.ofNat 64 (A + 32 * N)) = decide (k + 1 < N) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_decide]; omega
    simp only [ht, Result.toState_pc, cfdVmIterB.res, E.eval, BinOp.eval, CmpOp.eval, hv29, hv30, hadd, hult, decide_eq_true_eq]
    by_cases hlast : k + 1 = N
    · rw [if_pos hlast, if_neg (by omega)]; decide
    · rw [if_neg hlast, if_pos (by omega)]; decide
  · intro r hr
    rw [htr r (by revert hr; cases r <;> decide), hrv r (by revert hr; cases r <;> decide), hur r (by revert hr; cases r <;> decide)]
  · simp only [ht, Result.toState_getReg, cfdVmIterB.res, RegFile.get, E.eval, BinOp.eval, hv29, bv_ofNat_add]; congr 1
  · intro j hj
    rw [hm_vt _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hLv j hj
  · refine ⟨?_, ?_, ?_⟩
    · rw [ht_mem, if_neg (by simpa using hne_a 0 16 (by decide) (by decide) (by decide)),
          if_neg (by simpa using hne_a 0 8 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [bv_ofNat_add, ht_mem, if_neg (hne_a 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [bv_ofNat_add, ht_mem, if_pos rfl]
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [hm_vt a (by simpa using h2), hmv a (by simpa using h1)]; rfl
  · rw [hceq]; simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.add_zero, cfdVmIterA.res] at hc0c hc1 ⊢
    exact ⟨by omega, by omega⟩

private theorem cfd_vm_loop (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52)
    (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) :
    ∀ m k X, k + m + 1 = N → ∀ s : MachineState, s.pc = cfdPC 9 →
      s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4) →
      s.getReg .x29 = BitVec.ofNat 64 (A + 32 * k) →
      s.getReg .x30 = BitVec.ofNat 64 (A + 32 * N) →
      X < 2 ^ (64 * n) → Lims s n X →
      HybRun s (pure ()) ((279 + 110 * n) * (m + 1)) (fun t _ c =>
        t.pc = cfdPC 18 ∧
        RegsPreserved [.x1, .x10, .x11, .x12, .x14, .x17, .x29] s t ∧
        (∀ i < m + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s t ∧
        Cost c ((279 + 158 * n) * (m + 1)) 0) := by
  intro m
  induction m with
  | zero =>
    intro k X hkm s hpc h13 h15 h16 h24 h29 h30 hX hL
    refine (cfd_vm_iter n A N k X hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h13 h15 h16 h24 h29 h30 hX hL).conseq (by omega) ?_
    rintro t _ c ⟨hpt, hrt, -, -, -, hnd, hmt, hct⟩ _
    rw [if_pos (by omega)] at hpt
    refine ⟨hpt, hrt, fun i hi => ?_, hmt.mono fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (List.mem_cons_self ..)
      · have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only at h2 ⊢; omega, by simpa using hct⟩
    obtain rfl : i = 0 := by omega
    simpa using hnd
  | succ m ih =>
    intro k X hkm s hpc h13 h15 h16 h24 h29 h30 hX hL
    rw [show (pure () : OracleComp HashSpec Unit) = (pure () >>= fun _ => pure ()) from by simp]
    refine ((cfd_vm_iter n A N k X hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h13 h15 h16 h24 h29 h30 hX hL).bind
      (m₂ := (279 + 110 * n) * (m + 1))
      (P₂ := fun _ _ c1 t _ c2 =>
        t.pc = cfdPC 18 ∧
        RegsPreserved [.x1, .x10, .x11, .x12, .x14, .x17, .x29] s t ∧
        (∀ i < m + 2, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s t ∧
        Cost (c1.add c2) ((279 + 158 * n) * (m + 2)) 0)
      fun u _ c1 ⟨hpu, hru, hu13, hu29, hLu, hndu, hmu, hc1⟩ _ => ?_).conseq (by ring_nf; omega)
      (fun t _ c ⟨_, _, _, _, _, _, ht, _, hceq⟩ _ => by subst hceq; exact ht)
    rw [if_neg (by omega)] at hpu
    have hX' : X / P_F < 2 ^ (64 * n) := lt_of_le_of_lt (Nat.div_le_self _ _) hX
    refine (ih (k + 1) (X / P_F) (by omega) u hpu hu13
      ((hru .x15 (by decide)).trans h15) ((hru .x16 (by decide)).trans h16)
      ((hru .x24 (by decide)).trans h24) hu29 ((hru .x30 (by decide)).trans h30) hX' hLu).conseq le_rfl ?_
    rintro t _ c2 ⟨hpt, hrt, hndt, hmt, hc2⟩ _
    refine ⟨hpt, hru.trans hrt (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun a ha => ?_, ?_⟩
    · cases i with
      | zero =>
        simp only [Nat.add_zero, pow_zero, Nat.div_one]
        exact hndu.of_memEqOutside hmt
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> simp only <;> omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] <;> simp only <;> omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] <;> simp only <;> omega)
      | succ i =>
        have h := hndt i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h
        rwa [show k + 1 + i = k + (i + 1) by omega] at h
    · have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hmt a (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only at h1 h2 ⊢ <;> omega),
          hmu a (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only at h1 h2 ⊢ <;> omega)]
    · have h1c := hc1.1; have h1b := hc1.2; have h2c := hc2.1; have h2b := hc2.2
      exact ⟨by simp only [ExecCost.add]; nlinarith, by simp only [ExecCost.add]; omega⟩

/-- Custom VM `cf_digs` (`VM_CODE_cf_digs` @ `0x2084` + native `NAT_CODE_cf_div_loop` @ `idx 1077`). -/
theorem hyb_cf_digs_nat (g : MachineState) (hpc : g.pc = 0x2084#64)
    (n A N X : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A)
    (hA2 : A + 808 ≤ 0x200000) (hN0 : 1 ≤ N) (hN : N ≤ 25)
    (h10 : g.getReg .x10 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)))
    (h11 : g.getReg .x11 = BitVec.ofNat 64 A)
    (h12 : g.getReg .x12 = BitVec.ofNat 64 (A + 32 * N))
    (hX : X < 2 ^ (64 * n)) (hL : Lims g n X) :
    HybRun g (pure ()) (264 + (110 * n + 279) * N) (fun u _ c =>
      Ret g u callerClob [(0x4000, 0x41a0), (A, A + 32 * N)] ∧
      (∀ i < N, NodeAt u (BitVec.ofNat 64 (A + 32 * i)) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
      Cost c (264 + (158 * n + 279) * N) 0) := by
  have st1 := symRun_vm_sound cfdVmPre (by simpa [cfdPC] using cfd_vm_at 0 9 (by decide)) g hpc trivial
  set u := cfdVmPre.res.toState g with hu
  have hur : RegsPreserved [.x6, .x13, .x15, .x16, .x24, .x29, .x30, .x31] g u := SymState.regsPreserved rfl g _
  have hu6 : u.getReg .x6 = g.getReg .x24 := rfl
  have hu31 : u.getReg .x31 = g.getReg .x1 := rfl
  have hu24 : u.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4) := by
    change g.getReg .x10 + 4#64 = _; rw [h10, bv_ofNat_add]
  have hlp := cfd_vm_loop n A N hn0 hn hA8 hA1 hA2 hN (N - 1) 0 X (by omega) u rfl
    rfl rfl rfl hu24 (by change g.getReg .x11 = _; simpa using h11) h12 hX hL
  refine ((HybRun.vm_steps_then st1 hlp).then_vm_steps_var (M := 2) fun v _ cv hv _ => ?_).conseq
    (by simp only [cfdVmPre.res]; rw [Nat.sub_add_cancel hN0]; ring_nf; omega) (fun _ _ _ h _ => h)
  obtain ⟨c0, c1, _, hc0c, hc0b, _, ⟨hpv, hrv, hndv, hmv, hc1⟩, _, hceq⟩ := hv
  have st3 := symRun_vm_sound cfdVmPost (cfd_vm_at 18 2 (by decide)) v hpv trivial
  set t := cfdVmPost.res.toState v with ht
  have htr : RegsPreserved [.x24] v t := SymState.regsPreserved rfl v _
  refine ⟨2, 2, t, le_rfl, st3, fun hk3 hc3 hkle3 hcle3 => ?_⟩
  refine ⟨⟨?_, ?_, fun a ha => hmv a (by simpa using ha)⟩, fun i hi => by change NodeAt v _ _; simpa using hndv i (by omega), ?_⟩
  · change v.getReg .x31 &&& ~~~1#64 = _; rw [hrv .x31 (by decide), hu31]
  · intro r hr
    by_cases h24 : r = .x24
    · subst h24; change v.getReg .x6 = g.getReg .x24; rw [hrv .x6 (by decide), hu6]
    · rw [htr r (by simp [h24]), hrv r (by revert hr h24; cases r <;> decide), hur r (by revert hr h24; cases r <;> decide)]
  · rw [hceq]; rw [Nat.sub_add_cancel hN0] at hc1
    simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.add_zero, cfdVmPre.res] at hc0c hc1 ⊢
    exact ⟨by nlinarith, by omega⟩

/-! ### Custom VM `coefs` (`VM_CODE_coefs` @ `0x1fd8 = SG_PC_mulmod + FIELD_coefs`) -/

private abbrev cfCut (off n : Nat) := (VM_CODE_coefs.drop off).take n

shrincs_block cfVmPushBlk := symRun {} (cfCut 0 2) 0x1fd8#64 8
shrincs_block cfVmTestBlk := symRun {} (cfCut 2 4) 0x1fe0#64 10
shrincs_block cfVmCapBlk := symRun {} (cfCut 6 1) 0x1ff0#64 8
shrincs_block cfVmInitABlk := symRun {} (cfCut 7 5) 0x1ff4#64 12
shrincs_block cfVmInitBBlk := symRun {} (cfCut 12 19) 0x2008#64 30
shrincs_block cfVmP1Blk := symRun {} (cfCut 31 1) 0x2054#64 8
shrincs_block cfVmP2Blk := symRun {} (cfCut 33 5) 0x205c#64 10
shrincs_block cfVmCallDigBlk := symRun {} (cfCut 38 4) 0x2070#64 10
shrincs_block cfVmToExitBlk := symRun {} (cfCut 42 1) 0x2080#64 8

private theorem cf_vm_at (off n : Nat) (hle : off + n ≤ VM_CODE_coefs.length) :
    VmCodeAt (0x1fd8#64 + BitVec.ofNat 64 (4 * off)) (cfCut off n) :=
  vmCodeAt_coefs.sub off n hle

private theorem cf_vm_save {s : MachineState} {q g H : Nat}
    (hpc : s.pc = 0x1fd8#64) (hg : 12 * g < H) (hH : H ≤ 1024)
    (hq8 : q % 8 = 0) (hqlo : VM_HI ≤ q) (hqhi : q + 80 ≤ MEMORY_BYTES)
    (hsp0 : s.getReg .x2 = BitVec.ofNat 64 (q + 80))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k cyc, k ≤ 18 ∧ cyc ≤ 21 ∧ VmSteps s k cyc t ∧ t.pc = 0x1ff4#64 ∧
      RegsPreserved [.x2, .x5, .x6, .x13] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 q ∧ t.getReg .x13 = BitVec.ofNat 64 (min 12 (H - 12 * g)) ∧
      MemEqOutside [(q, q + 80)] s t ∧
      (t.getMem (BitVec.ofNat 64 q) = s.getReg .x1 ∧
       t.getMem (BitVec.ofNat 64 (q + 8)) = s.getReg .x8 ∧
       t.getMem (BitVec.ofNat 64 (q + 16)) = s.getReg .x9 ∧
       t.getMem (BitVec.ofNat 64 (q + 24)) = s.getReg .x18 ∧
       t.getMem (BitVec.ofNat 64 (q + 32)) = s.getReg .x19 ∧
       t.getMem (BitVec.ofNat 64 (q + 40)) = s.getReg .x20 ∧
       t.getMem (BitVec.ofNat 64 (q + 48)) = s.getReg .x21 ∧
       t.getMem (BitVec.ofNat 64 (q + 56)) = s.getReg .x22 ∧
       t.getMem (BitVec.ofNat 64 (q + 64)) = s.getReg .x23 ∧
       t.getMem (BitVec.ofNat 64 (q + 72)) = s.getReg .x24) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have h2neg : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 q := by
    rw [hsp0]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have st0 := symRun_vm_sound cfVmPushBlk (by simpa using cf_vm_at 0 2 (by decide)) s hpc trivial
  set u0 := cfVmPushBlk.res.toState s with hu0
  have hu0_2 : u0.getReg .x2 = BitVec.ofNat 64 q := h2neg
  have hu0_r : RegsPreserved [.x2, .x5] s u0 := SymState.regsPreserved rfl s _
  obtain ⟨u1, st1, hp1, hr1, hm1, hS1⟩ := vm_saveTen_run (s := u0) rfl hq8 hqlo hqhi hu0_2
  have hp1' : u1.pc = 0x1fe0#64 := hp1.trans (by change (0x1fe0#64 : Word) &&& ~~~1#64 = _; decide)
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 g := (hr1 .x12 (by simp)).trans ((hu0_r .x12 (by decide)).trans h12)
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 H := (hr1 .x13 (by simp)).trans ((hu0_r .x13 (by decide)).trans h13)
  have st2 := symRun_vm_sound cfVmTestBlk (by
    have h := cf_vm_at 2 4 (by decide)
    rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 2) = 0x1fe0#64 from by decide] at h) u1 hp1' trivial
  set t1 := cfVmTestBlk.res.toState u1 with ht1
  have hr2 : RegsPreserved [.x5, .x6, .x13] u1 t1 := SymState.regsPreserved rfl u1 _
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g * 12#64 = BitVec.ofNat 64 (H - 12 * g) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have ht1_13 : t1.getReg .x13 = BitVec.ofNat 64 (H - 12 * g) := by
    change u1.getReg .x13 - u1.getReg .x12 * 12#64 = _; rw [hu1_13, hu1_12, hd]
  have ht1_5 : t1.getReg .x5 = 12#64 := rfl
  have ht1_2 : t1.getReg .x2 = BitVec.ofNat 64 q := (hr2 .x2 (by decide)).trans ((hr1 .x2 (by simp)).trans hu0_2)
  have hr_all1 : RegsPreserved [.x2, .x5, .x6, .x13] s t1 :=
    (hu0_r.trans hr1 (by decide) (by decide)).trans hr2 (fun _ h => h) (by decide)
  have hS_t1 : t1.getMem (BitVec.ofNat 64 q) = s.getReg .x1 ∧
      t1.getMem (BitVec.ofNat 64 (q + 8)) = s.getReg .x8 ∧
      t1.getMem (BitVec.ofNat 64 (q + 16)) = s.getReg .x9 ∧
      t1.getMem (BitVec.ofNat 64 (q + 24)) = s.getReg .x18 ∧
      t1.getMem (BitVec.ofNat 64 (q + 32)) = s.getReg .x19 ∧
      t1.getMem (BitVec.ofNat 64 (q + 40)) = s.getReg .x20 ∧
      t1.getMem (BitVec.ofNat 64 (q + 48)) = s.getReg .x21 ∧
      t1.getMem (BitVec.ofNat 64 (q + 56)) = s.getReg .x22 ∧
      t1.getMem (BitVec.ofNat 64 (q + 64)) = s.getReg .x23 ∧
      t1.getMem (BitVec.ofNat 64 (q + 72)) = s.getReg .x24 := hS1
  have hp_t1 : t1.pc = if H - 12 * g < 12 then 0x1ff4#64 else 0x1ff0#64 := by
    have he : (BitVec.ofNat 64 (H - 12 * g)).ult 12#64 = decide (H - 12 * g < 12) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    change (if (u1.getReg .x13 - u1.getReg .x12 * 12#64).ult 12#64 then 0x1ff4#64 else 0x1ff0#64) = _
    rw [hu1_13, hu1_12, hd, he]; split_ifs <;> simp_all
  by_cases hlt : H - 12 * g < 12
  · rw [if_pos hlt] at hp_t1
    exact ⟨t1, 17, 20, by decide, by decide, ((st0.trans st1).trans st2).of_eq rfl rfl, hp_t1, hr_all1,
      ht1_2, by rw [min_eq_right (by omega)]; exact ht1_13, hm1, hS_t1⟩
  · rw [if_neg hlt] at hp_t1
    have st3 := symRun_vm_sound cfVmCapBlk (by
      have h := cf_vm_at 6 1 (by decide)
      rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 6) = 0x1ff0#64 from by decide] at h) t1 hp_t1 trivial
    set t2 := cfVmCapBlk.res.toState t1
    have hr3 : RegsPreserved [.x13] t1 t2 := SymState.regsPreserved rfl t1 _
    exact ⟨t2, 18, 21, le_rfl, le_rfl, (((st0.trans st1).trans st2).trans st3).of_eq rfl rfl, rfl,
      hr_all1.trans hr3 (fun _ h => h) (by decide), (hr3 .x2 (by decide)).trans ht1_2,
      by rw [min_eq_left (by omega)]; exact ht1_5, hm1, hS_t1⟩

private theorem cf_vm_init {s : MachineState} {seed : BitVec 128} {l tree g m : Nat} {dst : Word}
    (hpc : s.pc = 0x1ff4#64) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 12) (hdst : CBuf dst)
    (hseed : SkSeedInMem s seed)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 m)
    (h14 : s.getReg .x14 = dst) :
    ∃ t, VmSteps s 24 24 t ∧ t.pc = 0x2054#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧
      t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧
      PrfBuf t seed tree ∧ t.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s t := by
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by
    rcases hdst with rfl | rfl | rfl <;> decide
  have hstA := symRun_vm_sound cfVmInitABlk (by
    have h := cf_vm_at 7 5 (by decide)
    rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 7) = 0x1ff4#64 from by decide] at h) s hpc (by
      simp only [Result.obligsSafe, cfVmInitABlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h14]
      rcases hdst with rfl | rfl | rfl <;> decide)
  set u := cfVmInitABlk.res.toState s with hu
  have hur : RegsPreserved [.x5, .x19, .x20] s u := SymState.regsPreserved rfl s _
  have hmA : MemEqOutside [(dst.toNat + 800, dst.toNat + 808)] s u := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton_self _)
    simp only [cfVmInitABlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, h14]
    intro eq; subst eq
    have : (dst + 800#64).toNat = dst.toNat + 800 := by rcases hdst with rfl | rfl | rfl <;> decide
    omega
  have he6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  have huL : u.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) := by
    simp only [hu, Result.toState_getMem, cfVmInitABlk.res, memEval, Addr.eval, E.eval, BinOp.eval, h13, h14, if_true]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, he6]
  have hu20 : u.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) := by
    simp only [hu, Result.toState_getReg, cfVmInitABlk.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, he6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 l := (hur .x10 (by decide)).trans h10
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 tree := (hur .x11 (by decide)).trans h11
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 g := (hur .x12 (by decide)).trans h12
  have hu19 : u.getReg .x19 = dst := h14
  have hup : u.pc = 0x2008#64 := rfl
  have huSeed : SkSeedInMem u seed :=
    ⟨(hmA 16#64 (by simp only [List.mem_singleton, forall_eq]; change 16 < dst.toNat + 800 ∨ dst.toNat + 808 ≤ 16; omega)).trans hseed.1,
     (hmA 24#64 (by simp only [List.mem_singleton, forall_eq]; change 24 < dst.toNat + 800 ∨ dst.toNat + 808 ≤ 24; omega)).trans hseed.2⟩
  clear_value u
  have hstB := symRun_vm_sound cfVmInitBBlk (by
    have h := cf_vm_at 12 19 (by decide)
    rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 12) = 0x2008#64 from by decide] at h) u hup (by
      simp only [Result.obligsSafe, cfVmInitBBlk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set v := cfVmInitBBlk.res.toState u with hv
  have hvr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18] u v := SymState.regsPreserved rfl u _
  have hmB : MemEqOutside [(0x1000, 0x1040)] u v := by
    refine SymState.memEqOutside u _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton_self _)
    simp only [cfVmInitBBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; rintro rfl; revert h0; decide)
  refine ⟨v, hstA.trans hstB, rfl, hur.trans hvr (by decide) (by decide), ?_, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, rfl, (hvr .x19 (by decide)).trans hu19, (hvr .x20 (by decide)).trans hu20, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide)]
    simp only [hv, Result.toState_getReg, cfVmInitBBlk.res, RegFile.get, E.eval, BinOp.eval, hu10, hu12]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
        show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero, BitVec.or_comm, BitVec.or_assoc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hv, Result.toState_getMem, cfVmInitBBlk.res, memEval, Addr.eval, E.eval, hu11, huSeed.1, huSeed.2]
  · rw [hmB _ (by simp only [List.mem_singleton, forall_eq]; rcases hdst with rfl | rfl | rfl <;> decide)]
    exact huL
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (hmB a (by simpa using h1)).trans (hmA a (by simpa using h2))

private theorem cf_vm_turn (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 13)
    (s : MachineState) (hpc : s.pc = 0x2054#64) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0)
    (hR : PrfRegs s) (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    HybRun s (hQuery (wirePrfHt l tree g c seed)) 170 (fun t a k =>
      t.pc = (if r = 0 then 0x2070#64 else 0x2054#64) ∧ RegsPreserved prfClob s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧
      Cost k 169 1) := by
  obtain ⟨h5, h7, h10, h11⟩ := hR
  have st1 := symRun_vm_sound cfVmP1Blk (by
    have h := cf_vm_at 31 1 (by decide)
    rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 31) = 0x2054#64 from by decide] at h) s hpc (by
      simp only [Result.obligsSafe, cfVmP1Blk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, BitVec.add_zero]; decide)
  set t1 := cfVmP1Blk.res.toState s with ht1
  have hr1 : ∀ reg, t1.getReg reg = s.getReg reg := fun reg => SymState.regsPreserved (clob := []) rfl s _ reg (by simp)
  have hm1_eq : t1.getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    simp only [ht1, Result.toState_getMem, cfVmP1Blk.res, memEval, Addr.eval, E.eval, RegFile.get, h10, BitVec.add_zero, h6, if_true]
  have hm1_ne : ∀ m, m ≠ 0x1000#64 → t1.getMem m = s.getMem m := fun m hm => by
    simp only [ht1, Result.toState_getMem, cfVmP1Blk.res, memEval, Addr.eval, E.eval, h10, BitVec.add_zero, if_neg hm]
  have hp1 : t1.pc = 0x2058#64 := rfl
  clear_value t1
  obtain ⟨uo, hpc_ec, hpc_ec4, hpc_eclt, huo_at, huo_ok⟩ := vmCodeAt_coefs.ecall_at 32 rfl
  have hp1' : t1.pc = 0x1fd8#64 + BitVec.ofNat 64 (4 * 32) := hp1.trans (by decide)
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true :=
    hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1
      ((hr1 _).trans h10) ((hr1 _).trans h11) ((hr1 _).trans h12)
      le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hsf : SafeHash t1 := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [hr1, hr1, h10, h11]; unfold VM_LO; decide
    · rw [hr1, h12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega
  have hq : hashInput t1 = wirePrfHt l tree g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((hr1 _).trans h10) ((hr1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm1_eq
    · exact (hm1_ne _ (by decide)).trans b1
    · exact (hm1_ne _ (by decide)).trans b2
    · exact (hm1_ne _ (by decide)).trans b3
    · exact (hm1_ne _ (by decide)).trans b4
    · exact (hm1_ne _ (by decide)).trans b5
    · exact (hm1_ne _ (by decide)).trans b6
    · exact (hm1_ne _ (by decide)).trans b7
  have h_ec := HybRun.of_vm_hash (g := t1) (q := wirePrfHt l tree g c seed) (u := uo)
    (hp1'.symm ▸ ⟨hpc_ec, hpc_ec4, hpc_eclt⟩) (hp1'.symm ▸ huo_at) (hp1'.symm ▸ huo_ok)
    ((hr1 _).trans h5) hva hsf hq
  have h_bl : (wirePrfHt l tree g c seed).blocks = 1 := mkQuery_blocks 1 le_rfl _
  have hrun := (HybRun.vm_steps_then st1 h_ec).then_vm_steps_var (M := 5)
    (Q := fun t a k =>
      t.pc = (if r = 0 then 0x2070#64 else 0x2054#64) ∧ RegsPreserved prfClob s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧
      Cost k 169 1) (fun g1 a c_mid hmid _ => by
    obtain ⟨c0, c1, hc0s, hc0c, hc0b, hc0ca, ⟨hg1, hc1s, hc1c, hc1b, hc1ca⟩, _, hceq⟩ := hmid
    subst hg1
    have hwo := writeHash_getMem_words t1 a
    have hwn := writeHash_getMem_ne t1 a
    have e12 := (hr1 .x12).trans h12
    rw [e12] at hwo hwn
    have rz : ∀ reg, (writeHash t1 a).getReg reg = s.getReg reg := fun reg => (writeHash_getReg t1 a reg).trans (hr1 reg)
    have pz : (writeHash t1 a).pc = 0x205c#64 := by rw [writeHash_pc, hp1]; decide
    set z := writeHash t1 a
    have st3 := symRun_vm_sound cfVmP2Blk (by
      have h := cf_vm_at 33 5 (by decide)
      rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 33) = 0x205c#64 from by decide] at h) z pz trivial
    obtain ⟨g1_dec, g2_dec⟩ := ge_dec r (by omega)
    refine ⟨5, 5, cfVmP2Blk.res.toState z, le_rfl, st3, fun hk3 hc3 hkle3 hcle3 => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Result.toState_pc, cfVmP2Blk.res, E.eval, BinOp.eval, rz, h13, g1_dec, decide_eq_true_eq]
      by_cases h0 : r = 0
      · rw [if_pos h0, if_neg (by omega)]
      · rw [if_neg h0, if_pos h0]
    · intro reg hreg
      exact (SymState.regsPreserved (clob := prfClob) (st := cfVmP2Blk.res.st) rfl z _ reg hreg).trans (rz reg)
    · simp only [Result.toState_getReg, cfVmP2Blk.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
      exact hdr_succ l g c (by omega)
    · simp only [Result.toState_getReg, cfVmP2Blk.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
      exact bv_ofNat_add _ 32
    · simp only [Result.toState_getReg, cfVmP2Blk.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
      exact bv_ofNat_add _ 24
    · intro r' hr'
      simp only [Result.toState_getReg, cfVmP2Blk.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
      exact g2_dec r' hr'
    · intro i hi
      change z.getMem _ = _
      rw [← bv_ofNat_add]
      interval_cases i
      · exact (congrArg z.getMem (BitVec.add_zero _)).trans hwo.1
      · exact hwo.2.1
      · exact hwo.2.2.1
      · exact hwo.2.2.2
    · intro m hm
      have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      have hk : ∀ k < 32, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 k := by
        rintro k hk rfl
        rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
      change z.getMem m = s.getMem m
      rw [hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), hm1_ne]
      rintro rfl; exact absurd h1 (by decide)
    · rw [hceq]; simp only [Cost, ExecCost.add, cfVmP1Blk.res, h_bl, hc0b] at hc0c hc1c hc1b ⊢
      rw [hc1b]; simp only [Nat.zero_add, Nat.add_zero, Nat.mul_one]; exact ⟨by omega, by omega⟩)
  exact hrun.conseq (by decide) fun _ _ _ h _ => h

private theorem cf_vm_prf (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 13 → ∀ s : MachineState, s.pc = 0x2054#64 → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 →
      PrfRegs s → s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r →
      PrfBuf s seed tree →
      HybRun s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (170 * (r + 1)) (fun t as k =>
        t.pc = 0x2070#64 ∧ RegsPreserved prfClob s t ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧
        as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        Cost k (169 * (r + 1)) (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_vm_turn seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, hc⟩, rfl⟩ _
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by simpa using hc⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_vm_turn seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1))
      (m₂ := 170 * (r + 1))
      (P₂ := fun t a _ u bs k =>
        ∃ as, (u.pc = 0x2070#64 ∧ RegsPreserved prfClob t u ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧
          as.length = r + 1 ∧
          (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
          MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
          Cost k (169 * (r + 1)) (r + 1)) ∧ bs = a :: as) (by
        rintro t a _ ⟨pt, rt, e6, e12, -, e13, wt, mt, -⟩ _
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11⟩ := hR
        exact (ih (c + 1) (by omega) t pt e6
          ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11⟩
          e12 (e13 r rfl)
          ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
           (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4,
           (hM _ (by decide) (by decide)).trans b5, (hM _ (by decide) (by decide)).trans b6,
           (hM _ (by decide) (by decide)).trans b7⟩).map (fun as => a :: as))
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, hk1⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, hk2⟩, rfl⟩, -, rfl⟩ _
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro rng hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro rng hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [Cost, ExecCost.add, Nat.mul_add] at hk1 hk2 ⊢
      exact ⟨by omega, by omega⟩

/-- Custom VM `coefs` (`VM_CODE_coefs` @ `0x1fd8 = SG_PC_mulmod + FIELD_coefs` + VM `cf_digs` + native `cf_div_loop`). -/
theorem hyb_coefs_nat (g : MachineState) (hpc : g.pc = SG_PC_mulmod + FIELD_coefs)
    (seed : BitVec 128) (l tree grp : Nat) (dst : Word) (hl : l < 4) (hg : grp < nGrps l) (hdst : CBuf dst)
    (hsp : StackOK g 80) (hvm_sp : VM_HI + 80 ≤ (g.getReg .x2).toNat)
    (hseed : SkSeedInMem g seed)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 l) (ha1 : g.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : g.getReg .x12 = BitVec.ofNat 64 grp) (ha3 : g.getReg .x13 = BitVec.ofNat 64 (htN l))
    (ha4 : g.getReg .x14 = dst) :
    HybRun g (coefsM seed l tree grp) (42 + 216500 + 18) (fun u cs c =>
      Ret g u callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] ∧
      CoefAt u dst cs ∧ cs.length = grpCoefs l grp ∧ Cost c 216560 13) := by
  have hH : htN l ≤ 1024 := (by decide : ∀ l < 4, htN l ≤ 1024) l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by
    rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 12 * grp < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l grp := by unfold grpLeaves; omega
  have hm4 : grpLeaves l grp ≤ 12 := by unfold grpLeaves; omega
  obtain ⟨hs8, hs2, hs3⟩ := hsp
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (g.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have hsp_eq : g.getReg .x2 = BitVec.ofNat 64 (q + 80) := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hq.symm
  have hstk_q : stk g 80 = (q, q + 80) := by unfold stk; rw [← hq, Nat.add_sub_cancel]
  obtain ⟨t1, k1, cyc1, hk1, hcyc1, st1, hp1, hr1, h2_1, h13_1, hm1_out, hS1⟩ :=
    cf_vm_save (hpc.trans (by decide)) hg4 hH (by omega) (by omega) (by omega) hsp_eq ha2 ha3
  rw [show min 12 (htN l - 12 * grp) = grpLeaves l grp from rfl] at h13_1
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l grp = m at *
  have hseed1 : SkSeedInMem t1 seed :=
    hseed.of_memEqOutside hm1_out
      (fun rng hr => by rw [List.mem_singleton.1 hr]; left; unfold VM_HI at *; omega)
      (fun rng hr => by rw [List.mem_singleton.1 hr]; left; unfold VM_HI at *; omega)
  obtain ⟨t2, st2, hp2, hr2, hf6, hfR, hf12, hf18, hf19, hf20, hfB, hfL, hm2⟩ :=
    cf_vm_init hp1 hl (by omega) hm4 hdst hseed1
      ((hr1 .x10 (by decide)).trans ha0) ((hr1 .x11 (by decide)).trans ha1)
      ((hr1 .x12 (by decide)).trans ha2) h13_1 ((hr1 .x14 (by decide)).trans ha4)
  have hkeep_q : ∀ {u1 u2 : MachineState} {rs : List (Nat × Nat)}, MemEqOutside rs u1 u2 →
      (∀ rng ∈ rs, rng.2 ≤ 0x200000) →
      (u1.getMem (BitVec.ofNat 64 q) = g.getReg .x1 ∧
       u1.getMem (BitVec.ofNat 64 (q + 8)) = g.getReg .x8 ∧
       u1.getMem (BitVec.ofNat 64 (q + 16)) = g.getReg .x9 ∧
       u1.getMem (BitVec.ofNat 64 (q + 24)) = g.getReg .x18 ∧
       u1.getMem (BitVec.ofNat 64 (q + 32)) = g.getReg .x19 ∧
       u1.getMem (BitVec.ofNat 64 (q + 40)) = g.getReg .x20 ∧
       u1.getMem (BitVec.ofNat 64 (q + 48)) = g.getReg .x21 ∧
       u1.getMem (BitVec.ofNat 64 (q + 56)) = g.getReg .x22 ∧
       u1.getMem (BitVec.ofNat 64 (q + 64)) = g.getReg .x23 ∧
       u1.getMem (BitVec.ofNat 64 (q + 72)) = g.getReg .x24) →
      (u2.getMem (BitVec.ofNat 64 q) = g.getReg .x1 ∧
       u2.getMem (BitVec.ofNat 64 (q + 8)) = g.getReg .x8 ∧
       u2.getMem (BitVec.ofNat 64 (q + 16)) = g.getReg .x9 ∧
       u2.getMem (BitVec.ofNat 64 (q + 24)) = g.getReg .x18 ∧
       u2.getMem (BitVec.ofNat 64 (q + 32)) = g.getReg .x19 ∧
       u2.getMem (BitVec.ofNat 64 (q + 40)) = g.getReg .x20 ∧
       u2.getMem (BitVec.ofNat 64 (q + 48)) = g.getReg .x21 ∧
       u2.getMem (BitVec.ofNat 64 (q + 56)) = g.getReg .x22 ∧
       u2.getMem (BitVec.ofNat 64 (q + 64)) = g.getReg .x23 ∧
       u2.getMem (BitVec.ofNat 64 (q + 72)) = g.getReg .x24) := by
    intro u1 u2 rs hm hlo hS
    have eqk : ∀ k < 80, u2.getMem (BitVec.ofNat 64 (q + k)) = u1.getMem (BitVec.ofNat 64 (q + k)) := fun k hk =>
      hm _ fun rng hr => by have := hlo rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]; right; unfold VM_HI at *; omega
    have eq0 := eqk 0 (by decide); rw [Nat.add_zero] at eq0
    exact ⟨eq0.trans hS.1, (eqk 8 (by decide)).trans hS.2.1, (eqk 16 (by decide)).trans hS.2.2.1,
      (eqk 24 (by decide)).trans hS.2.2.2.1, (eqk 32 (by decide)).trans hS.2.2.2.2.1,
      (eqk 40 (by decide)).trans hS.2.2.2.2.2.1, (eqk 48 (by decide)).trans hS.2.2.2.2.2.2.1,
      (eqk 56 (by decide)).trans hS.2.2.2.2.2.2.2.1, (eqk 64 (by decide)).trans hS.2.2.2.2.2.2.2.2.1,
      (eqk 72 (by decide)).trans hS.2.2.2.2.2.2.2.2.2⟩
  have hS2 := hkeep_q hm2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega) hS1
  have hprf := cf_vm_prf seed l tree grp m 0 (by omega) t2 hp2 hf6 hfR hf12 ((hr2 .x13 (by decide)).trans h13_1) hfB
  have htail := hprf.bind (ideal₂ := fun as => pure (coefsOf (2 * m + 1) (joinAns as)))
    (m₂ := 24 * 4 + (264 + (110 * (4 * (m + 1)) + 279) * (2 * m + 1)) + 24 * 15) (fun t3 as c3 ht3 _ => by
      obtain ⟨hp3, hr3, hg9, hlen, hw, hm3, hc3⟩ := ht3
      have hst3 := symRun_vm_sound cfVmCallDigBlk (by
        have h := cf_vm_at 38 4 (by decide)
        rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 38) = 0x2070#64 from by decide] at h) t3 hp3 trivial
      set t3' := cfVmCallDigBlk.res.toState t3 with ht3'
      have hr3' : RegsPreserved [.x1, .x10, .x11, .x12] t3 t3' := SymState.regsPreserved rfl t3 _
      have hm3'' : ∀ a, t3'.getMem a = t3.getMem a := fun _ => rfl
      have hL : Lims t3' (4 * (m + 1)) (joinAns as) := fun j hj => by
        have hdm := Nat.div_add_mod j 4
        have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
        have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
        rw [hdm] at h
        rw [hm3'', h, ← h']
        congr 2; omega
      have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
      have hdig := hyb_cf_digs_nat t3' rfl (4 * (m + 1)) dst.toNat (2 * m + 1) (joinAns as)
        (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (by omega)
        (by change t3.getReg .x9 = _; rw [hg9]; congr 1; omega)
        (by change t3.getReg .x19 = _; rw [hr3 .x19 (by decide), hf19, hA'])
        (by change t3.getReg .x20 = _; rw [hr3 .x20 (by decide), hf20])
        hX hL
      have hdig' := (HybRun.vm_steps_then hst3 hdig).map (fun _ => coefsOf (2 * m + 1) (joinAns as))
      have hm3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0)] t2 t3 := hm3.mono fun a ha rng hr => by
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
      have hS3 := hkeep_q hm3' (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega) hS2
      refine (hdig'.then_vm_steps_var (M := 15)
        (Q := fun u cs c =>
          Ret g u callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] ∧
          CoefAt u dst cs ∧ cs.length = 2 * m + 1 ∧
          c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + (24 * 4 + (264 + (158 * (4 * (m + 1)) + 279) * (2 * m + 1)) + 24 * 15) ∧
          c.blocks = 0)
        (fun t4 cs c4 h4 _ => by
        obtain ⟨_, ⟨c3a, c3b, hc3as, hc3ac, hc3ab, _, ⟨⟨hp4, hr4, hm4_out⟩, hnd4, hc4b⟩, _, hceq4⟩, rfl⟩ := h4
        have hp4' : t4.pc = 0x2080#64 := hp4.trans (by change (0x2080#64 : Word) &&& ~~~1#64 = _; decide)
        have st_jmp := symRun_vm_sound cfVmToExitBlk (by
          have h := cf_vm_at 42 1 (by decide)
          rwa [show (0x1fd8#64 : Word) + BitVec.ofNat 64 (4 * 42) = 0x2080#64 from by decide] at h) t4 hp4' trivial
        set t4' := cfVmToExitBlk.res.toState t4
        have hr4' : RegsPreserved [] t4 t4' := SymState.regsPreserved rfl t4 _
        have hm4' : ∀ a, t4'.getMem a = t4.getMem a := fun _ => rfl
        have hS4 := hkeep_q hm4_out (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega) hS3
        have ht4'_2 : t4'.getReg .x2 = BitVec.ofNat 64 q :=
          (hr4' .x2 (by simp)).trans ((hr4 .x2 (by decide)).trans ((hr3' .x2 (by decide)).trans
            ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans h2_1))))
        obtain ⟨t5, st5, hp5, hr5, hv5, hm5⟩ := vm_cf_exit_run (s0 := g) (s := t4') (q := q)
          rfl (by omega) (by omega) (by omega) hsp_eq ht4'_2 hS4
        refine ⟨15, 15, t5, le_rfl, (st_jmp.trans st5).of_eq rfl rfl, fun hk5 hc5 hkle5 hcle5 => ?_⟩
        refine ⟨⟨hp5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
        · intro r hr
          by_cases hs : r ∈ [Reg.x8, .x24, .x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
          · exact hv5 r hs
          · rw [hr5 r (by revert hr hs; cases r <;> decide),
                hr4' r (by simp),
                hr4 r (by revert hr hs; cases r <;> decide),
                hr3' r (by revert hr hs; cases r <;> decide),
                hr3 r (by revert hr hs; cases r <;> decide),
                hr2 r (by revert hr hs; cases r <;> decide),
                hr1 r (by revert hr hs; cases r <;> decide)]
        · intro a ha
          have h1 := ha _ (List.mem_cons_self ..)
          have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          simp only [hstk_q] at h1 h2 h3 h4
          rw [hm5 a, hm4' a, hm4_out a, hm3'' a, hm3' a, hm2 a, hm1_out a]
          · intro rng hr; rw [List.mem_singleton.1 hr]; exact h4
          all_goals intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega
        · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
          · rw [coefsOf_length] at hi
            have h := hnd4 i (by omega)
            rw [← coefsOf_getD (2 * m + 1) _ i hi, ← bv_ofNat_add, hA'] at h
            simpa only [NodeAt, hm5, hm4'] using h
          · rw [coefsOf_length, hm5, hm4', hm4_out, hm3'', hm3', hfL]
            · rfl
            all_goals
              intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, add_nat (by omega)]
              rcases hr with rfl | rfl <;> simp only <;> omega
        · rw [hceq4]; simp only [Cost, ExecCost.add, cfVmCallDigBlk.res, hc3ab, Nat.zero_add, Nat.add_zero] at hc3ac hc4b ⊢
          omega
        · rw [hceq4]; simp only [Cost, ExecCost.add, hc3ab] at hc4b ⊢; omega)).conseq (by simp only [cfVmCallDigBlk.res]; omega) (fun _ _ _ h _ => h))
  have hfull := HybRun.vm_steps_then (st1.trans st2) htail
  refine hfull.conseq (by interval_cases m <;> omega) ?_
  rintro u cs c ⟨c0, c1, _, hc0c, hc0b, _, ⟨_, _, c3, c4, ⟨_, _, _, _, _, _, hc3⟩, _, ⟨hret, hco, hlen, hc4c, hc4b⟩, _, rfl⟩, _, rfl⟩ _
  refine ⟨hret, hco, hlen, ?_, ?_⟩
  · simp only [ExecCost.add]
    have h3c := hc3.1; have h3b := hc3.2
    interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] at h3c hc4c ⊢ <;> omega
  · simp only [ExecCost.add]; have := hc3.2; omega

end ShrincsGolfCandidate.S2769.Machine.SgNat
