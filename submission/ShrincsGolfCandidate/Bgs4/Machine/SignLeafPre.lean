import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeLeaf
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# `S = 2,889 B` sign-side leaf helpers (`SignLeafPre.lean`)

1. `T3TableAt`: predicate for the precomputed layer-3 tree `T_3[d][i]` (`d < 9`, `i < 2^(9 - d)`)
   in `[0x20000, 0x44000)`.
2. `computeSingleHtLeaf_spec`: RV64IM spec for `compute_single_ht_leaf` (`126` insns at
   `AutoLayout.SG_PC_compute_single_ht_leaf = 0x2d6c`), lockstep-simulating `Scheme.leafM skSeed layer tree leaf none`.
3. `computeL3SignedLeaf_spec`: RV64IM spec for `compute_l3_signed_leaf` (`103` insns at
   `AutoLayout.SG_PC_compute_l3_signed_leaf = 0x31e8`), copying `l3AuthPathOf t3 leaf` to `NARR[172..181)`
   and lockstep-simulating `Scheme.leafSkipM skSeed 3 0 leaf vf` into `NARR[11]` + `NARR[120..141)`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Precomputed `T_3` table invariant (`[0x20000, 0x44000)`) -/

abbrev ADDR_SEED : Word := 0x2a00#64
abbrev ADDR_PAIRBUF : Word := 0x2a00#64

def ADDR_T3 : Word := 0x20000#64

def t3Slot (d i : Nat) : Word :=
  ADDR_T3 + BitVec.ofNat 64 (d * 0x4000 + i * 32)

/-- Precomputed layer-3 hypertree `T_3` levels `d = 0..8` stored at `0x20000 + d * 0x4000 + i * 32`. -/
def T3TableAt (t3 : Nat → Nat → Node) (s : MachineState) : Prop :=
  ∀ d < 9, ∀ i < 2 ^ (9 - d),
    s.getMem (t3Slot d i) = nodeLo0 (t3 d i) ∧
    s.getMem (t3Slot d i + 8#64) = nodeLo1 (t3 d i) ∧
    s.getMem (t3Slot d i + 16#64) = BitVec.ofNat 64 (nodeHiBit (t3 d i))

theorem t3Slot_toNat (d i k : Nat) (hd : d < 9) (hi : i < 2 ^ (9 - d)) (hk : k ≤ 16) :
    (t3Slot d i + BitVec.ofNat 64 k).toNat = 0x20000 + d * 0x4000 + i * 32 + k := by
  have hpow : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - d ≤ 9)
  simp only [t3Slot, ADDR_T3, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem T3TableAt.of_memEqOutside {t3 : Nat → Nat → Node} {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : T3TableAt t3 s) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, r.2 ≤ 0x20000 ∨ 0x44000 ≤ r.1) : T3TableAt t3 t := by
  intro d hd i hi
  have hpow : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - d ≤ 9)
  have hkey : ∀ k ≤ 16, t.getMem (t3Slot d i + BitVec.ofNat 64 k) = s.getMem (t3Slot d i + BitVec.ofNat 64 k) := by
    intro k hk
    apply hm; intro r hrr
    rw [t3Slot_toNat d i k hd hi hk]
    rcases hr r hrr with hle | hge
    · right; omega
    · left; omega
  obtain ⟨h0, h8, h16⟩ := h d hd i hi
  exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (hkey 0 (by omega)).trans (by simpa using h0),
    (hkey 8 (by omega)).trans h8, (hkey 16 (by omega)).trans h16⟩

theorem T3TableAt.of_getMem_eq {t3 : Nat → Nat → Node} {s t : MachineState}
    (h : T3TableAt t3 s) (hm : ∀ a : Word, 0x20000 ≤ a.toNat → a.toNat < 0x44000 → t.getMem a = s.getMem a) :
    T3TableAt t3 t := by
  intro d hd i hi
  have hpow : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - d ≤ 9)
  obtain ⟨h0, h8, h16⟩ := h d hd i hi
  have hkey : ∀ k ≤ 16, t.getMem (t3Slot d i + BitVec.ofNat 64 k) = s.getMem (t3Slot d i + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (by rw [t3Slot_toNat d i k hd hi hk]; omega) (by rw [t3Slot_toNat d i k hd hi hk]; omega)
  exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (hkey 0 (by omega)).trans (by simpa using h0),
    (hkey 8 (by omega)).trans h8, (hkey 16 (by omega)).trans h16⟩

/-! ### 2. `compute_single_ht_leaf` (`SG_PC_compute_single_ht_leaf = 0x2d6c`, `126` insns) -/

def cslCode : List (BitVec 32) := signCode_compute_single_ht_leaf
theorem cslCode_len : cslCode.length = 126 := rfl

def cslB : Word := AutoLayout.SG_PC_compute_single_ht_leaf
theorem cslB_al : cslB.toNat % 4 = 0 := by decide

def cslBlkPro     : List (BitVec 32) := cslCode.take 17
def cslBlkPrfBody : List (BitVec 32) := (cslCode.drop 19).take 24
def cslBlkEvenEnd : List (BitVec 32) := (cslCode.drop 44).take 11
def cslBlkOddChk  : List (BitVec 32) := (cslCode.drop 17).take 2
def cslBlkOddLd   : List (BitVec 32) := (cslCode.drop 55).take 4
def cslBlkChPre   : List (BitVec 32) := (cslCode.drop 59).take 10
def cslBlkChPost  : List (BitVec 32) := (cslCode.drop 70).take 10
def cslBlkLeafHdr : List (BitVec 32) := (cslCode.drop 80).take 14
def cslBlkZpSet   : List (BitVec 32) := (cslCode.drop 100).take 5
def cslBlkEpi     : List (BitVec 32) := (cslCode.drop 115).take 10

shrincs_block cslSymPro     := symRun {} cslBlkPro     0x1000#64 22
shrincs_block cslSymPrfBody := symRun {} cslBlkPrfBody 0x1000#64 30
shrincs_block cslSymEvenEnd := symRun {} cslBlkEvenEnd 0x1000#64 16
shrincs_block cslSymOddChk  := symRun {} cslBlkOddChk  0x1000#64 6
shrincs_block cslSymOddLd   := symRun {} cslBlkOddLd   0x1000#64 8
shrincs_block cslSymChPre   := symRun {} cslBlkChPre   0x1000#64 14
shrincs_block cslSymChPost  := symRun {} cslBlkChPost  0x1000#64 14
shrincs_block cslSymLeafHdr := symRun {} cslBlkLeafHdr 0x1000#64 18
shrincs_block cslSymZpSet   := symRun {} cslBlkZpSet   0x1000#64 8
shrincs_block cslSymEpi     := symRun {} cslBlkEpi     0x1000#64 14

theorem cslIndepPro     : allPcIndep cslBlkPro     = true := rfl
theorem cslIndepPrfBody : allPcIndep cslBlkPrfBody = true := rfl
theorem cslIndepEvenEnd : allPcIndep cslBlkEvenEnd = true := rfl
theorem cslIndepOddChk  : allPcIndep cslBlkOddChk  = true := rfl
theorem cslIndepOddLd   : allPcIndep cslBlkOddLd   = true := rfl
theorem cslIndepChPre   : allPcIndep cslBlkChPre   = true := rfl
theorem cslIndepChPost  : allPcIndep cslBlkChPost  = true := rfl
theorem cslIndepLeafHdr : allPcIndep cslBlkLeafHdr = true := rfl
theorem cslIndepZpSet   : allPcIndep cslBlkZpSet   = true := rfl
theorem cslIndepEpi     : allPcIndep cslBlkEpi     = true := rfl

theorem cslPresPro     : regFilePreserved [.x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] cslSymPro.res.st.regs = true := rfl
theorem cslPresPrfBody : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] cslSymPrfBody.res.st.regs = true := rfl
theorem cslPresEvenEnd : regFilePreserved [.x6, .x7, .x14, .x15, .x28] cslSymEvenEnd.res.st.regs = true := rfl
theorem cslPresOddChk  : regFilePreserved [.x5] cslSymOddChk.res.st.regs = true := rfl
theorem cslPresOddLd   : regFilePreserved [.x6, .x14, .x15] cslSymOddLd.res.st.regs = true := rfl
theorem cslPresChPre   : regFilePreserved [.x7, .x10, .x11, .x12, .x13, .x16, .x17] cslSymChPre.res.st.regs = true := rfl
theorem cslPresChPost  : regFilePreserved [.x5, .x6, .x21, .x23] cslSymChPost.res.st.regs = true := rfl
theorem cslPresLeafHdr : regFilePreserved [.x5, .x6, .x7, .x28, .x29] cslSymLeafHdr.res.st.regs = true := rfl
theorem cslPresZpSet   : regFilePreserved [.x11, .x29] cslSymZpSet.res.st.regs = true := rfl
theorem cslPresEpi     : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] cslSymEpi.res.st.regs = true := rfl

theorem cslMemOddChk : cslSymOddChk.res.st.mem = [] := rfl
theorem cslMemOddLd  : cslSymOddLd.res.st.mem  = [] := rfl
theorem cslMemChPre  : cslSymChPre.res.st.mem  = [] := rfl
theorem cslMemZpSet  : cslSymZpSet.res.st.mem  = [] := rfl
theorem cslMemEpi    : cslSymEpi.res.st.mem    = [] := rfl

theorem codeAt_csl : CodeAt signImage cslB cslCode := AutoLayout.codeAt_SG_compute_single_ht_leaf

theorem csl_cp_eq    : (cslCode.drop 94).take 6  = hbtBlkLeafCp  := rfl
theorem csl_zp_eq    : (cslCode.drop 105).take 3 = hbtBlkLeafZp  := rfl
theorem csl_pre_eq   : (cslCode.drop 108).take 4 = hbtBlkLeafPre := rfl
theorem csl_red56_eq : (cslCode.drop 113).take 1 = hbtBlkRed56   := rfl

def cslBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x23, .x28, .x29, .x30, .x31]

def cslClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def cslMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 80, sp.toNat)]

/-- Copy loop (`csl_cp`, `w[94..100)`): copies `rem` qwords from `EBUF + 8*done` to `HBUF + 16 + 8*done`. -/
private theorem cslCopyLoop_spec :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem ≤ 48 →
      s.pc = cslB + BitVec.ofNat 64 (4 * 94) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps signImage s (6 * rem) (6 * rem) t ∧
        t.pc = cslB + BitVec.ofNat 64 (4 * 100) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + rem)) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + rem))] s t := by
  have hsub : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 94)) hbtBlkLeafCp := by
    have := CodeAt.sub codeAt_csl 94 6 (by decide); rwa [csl_cp_eq] at this
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hbound hpc hx7 hx28 hx29
    have haSrc : (ADDR_EBUF + BitVec.ofNat 64 (8 * done)).toNat = 0x2800 + 8 * done := by
      simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, hx28, BitVec.add_zero]
      exact ⟨accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega),
        accessValid_of_nat _ 8 (by rw [haSrc]; unfold MEMORY_BYTES; omega) (by rw [haSrc]; omega)⟩
    have hst1 := symRun_reloc hbtSymLeafCp hbtIndepLeafCp hsub s hpc hobl
    set s1 := hbtSymLeafCp.res.st.toState s (hbtSymLeafCp.res.pc.eval s + (cslB + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved hbtPresLeafCp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha; have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + 1)) (by simp)
      simp only [hbtSymLeafCp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp [s1, SymState.toState_getMem, hbtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28]
    have hrem_sub : BitVec.ofNat 64 (8 * (rem' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem') := by
      have := bv_ofNat_add_neg8 (n := 8 * (rem' + 1)) (by omega) (by omega)
      simpa [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] using this
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29, hrem_sub]
    have hs1_7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 8 * done + 8 = 8 * (done + 1) by omega]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hstp : hbtSymLeafCp.res.steps = 6 := rfl
    have hcyc : hbtSymLeafCp.res.cycles = 6 := rfl
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, hs1_28, ?_, hregs1, hmem1⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, Nat.mul_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx cslB 94 6
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]; exact hs1_wrote
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hpc1 : s1.pc = cslB + BitVec.ofNat 64 (4 * 94) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, bne_iff_ne.mpr hne0, ↓reduceIte]
        exact bv_reloc_idx cslB 94 0
      obtain ⟨t, hst2, htpc, ht28, htMem, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_7 hs1_28 hs1_29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc,
        by rw [ht28, show done + 1 + (rem'' + 1) = done + (rem'' + 1 + 1) by omega], ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        fun a ha => by
          have ha' := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + (rem'' + 1 + 1))) (by simp)
          rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
              hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hmem2 _ (fun r hr => by
            simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
        | succ j' =>
          have h1 := htMem j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at h1
          rw [h1, hmem1 _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]

/-- Generic zero-pad loop (`sd zero, 0(t3); addi t3, t3, 8; bltu t3, t4, -8`): works for both `csl_zp` and `pt3_zp`. -/
theorem zeroPadLoop_spec {image : Image} {base : Word} (k : Nat)
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * k)) hbtBlkLeafZp) :
    ∀ (rem startOff : Nat) (s : MachineState),
      1 ≤ rem → startOff + 8 * rem ≤ 0x1c0 → startOff % 8 = 0 →
      s.pc = base + BitVec.ofNat 64 (4 * k) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 startOff →
      s.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (startOff + 8 * rem) →
      ∃ t : MachineState,
        Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (k + 3)) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (startOff + 8 * j)) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1000 + startOff, 0x1000 + startOff + 8 * rem)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro startOff s _ hbound halign hpc hx28 hx29
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 startOff).toNat = 0x1000 + startOff := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega)
    have hst1 := symRun_reloc hbtSymLeafZp hbtIndepLeafZp hsub s hpc hobl
    set s1 := hbtSymLeafZp.res.st.toState s (hbtSymLeafZp.res.pc.eval s + (base + BitVec.ofNat 64 (4 * k) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved hbtPresLeafZp s _
    have hmem1 : MemEqOutside [(0x1000 + startOff, 0x1000 + startOff + 8)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha; have h1 := ha (0x1000 + startOff, 0x1000 + startOff + 8) (by simp)
      simp only [hbtSymLeafZp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 startOff) = 0#64 := by
      simp [s1, SymState.toState_getMem, hbtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (startOff + 8) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 startOff + 8#64)
        (ADDR_HBUF + BitVec.ofNat 64 (startOff + 8 * (rem' + 1))) = decide (0 < rem') := by
      rw [BitVec.ult_eq_decide]
      have h1 : (ADDR_HBUF + BitVec.ofNat 64 startOff + 8#64).toNat = 0x1000 + startOff + 8 := by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : (ADDR_HBUF + BitVec.ofNat 64 (startOff + 8 * (rem' + 1))).toNat =
          0x1000 + startOff + 8 * (rem' + 1) := by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h1, h2]; by_cases hr : 0 < rem' <;> simp [hr] <;> omega
    have hstp : hbtSymLeafZp.res.steps = 3 := rfl
    have hcyc : hbtSymLeafZp.res.cycles = 3 := rfl
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, ?_, hregs1, hmem1⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base k 3
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.mul_zero, Nat.add_zero]; exact hs1_wrote
    | succ rem'' =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * k) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, Nat.zero_lt_succ, decide_true, ↓reduceIte]
        exact bv_reloc_idx base k 0
      obtain ⟨t, hst2, htpc, htMem, hregs2, hmem2⟩ :=
        ih (startOff + 8) s1 (by omega) (by omega) (by omega) hpc1 hs1_28
          (by rw [hregs1 .x29 (by decide), hx29, show startOff + 8 + 8 * (rem'' + 1) = startOff + 8 * (rem'' + 1 + 1) by omega])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        fun a ha => by
          have ha' := ha (0x1000 + startOff, 0x1000 + startOff + 8 * (rem'' + 1 + 1)) (by simp)
          rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
              hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
        | succ j' =>
          have h1 := htMem j' (by omega)
          rwa [show startOff + 8 + 8 * j' = startOff + 8 * (j' + 1) by omega] at h1

/-! ### `compute_single_ht_leaf` pair & leaf steps -/

private theorem csl_call_rc :
    ∀ s : MachineState, s.pc = cslB + BitVec.ofNat 64 (4 * 69) →
      Steps signImage s 1 1 ((s.setReg .x1 (cslB + BitVec.ofNat 64 (4 * 70))).setPC AutoLayout.SG_PC_run_chain) :=
  fun s hpc => Steps.of_jal_ra_code codeAt_csl 69 0x898ff0ef#32 _ rfl rfl _ _ rfl (by decide) s hpc

private theorem csl_call_hr :
    ∀ s : MachineState, s.pc = cslB + BitVec.ofNat 64 (4 * 114) →
      Steps signImage s 1 1 ((s.setReg .x1 (cslB + BitVec.ofNat 64 (4 * 115))).setPC AutoLayout.SG_PC_hout_red) :=
  fun s hpc => Steps.of_jal_ra_code codeAt_csl 114 0x884ff0ef#32 _ rfl rfl _ _ rfl (by decide) s hpc

/-- Even chain (`s5 = 2 * pair`): PRF hash `wirePrfHt` + split seeds (`w[17..55)` → `w[59]`). -/
private theorem cslPrfStep_spec (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = cslB + BitVec.ofNat 64 (4 * 17))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 38
      (fun t ans cost =>
        t.pc = cslB + BitVec.ofNat 64 (4 * 59) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost.steps = 38 ∧ cost.cycles ≤ ORACLE_QUERY_RISCV_CYCLES + 38) := by
  have hsubChk : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 17)) cslBlkOddChk  := CodeAt.sub codeAt_csl 17 2  (by decide)
  have hsubPre : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 19)) cslBlkPrfBody := CodeAt.sub codeAt_csl 19 24 (by decide)
  have hsubEnd : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 44)) cslBlkEvenEnd := CodeAt.sub codeAt_csl 44 11 (by decide)
  have heven : BitVec.ofNat 64 (2 * pair) &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    show (2 * pair) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
  have hshr1 : BitVec.ofNat 64 (2 * pair) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 pair := by
    change BitVec.ofNat 64 (2 * pair) >>> 1 = BitVec.ofNat 64 pair
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hstChk := symRun_reloc cslSymOddChk cslIndepOddChk hsubChk s hpc trivial
  set s0 := cslSymOddChk.res.st.toState s (cslSymOddChk.res.pc.eval s + (cslB + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hreg0 : RegsPreserved [.x5] s s0 := SymState.regsPreserved cslPresOddChk s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil cslMemOddChk s _
  have hs0_pc : s0.pc = cslB + BitVec.ofNat 64 (4 * 19) := by
    simp only [s0, SymState.toState_pc, cslSymOddChk.res, E.eval, BinOp.eval, CmpOp.eval, hs5, heven,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx cslB 17 2
  have hs0_9  : s0.getReg .x9  = BitVec.ofNat 64 layer    := (hreg0 .x9  (by decide)).trans hs1
  have hs0_18 : s0.getReg .x18 = BitVec.ofNat 64 tree     := (hreg0 .x18 (by decide)).trans hs2
  have hs0_22 : s0.getReg .x22 = BitVec.ofNat 64 leaf     := (hreg0 .x22 (by decide)).trans hs6
  have hs0_21 : s0.getReg .x21 = BitVec.ofNat 64 (2*pair) := (hreg0 .x21 (by decide)).trans hs5
  have hoblPre : cslSymPrfBody.res.obligs s0 := by
    simp [Result.obligs, cslSymPrfBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPre := symRun_reloc cslSymPrfBody cslIndepPrfBody hsubPre s0 hs0_pc hoblPre
  set s1 := cslSymPrfBody.res.st.toState s0 (cslSymPrfBody.res.pc.eval s0 + (cslB + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s1 :=
    hreg0.trans (SymState.regsPreserved cslPresPrfBody s0 _) (by decide) (fun _ h => h)
  have hmem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
    have hm : MemEqOutside [(0x1000, 0x1040)] s0 s1 := by
      apply SymState.memEqOutside s0 _
      intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
      simp only [cslSymPrfBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
    exact fun a ha => (hm a ha).trans (hmem0 a)
  have hs1_pc : s1.pc = cslB + BitVec.ofNat 64 (4 * 43) := by
    simp only [s1, SymState.toState_pc, cslSymPrfBody.res, E.eval]; exact bv_reloc_idx cslB 19 24
  have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, cslSymPrfBody.res, RegFile.get, E.eval]
  have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, cslSymPrfBody.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x11 : s1.getReg .x11 = 64#64 := by simp [s1, cslSymPrfBody.res, RegFile.get, E.eval]
  have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, cslSymPrfBody.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_csl 43 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
  have hval : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s1 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
    unfold wirePrfHt; apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs0_9, hs0_22, hs0_21, hshr1, show (12#64 : Word).toNat % 64 = 12 from rfl,
        show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs0_18]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem0, hsk0]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem0, hsk1]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, cslSymPrfBody.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then (Steps.of_eq (hstChk.trans hstPre) rfl rfl : Steps signImage s 26 26 s1)
    (SimRun.of_hash hfEc hs1_x5 hval hq)
  refine (SimRun.then_steps (k := 11) (cyc := 11)
    (f := fun sH => cslSymEvenEnd.res.st.toState sH (cslSymEvenEnd.res.pc.eval sH + (cslB + BitVec.ofNat 64 (4 * 44) - 0x1000#64)))
    hPreHash (fun sH ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s1 ans).pc = cslB + BitVec.ofNat 64 (4 * 44) := by
        rw [writeHash_pc, hs1_pc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
      have hoblEnd : cslSymEvenEnd.res.obligs (writeHash s1 ans) := by
        simp [Result.obligs, cslSymEvenEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact Steps.of_eq (symRun_reloc cslSymEvenEnd cslIndepEvenEnd hsubEnd (writeHash s1 ans) hpcH hoblEnd) rfl rfl)).conseq
    (m₂ := 38) (by omega) ?_
  rintro t ans c ⟨sH, c1, ⟨c0, ⟨hsH_eq, hc0_eq⟩, _, rfl⟩, _, ht_eq, rfl⟩ _
  subst hsH_eq; subst hc0_eq; subst ht_eq
  set sH := writeHash s1 ans
  set s2 := cslSymEvenEnd.res.st.toState sH (cslSymEvenEnd.res.pc.eval sH + (cslB + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
  have hw := writeHash_getMem_words s1 ans; rw [hs1_x12] at hw
  have hregEnd : RegsPreserved [.x6, .x7, .x14, .x15, .x28] sH s2 := SymState.regsPreserved cslPresEvenEnd sH _
  have hmemEnd : MemEqOutside [(0x2a00, 0x2a10)] sH s2 := by
    apply SymState.memEqOutside sH _
    intro kv hkv a ha; have h1 := ha (0x2a00, 0x2a10) (by simp)
    simp only [cslSymEvenEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hpc_t : s2.pc = cslB + BitVec.ofNat 64 (4 * 59) := by
    simp only [s2, SymState.toState_pc, cslSymEvenEnd.res, E.eval]; exact bv_reloc_idx cslB 44 15
  have hw0 : sH.getMem 4608#64 = ans.extractLsb' 0 64 := hw.1
  have hw1 : sH.getMem 4616#64 = ans.extractLsb' 64 64 := by rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide]; exact hw.2.1
  have hw2 : sH.getMem 4624#64 = ans.extractLsb' 128 64 := by rw [show (4624#64 : Word) = ADDR_HOUT + 16#64 by decide]; exact hw.2.2.1
  have hw3 : sH.getMem 4632#64 = ans.extractLsb' 192 64 := by rw [show (4632#64 : Word) = ADDR_HOUT + 24#64 by decide]; exact hw.2.2.2
  have hblk : (wirePrfHt layer tree leaf pair skSeed).blocks = 1 := rfl
  refine ⟨hpc_t, ?_, ?_, ?_, ?_, ?_, ?_, by simp [ExecCost.add], by simp [ExecCost.add, hblk]; omega⟩
  · simp [s2, SymState.toState_getReg, cslSymEvenEnd.res, RegFile.get, E.eval, hw0, nodeLo0_seedNode_lo]
  · simp [s2, SymState.toState_getReg, cslSymEvenEnd.res, RegFile.get, E.eval, hw1, nodeLo1_seedNode_lo]
  · simp [s2, SymState.toState_getMem, cslSymEvenEnd.res, memEval, Addr.eval, E.eval, hw2, nodeLo0_seedNode_hi, ADDR_SEED]
  · simp [s2, SymState.toState_getMem, cslSymEvenEnd.res, memEval, Addr.eval, E.eval, hw3, nodeLo1_seedNode_hi, ADDR_SEED]
  · exact (hreg1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregEnd (by decide) (by decide)
  · intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    have h2 := ha (0x1200, 0x1220) (by simp)
    have h3 := ha (0x2a00, 0x2a10) (by simp)
    rw [hmemEnd a (fun r hr => by simp at hr; subst hr; exact h3)]
    rw [writeHash_getMem_ne s1 ans a (by rw [hs1_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)]
    exact hmem1 a (fun r hr => by simp at hr; subst hr; exact h1)

/-- Odd chain (`s5 = 2 * pair + 1`): loads second seed from `SEED_BUF` (`w[17..19)` + `w[55..59)` → `w[59]`). -/
private theorem cslOddStep_spec (pair : Nat) (nd : Node) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = cslB + BitVec.ofNat 64 (4 * 17))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (2 * pair + 1))
    (hsd0 : s.getMem ADDR_SEED = nodeLo0 nd)
    (hsd1 : s.getMem (ADDR_SEED + 8#64) = nodeLo1 nd) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = cslB + BitVec.ofNat 64 (4 * 59) ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubChk : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 17)) cslBlkOddChk := CodeAt.sub codeAt_csl 17 2 (by decide)
  have hsubLd  : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 55)) cslBlkOddLd  := CodeAt.sub codeAt_csl 55 4 (by decide)
  have hodd : BitVec.ofNat 64 (2 * pair + 1) &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    show (2 * pair + 1) &&& 1 = 1; rw [Nat.and_one_is_mod]; omega
  have hst1 := symRun_reloc cslSymOddChk cslIndepOddChk hsubChk s hpc trivial
  set s1 := cslSymOddChk.res.st.toState s (cslSymOddChk.res.pc.eval s + (cslB + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved cslPresOddChk s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cslMemOddChk s _
  have hpc1 : s1.pc = cslB + BitVec.ofNat 64 (4 * 55) := by
    simp only [s1, SymState.toState_pc, cslSymOddChk.res, E.eval, BinOp.eval, CmpOp.eval, hs5, hodd]
    exact bv_reloc_idx cslB 17 38
  have hobl2 : cslSymOddLd.res.obligs s1 := by simp [Result.obligs, cslSymOddLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst2 := symRun_reloc cslSymOddLd cslIndepOddLd hsubLd s1 hpc1 hobl2
  set t := cslSymOddLd.res.st.toState s1 (cslSymOddLd.res.pc.eval s1 + (cslB + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
  refine ⟨t, Steps.of_eq (hst1.trans hst2) rfl rfl,
    by simp only [t, SymState.toState_pc, cslSymOddLd.res, E.eval]; exact bv_reloc_idx cslB 55 4,
    by simp [t, cslSymOddLd.res, RegFile.get, E.eval, hmem1, hsd0, ADDR_SEED],
    by simp only [t, SymState.toState_getReg, cslSymOddLd.res, RegFile.get, E.eval, BinOp.eval, hmem1]
       change s.getMem 10760#64 = _; rw [show (10760#64 : Word) = ADDR_SEED + 8#64 by decide]; exact hsd1,
    hreg1.trans (SymState.regsPreserved cslPresOddLd s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil cslMemOddLd s1 _ a).trans (hmem1 a)⟩

/-- Chain body (`w[59..80)` + `call run_chain`): runs `chainM layer tree leaf ci 0 maxStep seed`,
    writes endpoint to `EBUF[ci]`, updates `s7` (`hiMaskOf`), increments `s5`. -/
private theorem cslChainStep_spec (layer tree leaf ci L maxStep : Nat) (seed : Node) (ends : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < L) (hL : L ≤ 24) (hms : maxStep ≤ 79)
    (hseed_hi : nodeHiBit seed = 0) (hends_len : ends.length = ci)
    (s : MachineState) (hpc : s.pc = cslB + BitVec.ofNat 64 (4 * 59))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 L)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 maxStep)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ci)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (ha4 : s.getReg .x14 = nodeLo0 seed)
    (ha5 : s.getReg .x15 = nodeLo1 seed) :
    SimRun signImage s (chainM layer tree leaf ci 0 maxStep seed) (25 + 26 * maxStep + 10)
      (fun t e cost =>
        t.pc = (if ci + 1 < L then cslB + BitVec.ofNat 64 (4 * 17) else cslB + BitVec.ofNat 64 (4 * 80)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
        t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
        RegsPreserved cslBodyClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s t ∧
        cost.steps ≤ 25 + 26 * maxStep + 10 ∧
        cost.cycles ≤ 25 + (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep + 10) := by
  have hsubPre  : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 59)) cslBlkChPre  := CodeAt.sub codeAt_csl 59 10 (by decide)
  have hsubPost : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 70)) cslBlkChPost := CodeAt.sub codeAt_csl 70 10 (by decide)
  have hstPre := symRun_reloc cslSymChPre cslIndepChPre hsubPre s hpc trivial
  set s1 := cslSymChPre.res.st.toState s (cslSymChPre.res.pc.eval s + (cslB + BitVec.ofNat 64 (4 * 59) - 0x1000#64))
  have hreg1 : RegsPreserved [.x7, .x10, .x11, .x12, .x13, .x16, .x17] s s1 := SymState.regsPreserved cslPresChPre s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cslMemChPre s _
  have hpc1 : s1.pc = cslB + BitVec.ofNat 64 (4 * 69) := by
    simp only [s1, SymState.toState_pc, cslSymChPre.res, E.eval]; exact bv_reloc_idx cslB 59 10
  have hstCall := csl_call_rc s1 hpc1
  set s2 := (s1.setReg .x1 (cslB + BitVec.ofNat 64 (4 * 70))).setPC AutoLayout.SG_PC_run_chain
  have hreg12 : RegsPreserved [.x1, .x7, .x10, .x11, .x12, .x13, .x16, .x17] s s2 :=
    hreg1.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
      (by decide) (by decide)
  have hs2_a0 : s2.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide),
      s1, SymState.toState_getReg, cslSymChPre.res, RegFile.get, E.eval, BinOp.eval, hs1, hs6, hs5,
      show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have hrc := runChain_spec codeAt_runChain_sign
    KIND_F_HT layer tree leaf ci 1 0 maxStep seed (by decide) hl hlf (by omega) (by decide) (by omega) s2 rfl
    hs2_a0
    (by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), s1, cslSymChPre.res, RegFile.get, E.eval, hs2])
    (by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x12 _ (by decide), s1, cslSymChPre.res, RegFile.get, E.eval])
    (by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x13 _ (by decide), s1, cslSymChPre.res, RegFile.get, E.eval, hs4])
    (by rw [show s2.getReg .x14 = s1.getReg .x14 by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide)],
            hreg1 .x14 (by decide), ha4])
    (by rw [show s2.getReg .x15 = s1.getReg .x15 by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide)],
            hreg1 .x15 (by decide), ha5])
    (by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), s1, cslSymChPre.res, RegFile.get, E.eval, hseed_hi])
    (by simp [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x17 _ (by decide), s1, cslSymChPre.res, RegFile.get, E.eval])
  rw [chainWireM_F] at hrc
  have hpre_rc := SimRun.steps_then (Steps.of_eq (hstPre.trans hstCall) rfl rfl : Steps signImage s 11 11 s2) hrc
  refine (SimRun.then_steps (k := 10) (cyc := 10)
    (f := fun s3 => cslSymChPost.res.st.toState s3 (cslSymChPost.res.pc.eval s3 + (cslB + BitVec.ofNat 64 (4 * 70) - 0x1000#64)))
    hpre_rc (fun s3 e _ ⟨_, ⟨hpc3, _, _, _, hregsRC, _, _⟩, _, _⟩ _ => by
      have hpc3' : s3.pc = cslB + BitVec.ofNat 64 (4 * 70) := by
        rw [hpc3]; change ((s1.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact bv_add_align4 cslB cslB_al 70
      have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 ci := (hregsRC .x21 (by decide)).trans ((hreg12 .x21 (by decide)).trans hs5)
      have haE0 : (BitVec.ofNat 64 ci <<< 4 + 10240#64).toNat = 0x2800 + 16 * ci := by
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have haE8 : (BitVec.ofNat 64 ci <<< 4 + 10248#64).toNat = 0x2800 + 16 * ci + 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hoblPost : cslSymChPost.res.obligs s3 := by
        simp only [Result.obligs, cslSymChPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_21,
          show (4#64 : Word).toNat % 64 = 4 from rfl, BitVec.add_zero]
        exact ⟨accessValid_of_nat _ 8 (by rw [haE8]; unfold MEMORY_BYTES; omega) (by rw [haE8]; omega),
          accessValid_of_nat _ 8 (by rw [haE0]; unfold MEMORY_BYTES; omega) (by rw [haE0]; omega)⟩
      exact Steps.of_eq (symRun_reloc cslSymChPost cslIndepChPost hsubPost s3 hpc3' hoblPost) rfl rfl)).conseq
    (m₂ := 25 + 26 * maxStep + 10) (by omega) ?_
  rintro t e c ⟨s3, c1, ⟨cRC, ⟨_, hs3_14, hs3_15, hs3_16, hregsRC, hmemRC, hcRC⟩, _, rfl⟩, _, ht_eq, rfl⟩ _
  obtain ⟨hstRC, hcyRC⟩ := runChain_bounds 1 0 maxStep cRC hcRC
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  subst ht_eq
  have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 ci := (hregsRC .x21 (by decide)).trans ((hreg12 .x21 (by decide)).trans hs5)
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 L := (hregsRC .x19 (by decide)).trans ((hreg12 .x19 (by decide)).trans hs3)
  have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 (hiMaskOf ends.reverse) :=
    (hregsRC .x23 (by decide)).trans ((hreg12 .x23 (by decide)).trans hs7)
  set s4 := cslSymChPost.res.st.toState s3 (cslSymChPost.res.pc.eval s3 + (cslB + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have hregPost : RegsPreserved [.x5, .x6, .x21, .x23] s3 s4 := SymState.regsPreserved cslPresChPost s3 _
  have heqEbuf0 : BitVec.ofNat 64 ci <<< ((4#64 : Word).toNat % 64) + 10240#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl, show (10240#64 : Word) = ADDR_EBUF from rfl,
        show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add, bv_ofNat_add]; congr 1; ring
  have heqEbuf8 : BitVec.ofNat 64 ci <<< ((4#64 : Word).toNat % 64) + 10248#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl, show (10248#64 : Word) = BitVec.ofNat 64 10248 from rfl,
        show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add, bv_ofNat_add]; congr 1; ring
  have hmemPost : MemEqOutside [(0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s3 s4 := by
    apply SymState.memEqOutside s3 _
    intro kv hkv a ha; have h1 := ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp)
    simp only [cslSymChPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs3_21, heqEbuf8]
      intro heq; rw [heq] at h1
      have htn : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)).toNat = 0x2800 + 16 * ci + 8 := by
        simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs3_21, heqEbuf0]
      intro heq; rw [heq] at h1
      have htn : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)).toNat = 0x2800 + 16 * ci := by
        simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [htn] at h1; omega
  have hci1 : BitVec.ofNat 64 ci + 1#64 = BitVec.ofNat 64 (ci + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt : BitVec.slt (BitVec.ofNat 64 (ci + 1)) (BitVec.ofNat 64 L) = decide (ci + 1 < L) :=
    bv_ofNat_slt_small (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hO]; omega⟩
  · by_cases hlt : ci + 1 < L
    · simp only [s4, SymState.toState_pc, cslSymChPost.res, E.eval, BinOp.eval, CmpOp.eval, hs3_21, hs3_19, hci1, hslt, hlt, decide_true, ↓reduceIte]
      exact bv_reloc_sub cslB 70 53 (by decide) (by decide)
    · simp only [s4, SymState.toState_pc, cslSymChPost.res, E.eval, BinOp.eval, CmpOp.eval, hs3_21, hs3_19, hci1, hslt, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx cslB 70 10
  · simp only [s4, SymState.toState_getReg, cslSymChPost.res, RegFile.get, E.eval, BinOp.eval, hs3_21, hci1]
  · simp only [s4, SymState.toState_getReg, cslSymChPost.res, RegFile.get, E.eval, BinOp.eval, hs3_23, hs3_16, hs3_21]
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : ci < 64)]
    have hhm : hiMaskOf ends.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow ends.reverse; rwa [List.length_reverse, hends_len] at this
    have hhb : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have h1 : nodeHiBit e ≤ 1 := by unfold nodeHiBit; split <;> decide
      have h2 : 2 ^ ci < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) (by omega)
      nlinarith
    rw [bv_or_shift_eq_add hhm (by omega) hhb, List.reverse_cons, hiMaskOf_append_singleton,
        List.length_reverse, hends_len]
  · simp only [s4, SymState.toState_getMem, cslSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_21, heqEbuf0, heqEbuf8]
    rw [if_neg (by intro heq; have := congrArg BitVec.toNat heq; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega),
        if_pos trivial, hs3_14]
  · simp only [s4, SymState.toState_getMem, cslSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_21, heqEbuf0, heqEbuf8]
    rw [if_pos trivial, hs3_15]
  · exact (hreg12.trans hregsRC (by decide) (by decide)).trans hregPost (fun _ h => h) (by decide)
  · intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    have h2 := ha (0x1200, 0x1220) (by simp)
    have h3 := ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp)
    rw [hmemPost a (fun r hr => by simp at hr; subst hr; exact h3)]
    rw [hmemRC a (fun r hr => by simp [runChainMem] at hr; rcases hr with rfl | rfl; exact h1; exact h2)]
    exact hmem1 a

private theorem getD_append_sing (xs : List Node) (x : Node) (i : Nat) :
    (xs ++ [x]).getD i 0 = if i < xs.length then xs.getD i 0 else if i = xs.length then x else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < xs.length
  · rw [if_pos hlt, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  · rw [if_neg hlt, List.getElem?_append_right (by omega)]
    by_cases heq : i = xs.length
    · subst heq; simp
    · rw [if_neg heq, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Pair loop of `compute_single_ht_leaf` (`L` even, `2 ≤ L ≤ 24`): simulates `leafM.goPairs` with `saveV = none`. -/
private theorem cslPairLoop_spec (skSeed : BitVec 128) (layer tree leaf L maxStep : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hL_ev : L % 2 = 0) (hL1 : 2 ≤ L) (hL2 : L ≤ 24) (hms : maxStep ≤ 79) :
    ∀ (rem pair : Nat) (ends : List Node) (s : MachineState),
      pair + rem = L / 2 →
      ends.length = 2 * pair →
      s.pc = (if rem = 0 then cslB + BitVec.ofNat 64 (4 * 80) else cslB + BitVec.ofNat 64 (4 * 17)) →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x19 = BitVec.ofNat 64 L →
      s.getReg .x20 = BitVec.ofNat 64 maxStep →
      s.getReg .x21 = BitVec.ofNat 64 ends.length →
      s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < ends.length,
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.reverse.getD i 0) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.reverse.getD i 0)) →
      SimRun signImage s (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem ends [])
        (rem * (120 + 52 * maxStep))
        (fun t res cost =>
          t.pc = cslB + BitVec.ofNat 64 (4 * 80) ∧
          res.1.length = L ∧ res.2 = [] ∧
          t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L,
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved cslBodyClob s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
          cost.steps ≤ rem * (120 + 52 * maxStep) ∧
          cost.cycles ≤ rem * (120 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep)) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends s hpr hlen hpc _ _ _ _ _ _ hs7 _ _ hebuf
    rw [if_pos rfl] at hpc
    have hlenL : ends.length = L := by omega
    unfold leafM.goPairs
    refine (SimRun.of_steps_val (ends.reverse, []) (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, by rw [List.length_reverse, hlenL], rfl, hs7,
      fun i hi => hebuf i (by omega), RegsPreserved.refl _ t, MemEqOutside.refl _ t, by simp, by simp⟩
  | succ rem' ih =>
    intro pair ends s hpr hlen hpc hs1 hs2 hs6 hs3 hs4 hs5 hs7 hsk0 hsk1 hebuf
    rw [if_neg (Nat.succ_ne_zero rem')] at hpc
    have h2p1_lt : 2 * pair + 1 < L := by omega
    have h2p_lt  : 2 * pair < L := by omega
    unfold leafM.goPairs
    simp only [h2p1_lt, ↓reduceIte]
    -- 1. Even PRF
    have hprf := cslPrfStep_spec skSeed layer tree leaf pair hl hlf (by omega) s hpc hs1 hs2 hs6 (by rw [← hlen]; exact hs5) hsk0 hsk1
    refine (SimRun.bind (m₂ := (25 + 26 * maxStep + 10) + (6 + (25 + 26 * maxStep + 10) + rem' * (120 + 52 * maxStep)))
      (P₂ := fun _ _ _ t res c =>
        t.pc = cslB + BitVec.ofNat 64 (4 * 80) ∧ res.1.length = L ∧ res.2 = [] ∧
        t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
          t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
        RegsPreserved cslBodyClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
        c.steps ≤ (25 + 26 * maxStep + 10) + 6 + (25 + 26 * maxStep + 10) + rem' * (120 + 52 * maxStep) ∧
        c.cycles ≤ (25 + (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep + 10) + 6 +
          (25 + (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep + 10) +
          rem' * (120 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep))
      hprf (fun s1 ans _ ⟨hs1_pc, hs1_14, hs1_15, hsd0, hsd1, hreg1, hmem1, _, _⟩ _ => by
      have hmem1_sub : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s s1 :=
        fun a ha => hmem1 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp))
      -- 2. Even chain `2 * pair`
      set s0Nd := seedNode (ans.extractLsb' 0 128)
      set s1Nd := seedNode (ans.extractLsb' 128 128)
      have hch0 := cslChainStep_spec layer tree leaf (2 * pair) L maxStep s0Nd ends hl hlf h2p_lt hL2 hms
        (nodeHiBit_seedNode _) hlen s1 hs1_pc
        ((hreg1 .x9 (by decide)).trans hs1) ((hreg1 .x18 (by decide)).trans hs2) ((hreg1 .x22 (by decide)).trans hs6)
        ((hreg1 .x19 (by decide)).trans hs3) ((hreg1 .x20 (by decide)).trans hs4)
        ((hreg1 .x21 (by decide)).trans (by rw [← hlen]; exact hs5)) ((hreg1 .x23 (by decide)).trans hs7) hs1_14 hs1_15
      -- unfold `chainWithSave ... none` = `chainM ... >>= fun e => pure (e, none)`
      have hbind_cws0 : ∀ (f : Node × Option Node → OracleComp HashSpec (List Node × List Node)),
          (chainWithSave layer tree leaf (2 * pair) maxStep none s0Nd >>= f) =
          (chainM layer tree leaf (2 * pair) 0 maxStep s0Nd >>= fun e => f (e, none)) := by
        intro f; simp [chainWithSave]
      rw [hbind_cws0]
      refine (SimRun.bind (m₂ := 6 + (25 + 26 * maxStep + 10) + rem' * (120 + 52 * maxStep))
        (P₂ := fun _ _ _ t res c =>
          t.pc = cslB + BitVec.ofNat 64 (4 * 80) ∧ res.1.length = L ∧ res.2 = [] ∧
          t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved cslBodyClob s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
          c.steps ≤ 6 + (25 + 26 * maxStep + 10) + rem' * (120 + 52 * maxStep) ∧
          c.cycles ≤ 6 + (25 + (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep + 10) +
            rem' * (120 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep))
        hch0 (fun s2 e0 _ ⟨hs2_pc, hs2_21, hs2_23, hs2_eb0, hs2_eb8, hreg2, hmem2, _, _⟩ _ => by
        rw [if_pos h2p1_lt] at hs2_pc
        have hreg02 : RegsPreserved cslBodyClob s s2 := hreg1.trans hreg2 (by decide) (fun _ h => h)
        have hmem2_sub : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s1 s2 :=
          fun a ha => hmem2 a (fun r hr => by
            simp at hr; rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1040) (by simp)
            · exact ha (0x1200, 0x1220) (by simp)
            · have := ha (0x2800, 0x2980) (by simp); omega)
        have hmem02 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s s2 :=
          hmem1_sub.trans hmem2_sub
        -- 3. Odd seed load + odd chain `2 * pair + 1`
        have hsd_s2 : s2.getMem ADDR_SEED = nodeLo0 s1Nd ∧ s2.getMem (ADDR_SEED + 8#64) = nodeLo1 s1Nd := by
          have hk : ∀ a : Word, 0x2a00 ≤ a.toNat → a.toNat < 0x2a10 → s2.getMem a = s1.getMem a := fun a ha1 ha2 =>
            hmem2 a (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
          exact ⟨(hk _ (by decide) (by decide)).trans hsd0, (hk _ (by decide) (by decide)).trans hsd1⟩
        obtain ⟨s3, hstOdd, hs3_pc, hs3_14, hs3_15, hreg3, hmem3⟩ :=
          cslOddStep_spec pair s1Nd (by omega) s2 hs2_pc hs2_21 hsd_s2.1 hsd_s2.2
        have hreg03 : RegsPreserved cslBodyClob s s3 := hreg02.trans hreg3 (fun _ h => h) (by decide)
        have hch1 := cslChainStep_spec layer tree leaf (2 * pair + 1) L maxStep s1Nd (e0 :: ends) hl hlf h2p1_lt hL2 hms
          (nodeHiBit_seedNode _) (by simp [hlen]) s3 hs3_pc
          ((hreg03 .x9 (by decide)).trans hs1) ((hreg03 .x18 (by decide)).trans hs2) ((hreg03 .x22 (by decide)).trans hs6)
          ((hreg03 .x19 (by decide)).trans hs3) ((hreg03 .x20 (by decide)).trans hs4)
          ((hreg3 .x21 (by decide)).trans hs2_21) ((hreg3 .x23 (by decide)).trans hs2_23) hs3_14 hs3_15
        have hbind_cws1 : ∀ (f : Node × Option Node → OracleComp HashSpec (List Node × List Node)),
            (chainWithSave layer tree leaf (2 * pair + 1) maxStep none s1Nd >>= f) =
            (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1Nd >>= fun e => f (e, none)) := by
          intro f; simp [chainWithSave]
        rw [hbind_cws1]
        refine (SimRun.steps_then hstOdd (SimRun.bind (m₂ := rem' * (120 + 52 * maxStep))
          (P₂ := fun _ _ _ t res c =>
            t.pc = cslB + BitVec.ofNat 64 (4 * 80) ∧ res.1.length = L ∧ res.2 = [] ∧
            t.getReg .x23 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
            (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
              t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
            RegsPreserved cslBodyClob s t ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s t ∧
            c.steps ≤ rem' * (120 + 52 * maxStep) ∧
            c.cycles ≤ rem' * (120 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * maxStep))
          hch1 (fun s4 e1 _ ⟨hs4_pc, hs4_21, hs4_23, hs4_eb0, hs4_eb8, hreg4, hmem4, _, _⟩ _ => by
            have hreg04 : RegsPreserved cslBodyClob s s4 := hreg03.trans hreg4 (fun _ h => h) (fun _ h => h)
            have hmem4_sub : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s3 s4 :=
              fun a ha => hmem4 a (fun r hr => by
                simp at hr; rcases hr with rfl | rfl | rfl
                · exact ha (0x1000, 0x1040) (by simp)
                · exact ha (0x1200, 0x1220) (by simp)
                · have := ha (0x2800, 0x2980) (by simp); omega)
            have hmem04 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10)] s s4 :=
              (hmem02.trans (fun a _ => hmem3 a)).trans hmem4_sub
            have hpc4' : s4.pc = (if rem' = 0 then cslB + BitVec.ofNat 64 (4 * 80) else cslB + BitVec.ofNat 64 (4 * 17)) := by
              rw [hs4_pc]; by_cases hr0 : rem' = 0
              · rw [if_neg (by omega), if_pos hr0]
              · rw [if_pos (by omega), if_neg hr0]
            have hebuf4 : ∀ i < (e1 :: e0 :: ends).length,
                s4.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 ((e1 :: e0 :: ends).reverse.getD i 0) ∧
                s4.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 ((e1 :: e0 :: ends).reverse.getD i 0) := by
              intro i hi
              simp only [List.length_cons, hlen] at hi
              have hrev : (e1 :: e0 :: ends).reverse = (ends.reverse ++ [e0]) ++ [e1] := by simp
              rw [hrev, getD_append_sing, List.length_append, List.length_reverse, hlen, List.length_singleton]
              by_cases hi1 : i = 2 * pair + 1
              · subst hi1; simp only [lt_irrefl, ↓reduceIte]; exact ⟨hs4_eb0, hs4_eb8⟩
              · rw [if_pos (by omega), getD_append_sing, List.length_reverse, hlen]
                have hkeep4 : ∀ off < 16, s4.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) =
                    s2.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff => by
                  rw [hmem4 _ (fun r hr => by
                    simp at hr; rcases hr with rfl | rfl | rfl <;>
                      (simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), hmem3]
                by_cases hi0 : i = 2 * pair
                · subst hi0; simp only [lt_irrefl, ↓reduceIte]
                  exact ⟨by simpa using (hkeep4 0 (by omega)).trans hs2_eb0, (hkeep4 8 (by omega)).trans hs2_eb8⟩
                · rw [if_pos (by omega)]
                  have hkeep2 : ∀ off < 16, s2.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) =
                      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff => by
                    rw [hmem2 _ (fun r hr => by
                      simp at hr; rcases hr with rfl | rfl | rfl <;>
                        (simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
                      hmem1 _ (fun r hr => by
                        simp at hr; rcases hr with rfl | rfl | rfl <;>
                          (simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
                  have hprev := hebuf i (by omega)
                  exact ⟨by simpa using (hkeep4 0 (by omega)).trans ((hkeep2 0 (by omega)).trans (by simpa using hprev.1)),
                    (hkeep4 8 (by omega)).trans ((hkeep2 8 (by omega)).trans hprev.2)⟩
            have hrec := ih (pair + 1) (e1 :: e0 :: ends) s4 (by omega) (by simp [hlen]; omega) hpc4'
              ((hreg04 .x9 (by decide)).trans hs1) ((hreg04 .x18 (by decide)).trans hs2) ((hreg04 .x22 (by decide)).trans hs6)
              ((hreg04 .x19 (by decide)).trans hs3) ((hreg04 .x20 (by decide)).trans hs4)
              (by rw [hs4_21]; congr 1; simp [hlen]) hs4_23
              ((hmem04 16#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans hsk0)
              ((hmem04 24#64 (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans hsk1)
              hebuf4
            exact hrec.conseq le_rfl (fun t res c ⟨h1, h2, h3, h4, h5, hregR, hmemR, hstR, hcyR⟩ _ =>
              ⟨h1, h2, h3, h4, h5, hreg04.trans hregR (fun _ h => h) (fun _ h => h), hmem04.trans hmemR, hstR, hcyR⟩)))).conseq
          (by omega) (fun t res c ⟨c0, ⟨s4, e1, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _,
            ⟨h1, h2, h3, h4, h5, hr, hm, hst2, hcy2⟩, _, hc12⟩, _, hcc⟩ _ =>
            ⟨h1, h2, h3, h4, h5, hr, hm, by rw [hcc, hc12]; simp only [ExecCost.add]; omega,
              by rw [hcc, hc12]; simp only [ExecCost.add]; omega⟩))).conseq
        (by omega) (fun t res c ⟨s2, e0, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _,
          ⟨h1, h2, h3, h4, h5, hr, hm, hst2, hcy2⟩, _, hc12⟩ _ =>
          ⟨h1, h2, h3, h4, h5, hr, hm, by rw [hc12]; simp only [ExecCost.add]; omega,
            by rw [hc12]; simp only [ExecCost.add]; omega⟩))).conseq
      (by rw [Nat.add_mul, Nat.one_mul]; omega) (fun t res c ⟨s1, ans, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, hr, hm, hst2, hcy2⟩, _, hc12⟩ _ =>
        ⟨h1, h2, h3, h4, h5, hr, hm,
          by rw [hc12]; simp only [ExecCost.add]; rw [Nat.add_mul, Nat.one_mul]; omega,
          by rw [hc12]; simp only [ExecCost.add]
             have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
             rw [hO] at hcy1 hcy2 ⊢; rw [Nat.add_mul, Nat.one_mul]; omega⟩)

/-- Leaf-hash phase of `compute_single_ht_leaf` (`w[80..115)`): hashes `wireWotsLeaf layer tree leaf ends`
    and reduces via `hout_red 56`, landing at `w[115]`. -/
private theorem cslLeafHash_spec (layer tree leaf L : Nat) (ends : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hL_ev : L % 2 = 0) (hL1 : 2 ≤ L) (hL2 : L ≤ 24)
    (hLB : (16 * L + 79) / 64 = htWotsLeafBlocks layer)
    (hlen : ends.length = L)
    (s : MachineState) (hpc : s.pc = cslB + BitVec.ofNat 64 (4 * 80))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 L)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (hiMaskOf ends))
    (hebuf : ∀ i < L,
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.getD i 0) ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.getD i 0)) :
    SimRun signImage s (hQuery (wireWotsLeaf layer tree leaf ends)) 360
      (fun t ans cost =>
        t.pc = cslB + BitVec.ofNat 64 (4 * 115) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        RegsPreserved cslBodyClob s t ∧
        MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 360 ∧
        cost.cycles ≤ 360 + ORACLE_QUERY_RISCV_CYCLES * (wireWotsLeaf layer tree leaf ends).blocks) := by
  have hsubHdr : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 80)) cslBlkLeafHdr := CodeAt.sub codeAt_csl 80 14 (by decide)
  have hsubZpS : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 100)) cslBlkZpSet := CodeAt.sub codeAt_csl 100 5 (by decide)
  have hsubZp  : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 105)) hbtBlkLeafZp := by
    have := CodeAt.sub codeAt_csl 105 3 (by decide); rwa [csl_zp_eq] at this
  have hsubPre : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 108)) hbtBlkLeafPre := by
    have := CodeAt.sub codeAt_csl 108 4 (by decide); rwa [csl_pre_eq] at this
  have hsubRed : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 113)) hbtBlkRed56 := by
    have := CodeAt.sub codeAt_csl 113 1 (by decide); rwa [csl_red56_eq] at this
  -- 1. Header (`w[80..94)`)
  have hoblHdr : cslSymLeafHdr.res.obligs s := by simp [Result.obligs, cslSymLeafHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstHdr := symRun_reloc cslSymLeafHdr cslIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := cslSymLeafHdr.res.st.toState s (cslSymLeafHdr.res.pc.eval s + (cslB + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved cslPresLeafHdr s _
  have hmem1 : MemEqOutside [(0x1000, 0x1010)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [cslSymLeafHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hpc1 : s1.pc = cslB + BitVec.ofNat 64 (4 * 94) := by
    simp only [s1, SymState.toState_pc, cslSymLeafHdr.res, E.eval]; exact bv_reloc_idx cslB 80 14
  have hs1_w0 : s1.getMem ADDR_HBUF = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf ends) := by
    simp only [s1, SymState.toState_getMem, cslSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
      hs1, hs6, hs7, show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (40#64 : Word).toNat % 64 = 40 from rfl]
    exact packHdr0_wotsLeaf layer leaf ends hl hlf (by omega)
  have hs1_w1 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp [s1, SymState.toState_getMem, cslSymLeafHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs2]
  -- 2. Copy loop (`w[94..100)`, `2 * L` qwords)
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, cslSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, cslSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    simp only [s1, SymState.toState_getReg, cslSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, hs3,
      show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl]
    congr 1; omega
  obtain ⟨s2, hstCp, hpc2, hs2_28, hs2_cp, hreg2, hmem2⟩ :=
    cslCopyLoop_spec (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  -- 3. Pad setup (`w[100..105)`) + optional zero-pad loop (`w[105..108)`)
  set blocks := (16 + 16 * L + 63) / 64
  have hblk_pos : 1 ≤ blocks := by omega
  have hblk_le : blocks ≤ 7 := by omega
  have hbytes : 64 * blocks = ((16 * L + 79) &&& (2 ^ 64 - 64)) := by
    change 64 * ((16 + 16 * L + 63) / 64) = ((16 * L + 79) &&& (2 ^ 64 - 64))
    interval_cases L <;> decide
  have hstZpS := symRun_reloc cslSymZpSet cslIndepZpSet hsubZpS s2 hpc2 trivial
  set s3 := cslSymZpSet.res.st.toState s2 (cslSymZpSet.res.pc.eval s2 + (cslB + BitVec.ofNat 64 (4 * 100) - 0x1000#64))
  have hreg3 : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved cslPresZpSet s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil cslMemZpSet s2 _
  have hs2_t1 : s2.getReg .x6 = ADDR_HBUF := by
    rw [hreg2 .x6 (by decide)]; simp [s1, cslSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_s3 : s2.getReg .x19 = BitVec.ofNat 64 L := (hreg2 .x19 (by decide)).trans ((hreg1 .x19 (by decide)).trans hs3)
  have ha1_eq : ((BitVec.ofNat 64 L <<< ((4#64 : Word).toNat % 64)) + 79#64) &&& 0xffffffffffffffc0#64 =
      BitVec.ofNat 64 (64 * blocks) := by
    rw [show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl, show (79#64 : Word) = BitVec.ofNat 64 79 from rfl,
        bv_ofNat_add, show 2 ^ 4 = 16 from rfl, Nat.mul_comm L 16]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (0xffffffffffffffc0#64 : Word).toNat = 2 ^ 64 - 64 by decide,
        bv_ofNat_toNat_small (by omega), ← hbytes]
  have hs3_a1 : s3.getReg .x11 = BitVec.ofNat 64 (64 * blocks) := by
    simp only [s3, SymState.toState_getReg, cslSymZpSet.res, RegFile.get, E.eval, BinOp.eval, hs2_s3, ha1_eq]
  have hs3_t4 : s3.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (64 * blocks) := by
    simp only [s3, SymState.toState_getReg, cslSymZpSet.res, RegFile.get, E.eval, BinOp.eval, hs2_t1, hs2_s3, ha1_eq]
  have hs3_t3 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L) := by
    rw [hreg3 .x28 (by decide), hs2_28]; congr 2; omega
  have hzp_res : ∃ (nZp : Nat) (s4 : MachineState),
      Steps signImage s3 nZp nZp s4 ∧ nZp ≤ 24 ∧
      s4.pc = cslB + BitVec.ofNat 64 (4 * 108) ∧
      s4.getReg .x11 = BitVec.ofNat 64 (64 * blocks) ∧
      (∀ j, 2 + 2 * L ≤ j → j < 8 * blocks → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1010 + 16 * L, 0x1000 + 64 * blocks)] s3 s4 := by
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L)) (ADDR_HBUF + BitVec.ofNat 64 (64 * blocks)) =
        decide (16 + 16 * L < 64 * blocks) := by
      rw [BitVec.ult_eq_decide]
      have h1 : (ADDR_HBUF + BitVec.ofNat 64 (16 + 16 * L)).toNat = 0x1000 + 16 + 16 * L := by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : (ADDR_HBUF + BitVec.ofNat 64 (64 * blocks)).toNat = 0x1000 + 64 * blocks := by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h1, h2]; by_cases hlt : 16 + 16 * L < 64 * blocks <;> simp [hlt] <;> omega
    by_cases hlt : 16 + 16 * L < 64 * blocks
    · have hpc3 : s3.pc = cslB + BitVec.ofNat 64 (4 * 105) := by
        simp only [s3, SymState.toState_pc, cslSymZpSet.res, E.eval, BinOp.eval, CmpOp.eval, hs2_28, hs2_t1, hs2_s3, ha1_eq,
          show 16 + 8 * (0 + 2 * L) = 16 + 16 * L by omega, hult, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx cslB 100 5
      set rem := (64 * blocks - (16 + 16 * L)) / 8
      have hrem1 : 1 ≤ rem := by omega
      have hrem8 : 16 + 16 * L + 8 * rem = 64 * blocks := by omega
      obtain ⟨s4, hstZ, hpc4, hzMem, hreg4, hmem4⟩ :=
        zeroPadLoop_spec 105 hsubZp rem (16 + 16 * L) s3 hrem1 (by omega) (by omega) hpc3 hs3_t3 (by rw [hrem8]; exact hs3_t4)
      refine ⟨3 * rem, s4, hstZ, by omega, hpc4, (hreg4 .x11 (by decide)).trans hs3_a1, fun j hj1 hj2 => ?_, hreg4,
        by rwa [show 4096 + (16 + 16 * L) = 4112 + 16 * L by omega,
                show 4112 + 16 * L + 8 * rem = 4096 + 64 * blocks by omega] at hmem4⟩
      have h1 := hzMem (j - (2 + 2 * L)) (by omega)
      rwa [show 16 + 16 * L + 8 * (j - (2 + 2 * L)) = 8 * j by omega] at h1
    · have hpc3 : s3.pc = cslB + BitVec.ofNat 64 (4 * 108) := by
        simp only [s3, SymState.toState_pc, cslSymZpSet.res, E.eval, BinOp.eval, CmpOp.eval, hs2_28, hs2_t1, hs2_s3, ha1_eq,
          show 16 + 8 * (0 + 2 * L) = 16 + 16 * L by omega, hult, hlt, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx cslB 100 8
      exact ⟨0, s3, Steps.refl s3, by omega, hpc3, hs3_a1, fun j hj1 hj2 => by omega,
        RegsPreserved.refl _ s3, MemEqOutside.refl _ s3⟩
  obtain ⟨nZp, s4, hstZp, hnZp, hpc4, hs4_a1, hs4_zp, hreg4, hmem4⟩ := hzp_res
  -- 4. Pre-ecall (`w[108..112)`) + `hbtHashRed56_spec` (`w[112..115)`)
  have hstPre := symRun_reloc hbtSymLeafPre hbtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := hbtSymLeafPre.res.st.toState s4 (hbtSymLeafPre.res.pc.eval s4 + (cslB + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
  have hreg5 : RegsPreserved [.x5, .x10, .x12] s4 s5 := SymState.regsPreserved hbtPresLeafPre s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hbtMemNilLeafPre s4 _
  have hpc5 : s5.pc = cslB + BitVec.ofNat 64 (4 * 112) := by
    simp only [s5, SymState.toState_pc, hbtSymLeafPre.res, E.eval]; exact bv_reloc_idx cslB 108 4
  have hs5_x5  : s5.getReg .x5  = 0#64 := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_x10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * blocks) := (hreg5 .x11 (by decide)).trans hs4_a1
  have hs5_x12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc : fetch signImage s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_csl 112 0x00000073#32 rfl s5 hpc5, decode_ecall]
  have hval : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT blocks hs5_x10 hs5_x11 hs5_x12 hblk_pos
      (by decide) (by unfold ADDR_HBUF MEMORY_BYTES; simp; omega) (by decide) (by decide)
  have hq : hashInput s5 = wireWotsLeaf layer tree leaf ends := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF blocks hblk_pos hs5_x10 hs5_x11 (by decide) (by unfold ADDR_HBUF; simp; omega)]
    unfold wireWotsLeaf wireCircuit
    have hblk_eq : blocks = htWotsLeafBlocks layer := by rw [← hLB]; omega
    simp only [hblk_eq]
    apply mkQuery_congr; intro j hj
    rw [hmem5]
    by_cases hj0 : j = 0
    · subst hj0
      rw [hmem4 _ (by intro r hr; simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmem3,
          hmem2 _ (by intro r hr; simp at hr; rw [hr]; left; simp [ADDR_HBUF])]
      simpa [ADDR_HBUF] using hs1_w0
    · by_cases hj1 : j = 1
      · subst hj1
        rw [hmem4 _ (by intro r hr; simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmem3,
            hmem2 _ (by intro r hr; simp at hr; rw [hr]; left; simp [ADDR_HBUF])]
        simpa [ADDR_HBUF] using hs1_w1
      · by_cases hj2 : j < 2 + 2 * L
        · have hk := hs2_cp (j - 2) (by omega)
          rw [hmem4 _ (by intro r hr; simp at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
              hmem3, show 8 * j = 16 + 8 * (0 + (j - 2)) by omega, hk,
              hmem1 _ (by intro r hr; simp at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have hpair := hebuf ((j - 2) / 2) (by omega)
          have hj_split : (j - 2) % 2 = 0 ∨ (j - 2) % 2 = 1 := by omega
          rcases hj_split with hev | hodd
          · have haddr : 8 * (0 + (j - 2)) = 16 * ((j - 2) / 2) := by omega
            rw [haddr, hpair.1]
            simp [nodesPayloadWord, List.getElem?_eq_getElem (show (j - 2) / 2 < ends.length by omega),
                  List.getD_eq_getElem?_getD, hev, hj0, hj1, show j - 2 + 2 = j by omega]
          · have haddr : 8 * (0 + (j - 2)) = 16 * ((j - 2) / 2) + 8 := by omega
            rw [haddr, hpair.2]
            simp [nodesPayloadWord, List.getElem?_eq_getElem (show (j - 2) / 2 < ends.length by omega),
                  List.getD_eq_getElem?_getD, hodd, hj0, hj1]
        · rw [hs4_zp j (by omega) (by rw [hblk_eq]; exact hj)]
          simp [nodesPayloadWord, List.getElem?_eq_none (show ends.length ≤ (j - 2) / 2 by omega), hj0, hj1]
  have hHR := hbtHashRed56_spec cslB_al 112 codeAt_houtRed_sign hsubRed csl_call_hr s5 hpc5 hfEc hs5_x5 hval hq hs5_x12
  have hst05 : Steps signImage s (14 + 6 * (2 * L) + 5 + nZp + 4) (14 + 6 * (2 * L) + 5 + nZp + 4) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpS).trans hstZp).trans hstPre) rfl rfl
  refine (SimRun.steps_then hst05 hHR).conseq (m₂ := 360) (by omega) ?_
  rintro t ans c ⟨cHR, ⟨htpc, h14, h15, h16, hhout, hregHR, hmemHR, hstHR, hcyHR⟩, _, rfl⟩ _
  have hreg05 : RegsPreserved cslBodyClob s s5 :=
    (((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
      hreg4 (fun _ h => h) (by decide)).trans hreg5 (fun _ h => h) (by decide)
  have hmem05 : MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s s5 := fun a ha => by
    have h1 := ha (0x1000, 0x11c0) (by simp)
    rw [hmem5, hmem4 a (fun r hr => by simp at hr; rw [hr]; omega), hmem3,
        hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
        hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]
  refine ⟨htpc, h14, h15, h16, hhout, hreg05.trans hregHR (fun _ h => h) (by decide),
    hmem05.trans (fun a ha => hmemHR a (fun r hr => by simp at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp))),
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

private theorem cslPro_spec (layer tree leaf L maxStep : Nat)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_compute_single_ht_leaf)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 80)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 leaf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 maxStep) :
    ∃ s1, Steps signImage s 17 17 s1 ∧
      s1.pc = cslB + BitVec.ofNat 64 (4 * 17) ∧
      s1.getReg .x2 = s.getReg .x2 - 80#64 ∧
      s1.getReg .x9 = BitVec.ofNat 64 layer ∧
      s1.getReg .x18 = BitVec.ofNat 64 tree ∧
      s1.getReg .x22 = BitVec.ofNat 64 leaf ∧
      s1.getReg .x19 = BitVec.ofNat 64 L ∧
      s1.getReg .x20 = BitVec.ofNat 64 maxStep ∧
      s1.getReg .x21 = BitVec.ofNat 64 0 ∧
      s1.getReg .x23 = BitVec.ofNat 64 (hiMaskOf ([] : List Node).reverse) ∧
      s1.getMem (s.getReg .x2 - 80#64) = s.getReg .x1 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 8#64) = s.getReg .x8 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 16#64) = s.getReg .x9 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 24#64) = s.getReg .x18 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 32#64) = s.getReg .x19 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 40#64) = s.getReg .x20 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 48#64) = s.getReg .x21 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 56#64) = s.getReg .x22 ∧
      s1.getMem (s.getReg .x2 - 80#64 + 64#64) = s.getReg .x23 ∧
      RegsPreserved [.x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s s1 ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s s1 := by
  set sp := s.getReg .x2 with hspdef
  have hsp_sub_nat : ∀ k ≤ 80, (sp - 80#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 80 + k := fun k hk => by
    have h80 : (sp - 80#64).toNat = sp.toNat - 80 := by
      rw [BitVec.toNat_sub, show (80#64 : Word).toNat = 80 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h80, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hm80 : sp + 0xffffffffffffffb0#64 = sp - 80#64 := by bv_omega
  have hm72 : sp + 0xffffffffffffffb8#64 = sp - 80#64 + 8#64 := by bv_omega
  have hm64 : sp + 0xffffffffffffffc0#64 = sp - 80#64 + 16#64 := by bv_omega
  have hm56 : sp + 0xffffffffffffffc8#64 = sp - 80#64 + 24#64 := by bv_omega
  have hm48 : sp + 0xffffffffffffffd0#64 = sp - 80#64 + 32#64 := by bv_omega
  have hm40 : sp + 0xffffffffffffffd8#64 = sp - 80#64 + 40#64 := by bv_omega
  have hm32 : sp + 0xffffffffffffffe0#64 = sp - 80#64 + 48#64 := by bv_omega
  have hm24 : sp + 0xffffffffffffffe8#64 = sp - 80#64 + 56#64 := by bv_omega
  have hm16 : sp + 0xfffffffffffffff0#64 = sp - 80#64 + 64#64 := by bv_omega
  have hsubPro : CodeAt signImage cslB cslBlkPro := by have := CodeAt.sub codeAt_csl 0 17 (by decide); simpa [cslBlkPro] using this
  have hoblPro : cslSymPro.res.obligs s := by
    simp only [Result.obligs, cslSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ← hspdef,
      hm16, hm24, hm32, hm40, hm48, hm56, hm64, hm72, hm80]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstPro := symRun_reloc cslSymPro cslIndepPro hsubPro s hpc hoblPro
  set s1 := cslSymPro.res.st.toState s (cslSymPro.res.pc.eval s + (cslB - 0x1000#64))
  have hregPro : RegsPreserved [.x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s s1 := SymState.regsPreserved cslPresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 80, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 80, sp.toNat) (by simp)
    simp only [cslSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, ← hspdef, hm16, hm24, hm32, hm40, hm48, hm56, hm64, hm72, hm80]; intro heq)
    · rw [heq, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, hsp_sub_nat 64 (by omega)] at h1; omega
    · rw [heq, show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, hsp_sub_nat 56 (by omega)] at h1; omega
    · rw [heq, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, hsp_sub_nat 48 (by omega)] at h1; omega
    · rw [heq, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, hsp_sub_nat 40 (by omega)] at h1; omega
    · rw [heq, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)] at h1; omega
    · rw [heq, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)] at h1; omega
    · rw [heq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)] at h1; omega
    · rw [heq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)] at h1; omega
    · have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
      rw [heq, h0] at h1; omega
  have hne : ∀ a b : Nat, a ≤ 64 → b ≤ 64 → a ≠ b → sp - 80#64 + BitVec.ofNat 64 a ≠ sp - 80#64 + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
    have := congrArg BitVec.toNat heq; rw [hsp_sub_nat a (by omega), hsp_sub_nat b (by omega)] at this; omega
  have hsn0 : ∀ (c : Word) (b : Nat), 0 < b → b ≤ 64 → s.getReg .x2 + c = sp - 80#64 + BitVec.ofNat 64 b →
      sp - 80#64 ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun c b hb1 hb2 hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; have h := hne 0 b (by omega) hb2 (by omega)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hsn : ∀ (a : Nat) (c : Word) (b : Nat), a ≤ 64 → b ≤ 64 → a ≠ b →
      s.getReg .x2 + c = sp - 80#64 + BitVec.ofNat 64 b →
      sp - 80#64 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c b ha hb hab hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; exact hne a b ha hb hab
  have hse0 : sp - 80#64 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffb0#64⟩ := by dsimp only [Addr.eval, E.eval]; exact hm80.symm
  have hse : ∀ (a : Nat) (c : Word), s.getReg .x2 + c = sp - 80#64 + BitVec.ofNat 64 a →
      sp - 80#64 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c hc => by dsimp only [Addr.eval, E.eval]; exact hc.symm
  have hpc1 : s1.pc = cslB + BitVec.ofNat 64 (4 * 17) := by
    have hpc0 : cslSymPro.res.pc = .c 0x1044#64 := rfl
    dsimp only [s1]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx cslB 0 17
  refine ⟨s1, Steps.of_eq hstPro rfl rfl, hpc1,
    by simp only [s1, SymState.toState_getReg, cslSymPro.res, RegFile.get, E.eval, BinOp.eval, ← hspdef, hm80],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, ha0],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, ha1],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, ha2],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, ha3],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, ha4],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval],
    by simp [s1, cslSymPro.res, RegFile.get, E.eval, hiMaskOf],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hregPro, hmemPro⟩
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn0 _ 64 (by omega) (by omega) hm16), if_neg (hsn0 _ 56 (by omega) (by omega) hm24),
        if_neg (hsn0 _ 48 (by omega) (by omega) hm32), if_neg (hsn0 _ 40 (by omega) (by omega) hm40),
        if_neg (hsn0 _ 32 (by omega) (by omega) hm48), if_neg (hsn0 _ 24 (by omega) (by omega) hm56),
        if_neg (hsn0 _ 16 (by omega) (by omega) hm64), if_neg (hsn0 _ 8 (by omega) (by omega) hm72), if_pos hse0]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 8 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 8 _ 56 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 8 _ 48 (by omega) (by omega) (by omega) hm32), if_neg (hsn 8 _ 40 (by omega) (by omega) (by omega) hm40),
        if_neg (hsn 8 _ 32 (by omega) (by omega) (by omega) hm48), if_neg (hsn 8 _ 24 (by omega) (by omega) (by omega) hm56),
        if_neg (hsn 8 _ 16 (by omega) (by omega) (by omega) hm64), if_pos (hse 8 _ hm72)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 16 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 16 _ 56 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 16 _ 48 (by omega) (by omega) (by omega) hm32), if_neg (hsn 16 _ 40 (by omega) (by omega) (by omega) hm40),
        if_neg (hsn 16 _ 32 (by omega) (by omega) (by omega) hm48), if_neg (hsn 16 _ 24 (by omega) (by omega) (by omega) hm56),
        if_pos (hse 16 _ hm64)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 24 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 24 _ 56 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 24 _ 48 (by omega) (by omega) (by omega) hm32), if_neg (hsn 24 _ 40 (by omega) (by omega) (by omega) hm40),
        if_neg (hsn 24 _ 32 (by omega) (by omega) (by omega) hm48), if_pos (hse 24 _ hm56)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 32 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 32 _ 56 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 32 _ 48 (by omega) (by omega) (by omega) hm32), if_neg (hsn 32 _ 40 (by omega) (by omega) (by omega) hm40),
        if_pos (hse 32 _ hm48)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 40 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 40 _ 56 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 40 _ 48 (by omega) (by omega) (by omega) hm32), if_pos (hse 40 _ hm40)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 48 _ 64 (by omega) (by omega) (by omega) hm16), if_neg (hsn 48 _ 56 (by omega) (by omega) (by omega) hm24),
        if_pos (hse 48 _ hm32)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_neg (hsn 56 _ 64 (by omega) (by omega) (by omega) hm16), if_pos (hse 56 _ hm24)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cslSymPro.res, memEval]
    rw [if_pos (hse 64 _ hm16)]; rfl

private def cslEpiState (s3 : MachineState) : MachineState :=
  let s4 := cslSymEpi.res.st.toState s3 (cslSymEpi.res.pc.eval s3 + (cslB + BitVec.ofNat 64 (4 * 115) - 0x1000#64))
  s4.setPC (s4.getReg .x1 &&& ~~~1#64)

private theorem cslEpi_spec (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 80) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s3 : MachineState) (hpc3 : s3.pc = cslB + BitVec.ofNat 64 (4 * 115))
    (hs3_2 : s3.getReg .x2 = sp - 80#64) :
    Steps signImage s3 11 11 (cslEpiState s3) ∧
    (cslEpiState s3).pc = s3.getMem (sp - 80#64) &&& ~~~1#64 ∧
    (cslEpiState s3).getReg .x1 = s3.getMem (sp - 80#64) ∧
    (cslEpiState s3).getReg .x2 = sp ∧
    (cslEpiState s3).getReg .x8 = s3.getMem (sp - 80#64 + 8#64) ∧
    (cslEpiState s3).getReg .x9 = s3.getMem (sp - 80#64 + 16#64) ∧
    (cslEpiState s3).getReg .x18 = s3.getMem (sp - 80#64 + 24#64) ∧
    (cslEpiState s3).getReg .x19 = s3.getMem (sp - 80#64 + 32#64) ∧
    (cslEpiState s3).getReg .x20 = s3.getMem (sp - 80#64 + 40#64) ∧
    (cslEpiState s3).getReg .x21 = s3.getMem (sp - 80#64 + 48#64) ∧
    (cslEpiState s3).getReg .x22 = s3.getMem (sp - 80#64 + 56#64) ∧
    (cslEpiState s3).getReg .x23 = s3.getMem (sp - 80#64 + 64#64) ∧
    RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s3 (cslEpiState s3) ∧
    (∀ a, (cslEpiState s3).getMem a = s3.getMem a) := by
  have hsp_sub_nat : ∀ k ≤ 80, (sp - 80#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 80 + k := fun k hk => by
    have h80 : (sp - 80#64).toNat = sp.toNat - 80 := by
      rw [BitVec.toNat_sub, show (80#64 : Word).toNat = 80 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h80, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsubEpi : CodeAt signImage (cslB + BitVec.ofNat 64 (4 * 115)) cslBlkEpi := CodeAt.sub codeAt_csl 115 10 (by decide)
  have hoblEpi : cslSymEpi.res.obligs s3 := by
    simp only [Result.obligs, cslSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstEpi := symRun_reloc cslSymEpi cslIndepEpi hsubEpi s3 hpc3 hoblEpi
  set s4 := cslSymEpi.res.st.toState s3 (cslSymEpi.res.pc.eval s3 + (cslB + BitVec.ofNat 64 (4 * 115) - 0x1000#64))
  have hpc4 : s4.pc = cslB + BitVec.ofNat 64 (4 * 125) := by
    have hpc0 : cslSymEpi.res.pc = .c 0x1028#64 := rfl
    dsimp only [s4]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx cslB 115 10
  have hregEpi : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s3 s4 :=
    SymState.regsPreserved cslPresEpi s3 _
  have hmemEpi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil cslMemEpi s3 _
  have hs4_ra : s4.getReg .x1 = s3.getMem (sp - 80#64) := by
    simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, hs3_2, BitVec.add_zero]
  have hcs : cslEpiState s3 = s4.setPC (s4.getReg .x1 &&& ~~~1#64) := rfl
  rw [hcs]
  refine ⟨Steps.of_eq (hstEpi.trans (Steps.of_ret codeAt_csl 125 rfl s4 hpc4)) rfl rfl,
    by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_ra],
    by rw [MachineState.getReg_setPC]; exact hs4_ra,
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2]; bv_omega,
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cslSymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregEpi r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmemEpi a⟩

/-- Full RV64IM specification of `compute_single_ht_leaf` (`SG_PC_compute_single_ht_leaf = 0x2d6c`):
    lockstep-simulates `Scheme.leafM skSeed layer tree leaf none` for any `layer < 4`, `leaf < 4096`. -/
theorem computeSingleHtLeaf_spec (skSeed : BitVec 128) (layer tree leaf : Nat)
    (hl4 : layer < 4) (hlf : leaf < 4096)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_compute_single_ht_leaf)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 80)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 leaf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htL layer))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (leafM skSeed layer tree leaf none) 55000
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.2 = [] ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        HoutAt t res.1 ∧
        RegsPreserved cslClob s t ∧
        MemEqOutside (cslMem (s.getReg .x2)) s t ∧
        cost.steps ≤ 55000 ∧ cost.cycles ≤ 314000) := by
  set L := htL layer
  set maxStep := htW layer - 1
  set sp := s.getReg .x2 with hspdef
  have hL_ev : L % 2 = 0 := by rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hL1 : 2 ≤ L := by rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hL2 : L ≤ 24 := htL_le_24 layer
  have hms : maxStep ≤ 79 := htW_sub1_le_79 layer
  have hsp_sub_nat : ∀ k ≤ 80, (sp - 80#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 80 + k := fun k hk => by
    have h80 : (sp - 80#64).toNat = sp.toNat - 80 := by
      rw [BitVec.toNat_sub, show (80#64 : Word).toNat = 80 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h80, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  obtain ⟨s1, hstPro, hpc1, hs1_2, hs1_9, hs1_18, hs1_22, hs1_19, hs1_20, hs1_21, hs1_23,
    hsav0, hsav8, hsav16, hsav24, hsav32, hsav40, hsav48, hsav56, hsav64, hregPro, hmemPro⟩ :=
    cslPro_spec layer tree leaf L maxStep s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha3 ha4
  have hpairs := cslPairLoop_spec skSeed layer tree leaf L maxStep (by omega) hlf hL_ev hL1 hL2 hms
    (L / 2) 0 [] s1 (by omega) rfl (by rw [if_neg (by omega)]; exact hpc1) hs1_9 hs1_18 hs1_22 hs1_19 hs1_20 hs1_21 hs1_23
    (by rw [hmemPro 16#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk0])
    (by rw [hmemPro 24#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk1])
    (fun i hi => by simp at hi)
  unfold leafM; dsimp only
  have hnp : (htL layer + 1) / 2 = L / 2 := by omega
  rw [hnp]
  refine (SimRun.steps_then hstPro
    (SimRun.bind (m₂ := 360 + 11)
      (P₂ := fun _ _ _ t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ res.2 = [] ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧ HoutAt t res.1 ∧
        RegsPreserved cslClob s t ∧ MemEqOutside (cslMem sp) s t ∧
        c.steps ≤ 371 ∧ c.cycles ≤ 371 + ORACLE_QUERY_RISCV_CYCLES * 7)
      hpairs (fun s2 pRes _ ⟨hs2_pc, hlenP, hsvP, hs2_23, hebuf2, hregP, hmemP, _, _⟩ _ => by
      have hleaf := cslLeafHash_spec layer tree leaf L pRes.1 (by omega) hlf hL_ev hL1 hL2 (htWotsLeafBlocks_eq_div layer) hlenP s2 hs2_pc
        ((hregP .x9 (by decide)).trans hs1_9) ((hregP .x18 (by decide)).trans hs1_18)
        ((hregP .x22 (by decide)).trans hs1_22) ((hregP .x19 (by decide)).trans hs1_19) hs2_23 hebuf2
      have hblk7 : (wireWotsLeaf layer tree leaf pRes.1).blocks ≤ 7 := by
        rw [blocks_wireWotsLeaf]; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      refine (SimRun.then_steps (k := 11) (cyc := 11) (f := cslEpiState)
        (hleaf.map (fun a => (a, pRes.2)))
        (fun s3 _ _ ⟨_, ⟨hs3_pc, _, _, _, _, hregL, _, _, _⟩, _⟩ _ =>
          (cslEpi_spec sp hsp_al hsp_lo hsp_hi s3 hs3_pc
            ((hregL .x2 (by decide)).trans ((hregP .x2 (by decide)).trans hs1_2))).1)).conseq
        (by omega) ?_
      rintro t res c ⟨s3, c1, ⟨ans, ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hhout3, hregL, hmemL, hstL, hcyL⟩, rfl⟩, _, rfl, rfl⟩ _
      have hs3_2 : s3.getReg .x2 = sp - 80#64 := (hregL .x2 (by decide)).trans ((hregP .x2 (by decide)).trans hs1_2)
      obtain ⟨_, hepc, he1, he2, he8, he9, he18, he19, he20, he21, he22, he23, hregEpi, hmemEpi⟩ :=
        cslEpi_spec sp hsp_al hsp_lo hsp_hi s3 hs3_pc hs3_2
      have hstk : ∀ k ≤ 64, s3.getMem (sp - 80#64 + BitVec.ofNat 64 k) = s1.getMem (sp - 80#64 + BitVec.ofNat 64 k) := fun k hk => by
        rw [hmemL _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hsp_sub_nat k (by omega)]; omega)),
            hmemP _ (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (right; rw [hsp_sub_nat k (by omega)]; omega))]
      have hstk0 : s3.getMem (sp - 80#64) = s1.getMem (sp - 80#64) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hstk 0 (by omega)
      have hmem13 : MemEqOutside (cslMem sp) s s3 := fun a ha => by
        rw [hmemL a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [cslMem])),
            hmemP a (fun r hr => by
              simp at hr; rcases hr with rfl | rfl | rfl | rfl
              · have := ha (0x1000, 0x11c0) (by simp [cslMem]); omega
              · exact ha _ (by simp [cslMem])
              · exact ha _ (by simp [cslMem])
              · exact ha _ (by simp [cslMem])),
            hmemPro a (fun r hr => by simp at hr; rw [hr, ← hspdef]; exact ha (sp.toNat - 80, sp.toNat) (by simp [cslMem]))]
      refine ⟨by rw [hepc, hstk0, hsav0], hsvP,
        by rw [hregEpi .x14 (by decide), hs3_14],
        by rw [hregEpi .x15 (by decide), hs3_15],
        by rw [hregEpi .x16 (by decide), hs3_16],
        hhout3.of_eq hmemEpi, ?_,
        fun a ha => (hmemEpi a).trans (hmem13 a ha),
        by simp only [ExecCost.add]; omega,
        by have hbm := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hblk7; simp only [ExecCost.add]; omega⟩
      · intro r hr
        by_cases h2  : r = .x2;  · subst h2; exact he2.trans hspdef
        by_cases h8  : r = .x8;  · subst h8; rw [he8, hstk 8 (by omega), hsav8]
        by_cases h9  : r = .x9;  · subst h9; rw [he9, hstk 16 (by omega), hsav16]
        by_cases h18 : r = .x18; · subst h18; rw [he18, hstk 24 (by omega), hsav24]
        by_cases h19 : r = .x19; · subst h19; rw [he19, hstk 32 (by omega), hsav32]
        by_cases h20 : r = .x20; · subst h20; rw [he20, hstk 40 (by omega), hsav40]
        by_cases h21 : r = .x21; · subst h21; rw [he21, hstk 48 (by omega), hsav48]
        by_cases h22 : r = .x22; · subst h22; rw [he22, hstk 56 (by omega), hsav56]
        by_cases h23 : r = .x23; · subst h23; rw [he23, hstk 64 (by omega), hsav64]
        have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
        rw [hregEpi r (by simp [h1, h2, h8, h9, h18, h19, h20, h21, h22, h23]),
            hregL r (by intro h; apply hr; simp [cslBodyClob] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide),
            hregP r (by intro h; apply hr; simp [cslBodyClob] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide),
            hregPro r (by simp [h2, h9, h18, h19, h20, h21, h22, h23])]))).conseq (m₂ := 55000)
              (by have hLdiv : L / 2 ≤ 12 := by omega
                  have hm := Nat.mul_le_mul hLdiv (show 120 + 52 * maxStep ≤ 120 + 52 * 79 by omega)
                  omega) ?_
  rintro t res c ⟨c0, ⟨s2, pRes, c1, c2, ⟨_, _, _, _, _, _, _, hstP, hcyP⟩, _,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
  have hLdiv : L / 2 ≤ 12 := by omega
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  rw [hO] at hcyP hcy2
  have hm1 := Nat.mul_le_mul hLdiv (show 120 + 52 * maxStep ≤ 120 + 52 * 79 by omega)
  have hm2 := Nat.mul_le_mul hLdiv (show 120 + 130 + 2 * (28 + 130) * maxStep ≤ 120 + 130 + 2 * (28 + 130) * 79 by omega)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
