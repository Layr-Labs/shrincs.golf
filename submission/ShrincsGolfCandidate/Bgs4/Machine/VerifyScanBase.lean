import ShrincsGolfCandidate.Bgs4.Machine.VerifyCore
import ShrincsGolfCandidate.Bgs4.Scan.Spec

/-!
# RV64IM Verification Proof, part 2: hypertree invariants and the counter scan (`0x1d8c`)

Memory invariant of the hypertree phase (the unpacked HT *bases* `ctr / 4`), the hypertree header
block (`slli t3, t2, 26` builds the `H_wots` header of counter `4 * base`), the final PK check, and
the simulation of the scan routine at `0x1d8c` against the tail of
`searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) 4 (4 * base)`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 2000

/-! ============================================================================
    SECTION 8: Phase 4 — Hypertree Loop (`ver_ht_loop`)
    ============================================================================ -/

theorem InputsIntact.jal {s₀ s : MachineState} (h : InputsIntact s₀ s) (v p : Word) :
    InputsIntact s₀ ((s.setReg .x1 v).setPC p) := fun a ha => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact h a ha

theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

/-- Unpacked HT *bases* `ctr / 4` (written by the unpack routine) at `ADDR_CTRS + 8 * (l + 1)`. -/
def CtrsHtAt (ctrsHt : Fin D_LAYERS → BitVec 24) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS,
    s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 ((ctrsHt l).toNat / 4)

/-- Memory invariant of the hypertree phase. -/
def HtInv (s₀ : MachineState) (ctrsHt : Fin D_LAYERS → BitVec 24) (s : MachineState) : Prop :=
  InputsIntact s₀ s ∧ HtParamsTableAt s ∧ CtrsHtAt ctrsHt s

/-- Scratch ranges avoiding the inputs, `ADDR_CTRS[0..40)` and `ADDR_HT_PARAMS[0..512)`. -/
def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, 0x1000 ≤ rng.1 ∧ (rng.2 ≤ 0x1350 ∨ 0x1378 ≤ rng.1) ∧
    (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1)

theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtParamsTableAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtParamsTableAt t := by
  intro l hl
  have hw : ∀ k, k < 128 → t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (fun rng hrng => by
      have := hs rng hrng
      rw [htParams_word_toNat l k hl hk]; omega)
  have hw0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have h0 := hw 0 (by decide)
    rwa [BitVec.add_zero] at h0
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpar l hl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7, (hw 64 (by decide)).trans h8,
    (hw 72 (by decide)).trans h9⟩

theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {ctrsHt : Fin D_LAYERS → BitVec 24}
    (hctr : CtrsHtAt ctrsHt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1350 ∨ 0x1378 ≤ rng.1) : CtrsHtAt ctrsHt t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    {ctrsHt : Fin D_LAYERS → BitVec 24}
    (h : HtInv s₀ ctrsHt s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) :
    HtInv s₀ ctrsHt t :=
  ⟨InputsIntact.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).1),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.2),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).2.1)⟩

theorem HtInv.of_memEq {s₀ s t : MachineState} {ctrsHt : Fin D_LAYERS → BitVec 24}
    (h : HtInv s₀ ctrsHt s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv s₀ ctrsHt t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
theorem htSafe_dig : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide
theorem htSafe_dw : HtSafe decodeWotsMem := by unfold HtSafe decodeWotsMem; decide
theorem htSafe_er : HtSafe bgsExtractRanksMem := by unfold HtSafe bgsExtractRanksMem; decide
theorem htSafe_bgsLayer : HtSafe verBgsLayerMem := by unfold HtSafe verBgsLayerMem; decide
theorem htSafe_vt : HtSafe (htVerTreeMem SP_INIT) := by
  unfold HtSafe htVerTreeMem; rw [sp_init_toNat]; unfold MEMORY_BYTES; decide

theorem htAddr_obligs (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) : vrSymHtAddr.res.obligs s := by
  unfold D_LAYERS at hl
  simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3]
  interval_cases l <;> decide

theorem htAddr_facts (s : MachineState) (l remPos : Nat) (hl : l < D_LAYERS)
    (hrem : remPos < 2 ^ 37)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hpar : HtParamsTableAt s) (pc : Word) :
    (vrSymHtAddr.res.st.toState s pc).getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x7 =
      s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) := by
  unfold D_LAYERS at hl
  have haddr : BitVec.ofNat 64 l <<< 7 + 11264#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hh : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = BitVec.ofNat 64 (htHeight l) :=
    (hpar l hl).1
  have hhl : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr, hh]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_and_two_pow_sub_one hrem (by omega)
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_ofNat_shr (lt_trans hrem (by decide))
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh3,
      hcaddr]


/-! ### `H_wots` hash-buffer words and the header block (`0x1440..0x149c`) -/

/-- The eight 64-bit words of `wireHWots l tree leaf c curRoot`. -/
def hwWord (l tree leaf c : Nat) (curRoot : Node) (w : Nat) : Word :=
  if w = 0 then BitVec.ofNat 64 (
      TAG_H_WOTS +
      (l % 16) * 2 ^ 8 +
      (leaf % 4096) * 2 ^ 12 +
      (c % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit curRoot * 2 ^ 48)
  else if w = 1 then BitVec.ofNat 64 tree
  else if w = 2 then nodeLo0 curRoot
  else if w = 3 then nodeLo1 curRoot
  else 0

theorem wireHWots_eq_hw (l tree leaf c : Nat) (curRoot : Node) :
    wireHWots l tree leaf c curRoot = mkQuery 1 (by decide) (hwWord l tree leaf c curRoot) := rfl

/-- The hash buffer `HBUF[0..64)` holds the `H_wots` query of counter `c`. -/
def HbufHW (l tree leaf c : Nat) (curRoot : Node) (s : MachineState) : Prop :=
  ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = hwWord l tree leaf c curRoot j

theorem HbufHW.of_memEqOutside {ranges : List (Nat × Nat)} {l tree leaf c : Nat} {curRoot : Node}
    {s t : MachineState} (h : HbufHW l tree leaf c curRoot s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1000 ∨ 0x1040 ≤ rng.1) : HbufHW l tree leaf c curRoot t := by
  intro j hj
  rw [hm _ (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    omega)]
  exact h j hj

theorem HbufHW.of_memEq {l tree leaf c : Nat} {curRoot : Node} {s t : MachineState}
    (h : HbufHW l tree leaf c curRoot s) (hm : ∀ a, t.getMem a = s.getMem a) :
    HbufHW l tree leaf c curRoot t := fun j hj => (hm _).trans (h j hj)

theorem hashInput_of_hbufHW {l tree leaf c : Nat} {curRoot : Node} (s : MachineState)
    (h10 : s.getReg .x10 = ADDR_HBUF) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * 1))
    (hb : HbufHW l tree leaf c curRoot s) : hashInput s = wireHWots l tree leaf c curRoot := by
  rw [hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl h10 h11 (by decide) (by decide), wireHWots_eq_hw]
  exact mkQuery_congr (fun j hj => hb j (by omega))

theorem hwWord_succ_zero (l tree leaf c : Nat) (curRoot : Node) (hc : c + 1 < 2 ^ 24) :
    hwWord l tree leaf (c + 1) curRoot 0 = hwWord l tree leaf c curRoot 0 + 0x1000000#64 := by
  rw [hwWord, hwWord, if_pos rfl, if_pos rfl, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 24),
    show (0x1000000#64 : Word) = BitVec.ofNat 64 (2 ^ 24) from rfl, bv_ofNat_add]
  congr 1; ring

theorem hwWord_succ_ne (l tree leaf c : Nat) (curRoot : Node) (j : Nat) (hj : j ≠ 0) :
    hwWord l tree leaf (c + 1) curRoot j = hwWord l tree leaf c curRoot j := by
  simp [hwWord, hj]

theorem shl26_eq_shl24_mul4 (b : Nat) (hb : b < 2 ^ 22) :
    BitVec.ofNat 64 b <<< 26 = BitVec.ofNat 64 (4 * b) <<< 24 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 * b < 2 ^ 64 by omega),
    show 4 * b * 2 ^ 24 = b * 2 ^ 26 by ring]

/-- The `H_wots` header block (`slli t3, t2, 26` on the unpacked base `ctrL / 4`). -/
theorem htHdr_facts (s : MachineState) (l leaf ctrL tree : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc4 : ctrL % 4 = 0) (hc : ctrL < 2 ^ 24)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x7 = BitVec.ofNat 64 (ctrL / 4))
    (hs25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot))
    (hs18 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs23 : s.getReg .x23 = nodeLo0 curRoot)
    (hs24 : s.getReg .x24 = nodeLo1 curRoot) (pc : Word) :
    HbufHW l tree leaf ctrL curRoot (vrSymHtHdr.res.st.toState s pc) ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x10 = ADDR_HBUF ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x5 = 0#64 ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x12 = ADDR_HOUT ∧
    MemEqOutside [(0x1000, 0x1040)] s (vrSymHtHdr.res.st.toState s pc) := by
  refine ⟨?_, by simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HBUF],
    by simp [vrSymHtHdr.res, RegFile.get, E.eval], by simp [vrSymHtHdr.res, RegFile.get, E.eval],
    by simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HOUT], ?_⟩
  · intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh26 : (26#64 : Word).toNat % 64 = 26 := rfl
    have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs3, hs20, hs7, hs25, hsh8, hsh12, hsh26, hsh48, ↓reduceIte, hwWord]
      rw [shl26_eq_shl24_mul4 _ (by omega), show 4 * (ctrL / 4) = ctrL by omega]
      exact pack_wireHWots_w0 l leaf ctrL curRoot hl hlf hc
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs18, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs23, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs24, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hwWord]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, hwWord]
  · apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHtHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)

theorem htCallVt_facts (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hpar : HtParamsTableAt s) (pc : Word) :
    vrSymHtCallVt.res.obligs s ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x9 = BitVec.ofNat 64 l ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x24 = BitVec.ofNat 64 (htL l) ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
  unfold D_LAYERS at hl
  obtain ⟨_, hL, hW, -⟩ := hpar l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, vrSymHtCallVt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs26]
    interval_cases l <;> decide
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, hs3]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hL]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hW]
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
    rwa [Nat.sub_add_cancel hw1] at h

theorem htVt_steps_le (l : Nat) (hl : l < D_LAYERS) :
    htVerTreeMaxSteps (htL l) (htHeight l) (htV l) ≤ 14050 ∧
    htVerTreeMaxCycles (htL l) (htHeight l) (htV l) ≤ 104097 := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide


/-! ============================================================================
    SECTION 9: Final PK Check & Hypertree Phase Wrapper
    ============================================================================ -/

/-- Final PK check (`0x14dc..0x14f4`) or immediate `ver_fail` when `htRes = none`. -/
theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option Node) (s : MachineState)
    (hinp : InputsIntact s₀ s)
    (hmatch : match htRes with
      | none => s.pc = VR_PC_ver_fail
      | some topRoot =>
          s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) ∧
          s.getReg .x23 = nodeLo0 topRoot ∧
          s.getReg .x24 = nodeLo1 topRoot) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) 6
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 6) := by
  have hsubPk0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 311)) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 311 2 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 313)) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 313 2 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 315)) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 315 2 (by rw [verifyTopCode_len]; decide)
  have hecallOk_code : verifyTopCode[317]? = some 0x00000073#32 := rfl
  have hpk0 : s.getMem 32#64 = pk.extractLsb' 0 64 := by
    rw [hinp 32#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
  have hpk1 : s.getMem 40#64 = pk.extractLsb' 64 64 := by
    rw [hinp 40#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
  cases htRes with
  | none =>
    refine (verFail_simRun s hmatch).conseq (m₂ := 6) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some topRoot =>
    obtain ⟨hpc, hs23, hs24⟩ := hmatch
    have hstPk0 : Steps verifyImage s 2 2 _ := symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s hpc trivial
    set s1 := vrSymPk0.res.st.toState s
      (vrSymPk0.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 311) - 0x1000#64)) with hs1_def
    have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved vrPresPk0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_24 : s1.getReg .x24 = nodeLo1 topRoot := by rw [hregs1 .x24 (by decide), hs24]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    by_cases hlo0 : nodeLo0 topRoot = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 313) := by
        simp only [s1, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, hs23, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hstPk1 : Steps verifyImage s1 2 2 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 trivial
      set s2 := vrSymPk1.res.st.toState s1
        (vrSymPk1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 313) - 0x1000#64)) with hs2_def
      by_cases hlo1 : nodeLo1 topRoot = pk.extractLsb' 64 64
      · have hpk_eq : nodeLo topRoot = pk := (nodeLo_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 315) := by
          simp only [s2, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, hs1_24, hpk1', hlo1,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2
          (vrSymOk.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 315) - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 317) := by
          simp only [s3, SymState.toState_pc, vrSymOk.res, E.eval]; decide
        have hOkSteps : Steps verifyImage s 6 6 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [top_fetch_eq 317 _ hecallOk_code s3 hpc3, decode_ecall],
          by simp [s3, vrSymOk.res, RegFile.get, E.eval],
          by simp [s3, vrSymOk.res, RegFile.get, E.eval], by simp⟩
      · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo1 ((nodeLo_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc2 : s2.pc = VR_PC_ver_fail := by
          simp only [s2, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, hs1_24, hpk1',
            bne_iff_ne.mpr hlo1, ↓reduceIte]
          decide
        have hP01 : Steps verifyImage s 4 4 s2 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s2 hpc2)).conseq (m₂ := 6) le_rfl ?_
        rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩
    · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo0 ((nodeLo_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc1 : s1.pc = VR_PC_ver_fail := by
        simp only [s1, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, hs23, hpk0,
          bne_iff_ne.mpr hlo0, ↓reduceIte]
        decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s1 hpc1)).conseq (m₂ := 6) (by omega) ?_
      rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
      exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩

/-! ============================================================================
    SECTION 10: Phases 1–3 — Tables, `H_msg`, `check_hmsg`, Ranks, BGS FTS
    ============================================================================ -/

theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (32 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

theorem htParams_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t :=
  htParams_of_memEqOutside (ranges := []) h (fun a _ => hm a) (fun _ h => by simp at h)

theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide


/-! ============================================================================
    SECTION 8b: Scan Routine (`0x1d8c..0x1ddc`)
    ============================================================================ -/

/-- The 20 words of the scan routine at `0x1d8c` (`verifyCode[867..887)`). -/
def scanCode : List (BitVec 32) := [
  0x00008413#32, 0x00300d93#32, 0x00018513#32, 0xca5ff0ef#32, 0x02051e63#32,
  0x020d8c63#32, 0xfffd8d93#32, 0x00001337#32, 0x00033283#32, 0x010003b7#32,
  0x007282b3#32, 0x00533023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0xfc1ff06f#32, 0x00040067#32]

theorem scanCode_len : scanCode.length = 20 := rfl

set_option maxRecDepth 8000 in
theorem scanCode_take_eq :
    (verifyImage.code.drop (((0x1d8c#64 : Word).toNat - 0x1000) / 4)).take scanCode.length =
      scanCode := by
  change (verifyCode.drop 867).take 20 = scanCode
  rfl

theorem codeAt_scan : CodeAt verifyImage 0x1d8c#64 scanCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [scanCode_len]; decide) scanCode_take_eq

theorem codeAt_scan_blk (idx len : Nat) (pc : Word) (hlen : idx + len ≤ 20)
    (hpc : (0x1d8c#64 : Word) + BitVec.ofNat 64 (4 * idx) = pc) :
    CodeAt verifyImage pc ((scanCode.drop idx).take len) :=
  hpc ▸ CodeAt.sub codeAt_scan idx len (by rw [scanCode_len]; exact hlen)

theorem scan_fetch_eq (idx : Nat) (w : BitVec 32) (hw : scanCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1d8c#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_scan idx w hw s hpc

def scBlkPro  : List (BitVec 32) := (scanCode.drop 0).take 2
def scBlkHead : List (BitVec 32) := (scanCode.drop 2).take 1
def scBlkBne  : List (BitVec 32) := (scanCode.drop 4).take 1
def scBlkBeq  : List (BitVec 32) := (scanCode.drop 5).take 1
def scBlkInc  : List (BitVec 32) := (scanCode.drop 6).take 11
def scBlkJ    : List (BitVec 32) := (scanCode.drop 18).take 1

shrincs_block scSymPro  := symRun {} scBlkPro  0x1000#64 8
shrincs_block scSymHead := symRun {} scBlkHead 0x1000#64 8
shrincs_block scSymBne  := symRun {} scBlkBne  0x1000#64 8
shrincs_block scSymBeq  := symRun {} scBlkBeq  0x1000#64 8
shrincs_block scSymInc  := symRun {} scBlkInc  0x1000#64 16
shrincs_block scSymJ    := symRun {} scBlkJ    0x1000#64 8

theorem scIndepPro  : allPcIndep scBlkPro  = true := rfl
theorem scIndepHead : allPcIndep scBlkHead = true := rfl
theorem scIndepBne  : allPcIndep scBlkBne  = true := rfl
theorem scIndepBeq  : allPcIndep scBlkBeq  = true := rfl
theorem scIndepInc  : allPcIndep scBlkInc  = true := rfl
theorem scIndepJ    : allPcIndep scBlkJ    = true := rfl

theorem scPresPro  : regFilePreserved [.x8, .x27] scSymPro.res.st.regs = true := rfl
theorem scPresHead : regFilePreserved [.x10] scSymHead.res.st.regs = true := rfl
theorem scPresBne  : regFilePreserved [] scSymBne.res.st.regs = true := rfl
theorem scPresBeq  : regFilePreserved [] scSymBeq.res.st.regs = true := rfl
theorem scPresInc  : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x27] scSymInc.res.st.regs = true := rfl
theorem scPresJ    : regFilePreserved [] scSymJ.res.st.regs = true := rfl

theorem scMemNilPro  : scSymPro.res.st.mem = [] := rfl
theorem scMemNilHead : scSymHead.res.st.mem = [] := rfl
theorem scMemNilBne  : scSymBne.res.st.mem = [] := rfl
theorem scMemNilBeq  : scSymBeq.res.st.mem = [] := rfl
theorem scMemNilJ    : scSymJ.res.st.mem = [] := rfl

theorem decode_jal_scan : decodeInstruction 0x0e9000ef#32 = some (.base (.JAL .x1 0x8e8#21)) := rfl
theorem decode_jal_scan_dw : decodeInstruction 0xca5ff0ef#32 = some (.base (.JAL .x1 0x1ffca4#21)) := rfl
theorem decode_jalr_s0 : decodeInstruction 0x00040067#32 = some (.base (.JALR .x0 .x8 0#12)) := rfl


/-- `jalr zero, 0(s0)` at `0x1dd8` back to the hypertree loop (`0x14a8`). -/
theorem scan_ret_steps (s : MachineState) (hpc : s.pc = 0x1dd8#64) (h8 : s.getReg .x8 = 0x14a8#64) :
    Steps verifyImage s 1 1 (s.setPC 0x14a8#64) := by
  have hf : fetch verifyImage s = some (.base (.JALR .x0 .x8 0#12)) := by
    rw [scan_fetch_eq 19 _ rfl s (by rw [hpc]; decide), decode_jalr_s0]
  have hs : ordinaryStep s (.base (.JALR .x0 .x8 0#12)) =
      some (s.setPC (s.getReg .x8 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  have h := Steps.step hf hs (Steps.refl _)
  rw [h8, show (0x14a8#64 &&& ~~~1#64 : Word) = 0x14a8#64 by decide] at h
  exact h

/-- Registers clobbered by one scan trial (`mv a0, gp; jal decode_wots; bne`). -/
def scanTrialClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- One trial of the scan loop from `0x1d94`: `decode_wots` on the answer in `HOUT`, then `bne`. -/
theorem scanTrial_steps (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = 0x1d94#64) (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hpar : HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState), k ≤ 189 ∧ c ≤ 327 ∧ Steps verifyImage s k c t ∧
      RegsPreserved scanTrialClob s t ∧ MemEqOutside decodeWotsMem s t ∧
      (match decodeWots l ans with
       | some v => t.pc = 0x1dd8#64 ∧ t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 23, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.pc = 0x1da0#64 ∧ t.getReg .x10 = 0#64) := by
  -- 1. mv a0, gp
  have hstH : Steps verifyImage s 1 1 _ :=
    symRun_reloc scSymHead scIndepHead (codeAt_scan_blk 2 1 0x1d94#64 (by decide) (by decide))
      s hpc trivial
  set s1 := scSymHead.res.st.toState s (scSymHead.res.pc.eval s + (0x1d94#64 - 0x1000#64))
    with hs1_def
  have hpc1 : s1.pc = 0x1d98#64 := by
    simp only [s1, SymState.toState_pc, scSymHead.res, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [s1, SymState.toState_getReg, scSymHead.res, RegFile.get, E.eval]; exact hs3
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved scPresHead s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil scMemNilHead s _
  -- 2. jal ra, decode_wots
  have hfJ : fetch verifyImage s1 = some (.base (.JAL .x1 0x1ffca4#21)) := by
    rw [scan_fetch_eq 3 _ rfl s1 (by rw [hpc1]; decide), decode_jal_scan_dw]
  have hstJ := Steps.of_jal_ra hfJ
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ffca4#21) with hs2_def
  have hpc2 : s2.pc = VR_PC_decode_wots := by
    change s1.pc + signExtend21 0x1ffca4#21 = _; rw [hpc1]; decide
  have hs2_ra : s2.getReg .x1 = 0x1d9c#64 := by
    rw [hs2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hs2_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10]
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hregs2 : RegsPreserved [.x1, .x10] s s2 :=
    hregs1.trans (regs_jal s1 _ _) (by decide) (by decide)
  -- 3. decode_wots
  obtain ⟨kDw, cDw, s3, hkDw, hcDw, hst3, hpc3, hpost3, hregs3, hmem3⟩ :=
    decodeWots_spec codeAt_decodeWots_verify l hl ans s2 hpc2 hs2_10 (htParams_of_memEq hpar hmem2)
      (by rw [hmem2]; exact hm0) (by rw [hmem2]; exact hm1)
  have hpc3' : s3.pc = 0x1d9c#64 := by rw [hpc3, hs2_ra]; decide
  -- 4. bne a0, zero, done
  have hstB : Steps verifyImage s3 1 1 _ :=
    symRun_reloc scSymBne scIndepBne (codeAt_scan_blk 4 1 0x1d9c#64 (by decide) (by decide))
      s3 hpc3' trivial
  set s4 := scSymBne.res.st.toState s3 (scSymBne.res.pc.eval s3 + (0x1d9c#64 - 0x1000#64))
    with hs4_def
  have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved scPresBne s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil scMemNilBne s3 _
  refine ⟨1 + 1 + kDw + 1, 1 + 1 + cDw + 1, s4, by omega, by omega,
    Steps.of_eq (((hstH.trans hstJ).trans hst3).trans hstB) (by omega) (by omega),
    (hregs2.trans (c := scanTrialClob) hregs3 (by decide) (by decide)).trans hregs4 (fun _ h => h)
      (by simp),
    fun a ha => (hmem4 a).trans ((hmem3 a ha).trans (hmem2 a)), ?_⟩
  cases hdw : decodeWots l ans with
  | none =>
    rw [hdw] at hpost3
    have h10 : s3.getReg .x10 = 0#64 := hpost3
    refine ⟨?_, by rw [hregs4 .x10 (by simp)]; exact h10⟩
    simp only [s4, SymState.toState_pc, scSymBne.res, E.eval, CmpOp.eval, h10]
    decide
  | some v =>
    rw [hdw] at hpost3
    obtain ⟨h10, hdig⟩ := hpost3
    refine ⟨?_, by rw [hregs4 .x10 (by simp)]; exact h10, fun i hi => ?_⟩
    · simp only [s4, SymState.toState_pc, scSymBne.res, E.eval, CmpOp.eval, h10]
      decide
    · have hgb : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
          s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
        unfold MachineState.getByte; rw [hmem4]
      rw [hgb]; exact hdig i hi

/-- `beq s11, zero` (not taken) + the counter-increment block: `HBUF[0] += 2^24`, hash setup. -/
theorem scanInc_facts (l tree leaf c k' : Nat) (curRoot : Node) (s : MachineState)
    (hpc : s.pc = 0x1da0#64) (hs27 : s.getReg .x27 = BitVec.ofNat 64 (k' + 1))
    (hk : k' + 1 < 2 ^ 24) (hc : c + 1 < 2 ^ 24) (hbuf : HbufHW l tree leaf c curRoot s) :
    ∃ t, Steps verifyImage s 12 12 t ∧ t.pc = 0x1dd0#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧
      t.getReg .x12 = ADDR_HOUT ∧ t.getReg .x27 = BitVec.ofNat 64 k' ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x27] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t ∧ HbufHW l tree leaf (c + 1) curRoot t := by
  -- beq s11, zero, done (not taken)
  have hstQ : Steps verifyImage s 1 1 _ :=
    symRun_reloc scSymBeq scIndepBeq (codeAt_scan_blk 5 1 0x1da0#64 (by decide) (by decide))
      s hpc trivial
  set s5 := scSymBeq.res.st.toState s (scSymBeq.res.pc.eval s + (0x1da0#64 - 0x1000#64))
    with hs5_def
  have hregs5 : RegsPreserved [] s s5 := SymState.regsPreserved scPresBeq s _
  have hmem5 : ∀ a, s5.getMem a = s.getMem a := SymState.memEq_of_nil scMemNilBeq s _
  have hne : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h' := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_small (by omega)] at h'
    simp at h'
  have hpc5 : s5.pc = 0x1da4#64 := by
    simp only [s5, SymState.toState_pc, scSymBeq.res, E.eval, CmpOp.eval, hs27, hne,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hs5_27 : s5.getReg .x27 = BitVec.ofNat 64 (k' + 1) := by rw [hregs5 .x27 (by simp), hs27]
  -- increment block (11 steps)
  have hstI : Steps verifyImage s5 11 11 _ :=
    symRun_reloc scSymInc scIndepInc (codeAt_scan_blk 6 11 0x1da4#64 (by decide) (by decide))
      s5 hpc5 trivial
  set t := scSymInc.res.st.toState s5 (scSymInc.res.pc.eval s5 + (0x1da4#64 - 0x1000#64))
    with ht_def
  have hregsT : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x27] s5 t :=
    SymState.regsPreserved scPresInc s5 _
  have hmemT : MemEqOutside [(0x1000, 0x1008)] s5 t := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1008) List.mem_cons_self
    simp only [scSymInc.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide
  have hw0 : t.getMem 0x1000#64 = s.getMem 0x1000#64 + 0x1000000#64 := by
    simp only [t, SymState.toState_getMem, scSymInc.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ↓reduceIte, hmem5]
  refine ⟨t, Steps.of_eq (hstQ.trans hstI) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    hregs5.trans hregsT (fun _ h => by simp at h) (fun _ h => h), ?_, ?_⟩
  · simp only [t, SymState.toState_pc, scSymInc.res, E.eval]; decide
  · simp [t, scSymInc.res, RegFile.get, E.eval]
  · simp [t, scSymInc.res, RegFile.get, E.eval, ADDR_HBUF]
  · simp [t, scSymInc.res, RegFile.get, E.eval]
  · simp [t, scSymInc.res, RegFile.get, E.eval, ADDR_HOUT]
  · simp only [t, SymState.toState_getReg, scSymInc.res, RegFile.get, E.eval, BinOp.eval, hs5_27]
    exact bv_ofNat_add_neg1 (by omega)
  · intro a ha
    rw [hmemT a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng
      have := ha (0x1000, 0x1040) List.mem_cons_self
      simp only at this ⊢; omega), hmem5]
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h0 := hbuf 0 (by decide)
      rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide] at h0 ⊢
      rw [hw0, h0, hwWord_succ_zero _ _ _ _ _ hc]
    · rw [hmemT _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        subst hrng
        rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (by omega)]
        right; simp only; omega), hmem5, hbuf j hj, hwWord_succ_ne _ _ _ _ _ _ (by omega)]

/-- Registers clobbered by the scan loop (`0x1d94..0x1dd8`). -/
def scanClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x27, .x28, .x29, .x30, .x31]

/-- Scratch memory written by the scan loop: `HBUF[0..64)`, `HOUT[0..32)` and the digits. -/
def scanMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318)]

theorem htSafe_scan : HtSafe scanMem := by unfold HtSafe scanMem; decide

/-- Tail of the scan after the answer `ans` for counter `c`, with `k` further trials allowed. -/
def scanStep (l tree leaf : Nat) (curRoot : Node) (k c : Nat) (ans : BitVec 256) :
    OracleComp HashSpec (Option (Nat × WotsDigits)) :=
  match decodeWots l ans with
  | some v => pure (some (c, v))
  | none => searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) k (c + 1)

theorem searchLoop_succ_eq (l tree leaf : Nat) (curRoot : Node) (k c : Nat) :
    searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) (k + 1) c =
      hQuery (wireHWots l tree leaf c curRoot) >>= scanStep l tree leaf curRoot k c := by
  rw [searchLoop]; congr 1; funext ans; unfold scanStep; cases decodeWots l ans <;> rfl

theorem scanStep_some {l tree leaf : Nat} {curRoot : Node} {k c : Nat} {ans : BitVec 256}
    {v : WotsDigits} (h : decodeWots l ans = some v) :
    scanStep l tree leaf curRoot k c ans = pure (some (c, v)) := by
  unfold scanStep; rw [h]

theorem scanStep_none {l tree leaf : Nat} {curRoot : Node} {k c : Nat} {ans : BitVec 256}
    (h : decodeWots l ans = none) :
    scanStep l tree leaf curRoot k c ans =
      searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) k (c + 1) := by
  unfold scanStep; rw [h]

/-- Postcondition of the scan loop: back at `0x14a8`; `a0` and the digits reflect the result. -/
def ScanPostC (clob : List Reg) (l : Nat) (s : MachineState) (ks kc : Nat) (t : MachineState)
    (res : Option (Nat × WotsDigits)) (cost : ExecCost) : Prop :=
  t.pc = 0x14a8#64 ∧ RegsPreserved clob s t ∧ MemEqOutside scanMem s t ∧
  cost.steps ≤ ks ∧ cost.cycles ≤ kc ∧
  match res with
  | none => t.getReg .x10 = 0#64
  | some (_, v) => t.getReg .x10 = 1#64 ∧ wotsValid l v ∧
      ∀ i : Fin 23, i.val < htL l →
        (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val

/-- Scan-loop postcondition (frame `scanClob`). -/
abbrev ScanPostG (l : Nat) (s : MachineState) (ks kc : Nat) :=
  ScanPostC scanClob l s ks kc

/-- Scan postcondition with `k` remaining extra trials: `≤ 191 + 203 k` steps, `≤ 329 + 470 k` cycles. -/
abbrev ScanPost (l : Nat) (s : MachineState) (k : Nat) :=
  ScanPostG l s (191 + 203 * k) (329 + 470 * k)

/-- Exit of the scan when `decode_wots` succeeded (`bne` taken, `jalr` back). -/
theorem scan_found (l : Nat) (s s4 : MachineState) (k kT cT c : Nat) (v : WotsDigits)
    (hkT : kT ≤ 189) (hcT : cT ≤ 327) (hstT : Steps verifyImage s kT cT s4)
    (hregsT : RegsPreserved scanTrialClob s s4) (hmemT : MemEqOutside decodeWotsMem s s4)
    (hs8 : s.getReg .x8 = 0x14a8#64) (hpc4 : s4.pc = 0x1dd8#64) (hx10 : s4.getReg .x10 = 1#64)
    (hval : wotsValid l v)
    (hdig : ∀ i : Fin 23, i.val < htL l →
      (s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val) :
    SimRun verifyImage s (pure (some (c, v))) (191 + 203 * k) (ScanPost l s k) := by
  have hs4_8 : s4.getReg .x8 = 0x14a8#64 := by rw [hregsT .x8 (by decide), hs8]
  refine (SimRun.of_steps_val (some (c, v)) (hstT.trans (scan_ret_steps s4 hpc4 hs4_8))).conseq
    (by omega) ?_
  rintro t res cost ⟨rfl, rfl, rfl⟩ _
  exact ⟨rfl, hregsT.trans (setPC_regsPreserved [] _ _) (by decide) (by simp),
    (memEqOutside_mono hmemT (by decide)).trans (setPC_memEqOutside _ _ _),
    by dsimp only; omega, by dsimp only; omega, hx10, hval, hdig⟩

/-- The scan loop from `0x1d94` simulates `scanStep` (the rest of the first-success search). -/
theorem scanLoop_simRun (l tree leaf : Nat) (curRoot : Node) (hl : l < D_LAYERS) :
    ∀ (k c : Nat) (ans : BitVec 256) (s : MachineState),
      c + k < 2 ^ 24 →
      s.pc = 0x1d94#64 →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = 0x14a8#64 →
      s.getReg .x27 = BitVec.ofNat 64 k →
      HtParamsTableAt s →
      HbufHW l tree leaf c curRoot s →
      s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
      s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
      SimRun verifyImage s (scanStep l tree leaf curRoot k c ans) (191 + 203 * k)
        (ScanPost l s k) := by
  intro k
  induction k with
  | zero =>
    intro c ans s hck hpc hs3 hs8 hs27 hpar hbuf hm0 hm1
    obtain ⟨kT, cT, s4, hkT, hcT, hstT, hregsT, hmemT, hres⟩ :=
      scanTrial_steps l hl ans s hpc hs3 hpar hm0 hm1
    cases hdw : decodeWots l ans with
    | some v =>
      rw [hdw] at hres
      obtain ⟨hpc4, hx10, hdig⟩ := hres
      rw [scanStep_some hdw]
      exact scan_found l s s4 0 kT cT c v hkT hcT hstT hregsT hmemT hs8 hpc4 hx10
        ((decodeWots_some_iff l ans v).mp hdw).2 hdig
    | none =>
      rw [hdw] at hres
      obtain ⟨hpc4, hx10⟩ := hres
      rw [scanStep_none hdw, searchLoop]
      -- beq s11, zero, done (taken)
      have hstQ : Steps verifyImage s4 1 1 _ :=
        symRun_reloc scSymBeq scIndepBeq (codeAt_scan_blk 5 1 0x1da0#64 (by decide) (by decide))
          s4 hpc4 trivial
      set s5 := scSymBeq.res.st.toState s4 (scSymBeq.res.pc.eval s4 + (0x1da0#64 - 0x1000#64))
        with hs5_def
      have hregs5 : RegsPreserved [] s4 s5 := SymState.regsPreserved scPresBeq s4 _
      have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil scMemNilBeq s4 _
      have hs4_27 : s4.getReg .x27 = 0#64 := by rw [hregsT .x27 (by decide), hs27]
      have hpc5 : s5.pc = 0x1dd8#64 := by
        simp only [s5, SymState.toState_pc, scSymBeq.res, E.eval, CmpOp.eval, hs4_27]; decide
      have hs5_8 : s5.getReg .x8 = 0x14a8#64 := by
        rw [hregs5 .x8 (by simp), hregsT .x8 (by decide), hs8]
      refine (SimRun.of_steps_val (none : Option (Nat × WotsDigits))
        ((hstT.trans hstQ).trans (scan_ret_steps s5 hpc5 hs5_8))).conseq (by omega) ?_
      rintro t res cost ⟨rfl, rfl, rfl⟩ _
      refine ⟨rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · exact (hregsT.trans hregs5 (fun _ h => h) (by simp)).trans (setPC_regsPreserved [] _ _)
          (by decide) (by simp)
      · exact ((memEqOutside_mono hmemT (by decide)).trans (fun a _ => hmem5 a)).trans
          (setPC_memEqOutside _ _ _)
      · show (s5.setPC 0x14a8#64).getReg .x10 = 0#64
        rw [MachineState.getReg_setPC, hregs5 .x10 (by simp)]; exact hx10
  | succ k' ih =>
    intro c ans s hck hpc hs3 hs8 hs27 hpar hbuf hm0 hm1
    obtain ⟨kT, cT, s4, hkT, hcT, hstT, hregsT, hmemT, hres⟩ :=
      scanTrial_steps l hl ans s hpc hs3 hpar hm0 hm1
    cases hdw : decodeWots l ans with
    | some v =>
      rw [hdw] at hres
      obtain ⟨hpc4, hx10, hdig⟩ := hres
      rw [scanStep_some hdw]
      exact scan_found l s s4 (k' + 1) kT cT c v hkT hcT hstT hregsT hmemT hs8 hpc4 hx10
        ((decodeWots_some_iff l ans v).mp hdw).2 hdig
    | none =>
      rw [hdw] at hres
      obtain ⟨hpc4, hx10⟩ := hres
      rw [scanStep_none hdw, searchLoop_succ_eq]
      have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 (k' + 1) := by
        rw [hregsT .x27 (by decide), hs27]
      have hbuf4 : HbufHW l tree leaf c curRoot s4 :=
        hbuf.of_memEqOutside hmemT (by unfold decodeWotsMem; decide)
      obtain ⟨s6, hst6, hpc6, hs6_5, hs6_10, hs6_11, hs6_12, hs6_27, hregs6, hmem6, hbuf6⟩ :=
        scanInc_facts l tree leaf c k' curRoot s4 hpc4 hs4_27 (by omega) (by omega) hbuf4
      have hfE : fetch verifyImage s6 = some (.base .ECALL) := by
        rw [scan_fetch_eq 17 _ rfl s6 (by rw [hpc6]; decide), decode_ecall]
      have hv6 : hashArgumentsValid s6 = true :=
        hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT 1 hs6_10 hs6_11 hs6_12 le_rfl (by decide)
          (by decide) (by decide) (by decide)
      have hq6 : hashInput s6 = wireHWots l tree leaf (c + 1) curRoot :=
        hashInput_of_hbufHW s6 hs6_10 hs6_11 hbuf6
      have hPre : Steps verifyImage s (kT + 12) (cT + 12) s6 := hstT.trans hst6
      have hr46 : RegsPreserved scanClob s s6 :=
        hregsT.trans hregs6 (by decide) (by decide)
      have hm46 : MemEqOutside scanMem s s6 :=
        (memEqOutside_mono hmemT (by decide)).trans (memEqOutside_mono hmem6 (by decide))
      have hpar6 : HtParamsTableAt s6 :=
        htParams_of_memEqOutside hpar hm46 (by unfold scanMem; decide)
      have hs6_3 : s6.getReg .x3 = BitVec.ofNat 64 l := by rw [hr46 .x3 (by decide), hs3]
      have hs6_8 : s6.getReg .x8 = 0x14a8#64 := by rw [hr46 .x8 (by decide), hs8]
      refine (SimRun.steps_then hPre (SimRun.bind (SimRun.of_hash hfE hs6_5 hv6 hq6)
        (m₂ := 1 + (191 + 203 * k'))
        (P₂ := fun _ _ _ => ScanPostG l s6 (1 + (191 + 203 * k')) (1 + (329 + 470 * k')))
        (fun sH ans' _ ⟨hsH, _⟩ _ => by
          subst hsH
          have hpcH : (writeHash s6 ans').pc = 0x1dd4#64 := by rw [writeHash_pc, hpc6]; decide
          have hmH : MemEqOutside [(0x1200, 0x1220)] s6 (writeHash s6 ans') :=
            writeHash_memEqOutside_hout s6 ans' hs6_12
          have hwW := writeHash_getMem_words s6 ans'
          rw [hs6_12] at hwW
          -- j 0x1d94
          have hstJ : Steps verifyImage (writeHash s6 ans') 1 1 _ :=
            symRun_reloc scSymJ scIndepJ (codeAt_scan_blk 18 1 0x1dd4#64 (by decide) (by decide))
              _ hpcH trivial
          set sJ := scSymJ.res.st.toState (writeHash s6 ans')
            (scSymJ.res.pc.eval (writeHash s6 ans') + (0x1dd4#64 - 0x1000#64)) with hsJ_def
          have hregsJ : RegsPreserved [] (writeHash s6 ans') sJ := SymState.regsPreserved scPresJ _ _
          have hmemJ : ∀ a, sJ.getMem a = (writeHash s6 ans').getMem a :=
            SymState.memEq_of_nil scMemNilJ _ _
          have hpcJ : sJ.pc = 0x1d94#64 := by
            simp only [sJ, SymState.toState_pc, scSymJ.res, E.eval]; decide
          have hrJ : RegsPreserved [] s6 sJ :=
            (writeHash_regsPreserved [] s6 ans').trans hregsJ (fun _ h => h) (fun _ h => h)
          have hmJ : MemEqOutside [(0x1200, 0x1220)] s6 sJ :=
            hmH.trans (fun a _ => hmemJ a)
          have hrec := ih (c + 1) ans' sJ (by omega) hpcJ
            (by rw [hrJ .x3 (by simp), hs6_3]) (by rw [hrJ .x8 (by simp), hs6_8])
            (by rw [hrJ .x27 (by simp), hs6_27])
            (htParams_of_memEqOutside hpar6 hmJ (by decide))
            (hbuf6.of_memEqOutside hmJ (by decide))
            (by rw [hmemJ]; exact hwW.1) (by rw [hmemJ]; exact hwW.2.1)
          refine (SimRun.steps_then hstJ hrec).conseq le_rfl ?_
          rintro t res cost ⟨c', ⟨hpcT, hregsT', hmemT', hstT', hcyT', hresT⟩, _, rfl⟩ _
          exact ⟨hpcT, hrJ.trans hregsT' (by simp) (fun _ h => h),
            (memEqOutside_mono hmJ (by decide)).trans hmemT',
            by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hresT⟩))).conseq
        (by omega) ?_
      rintro t res cost ⟨c', ⟨sH, ans', c1, c2, ⟨_, rfl⟩, _,
        ⟨hpcT, hregsT', hmemT', hstT', hcyT', hresT⟩, _, rfl⟩, _, rfl⟩ _
      refine ⟨hpcT, hr46.trans hregsT' (fun _ h => h) (fun _ h => h), hm46.trans hmemT', ?_, ?_, hresT⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- The whole scan routine from its entry `0x1d8c` (called with `ra = 0x14a8`) after the first
    `H_wots` query was answered (`ans` at `ADDR_HOUT`): simulates the remaining `scanStep … 3 c ans`. -/
theorem scan_simRun (l tree leaf : Nat) (curRoot : Node) (hl : l < D_LAYERS)
    (c : Nat) (ans : BitVec 256) (s : MachineState)
    (hc : c + 3 < 2 ^ 24) (hpc : s.pc = 0x1d8c#64)
    (hs1 : s.getReg .x1 = 0x14a8#64) (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hpar : HtParamsTableAt s) (hbuf : HbufHW l tree leaf c curRoot s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    SimRun verifyImage s (scanStep l tree leaf curRoot 3 c ans) 802
      (ScanPostC (.x8 :: scanClob) l s 802 1741) := by
  have hstP : Steps verifyImage s 2 2 _ :=
    symRun_reloc scSymPro scIndepPro (codeAt_scan_blk 0 2 0x1d8c#64 (by decide) (by decide))
      s hpc trivial
  set sP := scSymPro.res.st.toState s (scSymPro.res.pc.eval s + (0x1d8c#64 - 0x1000#64))
    with hsP_def
  have hregsP : RegsPreserved [.x8, .x27] s sP := SymState.regsPreserved scPresPro s _
  have hmemP : ∀ a, sP.getMem a = s.getMem a := SymState.memEq_of_nil scMemNilPro s _
  have hpcP : sP.pc = 0x1d94#64 := by
    simp only [sP, SymState.toState_pc, scSymPro.res, E.eval]; decide
  have hsP8 : sP.getReg .x8 = 0x14a8#64 := by
    simp [sP, scSymPro.res, RegFile.get, E.eval, hs1]
  have hsP27 : sP.getReg .x27 = BitVec.ofNat 64 3 := by
    simp [sP, scSymPro.res, RegFile.get, E.eval]
  have hrec := scanLoop_simRun l tree leaf curRoot hl 3 c ans sP (by omega) hpcP
    (by rw [hregsP .x3 (by decide), hs3]) hsP8 hsP27 (htParams_of_memEq hpar hmemP)
    (hbuf.of_memEq hmemP) (by rw [hmemP]; exact hm0) (by rw [hmemP]; exact hm1)
  refine (SimRun.steps_then hstP hrec).conseq (by omega) ?_
  rintro t res cost ⟨c', ⟨hpcT, hregsT, hmemT, hstT, hcyT, hresT⟩, _, rfl⟩ _
  exact ⟨hpcT, hregsP.trans hregsT (by decide) (by decide),
    (show MemEqOutside scanMem s sP from fun a _ => hmemP a).trans hmemT,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hresT⟩

-- SCAN_PLACEHOLDER

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
