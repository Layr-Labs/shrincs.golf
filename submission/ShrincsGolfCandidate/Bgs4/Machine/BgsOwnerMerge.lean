import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

/-!
# `S = 2,899 B` `bgs_build_owner` merge sub-proof (`BgsOwnerMerge.lean`)

`bboMergeEdge_spec` (`idx 104..213 → 104`): one `bbo_climb` merge iteration at height `h` (depth `j = 5 - h`)
against `Scheme.bgsMergeEdgeM` (which takes the two children as reduced `Node`s): left edge guard on `left`
(from `TSTACK[h]`), right edge guard on `right` (from `a4..a6`), the `wireBgsNode` query, and
`hout_red(56 + [j ≠ 0])`, leaving `ownerRed h ans` in `a4..a6`. The sibling's intermediate guard node is saved at
`NARR[sigBase + j]` (`sigBase = s4 = narrEdge layer 0` in `sign`). Bounds: `steps ≤ 248 + 52·cap`,
`cycles ≤ 380 + 316·cap`, `blocks = calls = 2·cap + 1` (`cap = bgsCap j`; the edge caps `[3,4,5,6,7,7]` are
Wave D's).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

set_option maxRecDepth 4000

/-- Registers clobbered by `bboMergeEdge_spec` (preserves `sp, gp, tp, s0..s7`). -/
def bboMergeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x26, .x27, .x28, .x29,
   .x30, .x31]

/-- Non-`NARR` memory ranges touched by `bboMergeEdge_spec` at height `h`. -/
def bboMergeMem (sp1 : Word) (h : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1600 + 32 * h, 0x1600 + 32 * h + 24),
   (sp1.toNat - 48, sp1.toNat), (sp1.toNat + 56, sp1.toNat + 80)]

/-! ============================================================================
    `bboMergeEdge_spec` phases (`idx 104..213 → 107` ↔ `Scheme.bgsMergeEdgeM`)
    ============================================================================ -/

private def mergeSaveL (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 7 then
        if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
      else none
  | _, _ => none

private def mergeSaveR (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 7 then
        if tl / 2 ^ h = 2 * base then some (d ⟨j, hj⟩).val else none
      else none
  | _, _ => none

private def bboMergeS11 (h : Nat) (targetLeaf : Option Nat) : Word :=
  match targetLeaf with
  | none => 0xffffffffffffffff#64
  | some tl => BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1)

private theorem sib_eq_even_iff (x b : Nat) :
    (if x % 2 = 0 then x + 1 else x - 1) = 2 * b ↔ x = 2 * b + 1 := by
  split_ifs <;> omega

private theorem sib_eq_odd_iff (x b : Nat) :
    (if x % 2 = 0 then x + 1 else x - 1) = 2 * b + 1 ↔ x = 2 * b := by
  split_ifs <;> omega

private theorem div_pow_succ_eq_iff (tl h base : Nat) :
    tl / 2 ^ (h + 1) = base ↔ tl / 2 ^ h = 2 * base ∨ tl / 2 ^ h = 2 * base + 1 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

private theorem bgs_j_eq (h : Nat) : BGS_L - 1 - h = 5 - h := rfl

/-- Phase 3a: `idx 104..143` checks `s9` odd, spills `right` at `sp1 + 56..72`, sets `s10 = 5 - h`,
    `s11 = bboMergeS11 h targetLeaf`, loads `left` from `TSTACK[h]`, prepares left guard args,
    and calls `bgs_edge_guard` with `ra = idx 147`. -/
private theorem capOffset (j : Nat) :
    (BitVec.ofNat 64 j + 4096#64) + signExtend12 800#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, show (4096#64 : Word) + signExtend12 800#12 = ADDR_CCAP from rfl, BitVec.add_comm]

private theorem digitOffset (j : Nat) :
    (BitVec.ofNat 64 j + 4096#64) + signExtend12 768#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, show (4096#64 : Word) + signExtend12 768#12 = ADDR_DIGITS from rfl, BitVec.add_comm]

private theorem bboMergePreLeft_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hccap : CCapAt s)
    (htgt : match targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ (if (mergeSaveL h base targetLeaf cw).isSome then 40 else 35) ∧
      Steps signImage s k k t ∧
      t.pc = AutoLayout.SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131) ∧
      t.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧
      t.getReg .x27 = bboMergeS11 h targetLeaf ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
      t.getReg .x14 = nodeLo0 left ∧
      t.getReg .x15 = nodeLo1 left ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) ∧
      (match mergeSaveL h base targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap (5 - h) ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
      t.getMem (sp1 + 56#64) = nodeLo0 right ∧
      t.getMem (sp1 + 64#64) = nodeLo1 right ∧
      t.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s t ∧
      MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s t := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  -- 1. bboBlkClimbChk (107..109, 2 steps)
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk (bboSub 96 2 (by omega)) s hpc trivial
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 98) := by
    simp only [s1, SymState.toState_pc, bboSymClimbChk.res, E.eval, CmpOp.eval, BinOp.eval, hs9]
    rw [bv_and1_eq_mod2 (by omega), show (2 * base + 1) % 2 = 1 by omega]
    simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresClimbChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilClimbChk s _
  have hs1_2 : s1.getReg .x2 = sp1 := by rw [hr0 .x2 (by decide), hsp]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 h := by rw [hr0 .x24 (by decide), hs8]
  have hs1_14 : s1.getReg .x14 = nodeLo0 right := by rw [hr0 .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 right := by rw [hr0 .x15 (by decide), ha5]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by rw [hr0 .x16 (by decide), ha6]
  -- 2. bboBlkClimbHdr (109..116, 7 steps)
  have hobl1 : bboSymClimbHdr.res.obligs s1 := by
    simp only [Result.obligs, bboSymClimbHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymClimbHdr bboIndepClimbHdr (bboSub 98 7 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymClimbHdr.res.st.toState s1
    (bboSymClimbHdr.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 98) - 0x1000#64))
  have hr1 : RegsPreserved [.x5, .x26, .x27] s1 s2 := SymState.regsPreserved bboPresClimbHdr s1 _
  have hm1 : MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (sp1.toNat + 56, sp1.toNat + 80) (by simp)
    simp only [bboSymClimbHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hs1_2]; intro heq; rw [heq, bv_add_small_toNat (by omega)] at h1; omega)
  have hsp_ne : ∀ a b : Nat, a ≤ 72 → b ≤ 72 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ Addr.eval s1 ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ := by
    intro a b ha hb hne; dsimp only [Addr.eval, E.eval]; rw [hs1_2]; intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (by omega), bv_add_small_toNat (by omega)] at h1; omega
  have hsp_eq : ∀ a : Nat, sp1 + BitVec.ofNat 64 a = Addr.eval s1 ⟨some (.reg .x2), BitVec.ofNat 64 a⟩ :=
    fun a => by dsimp only [Addr.eval, E.eval]; rw [hs1_2]
  have hs2_sp56 : s2.getMem (sp1 + 56#64) = nodeLo0 right := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_neg (hsp_ne 56 72 (by omega) (by omega) (by omega)),
        if_neg (hsp_ne 56 64 (by omega) (by omega) (by omega)), if_pos (hsp_eq 56)]; exact hs1_14
  have hs2_sp64 : s2.getMem (sp1 + 64#64) = nodeLo1 right := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_neg (hsp_ne 64 72 (by omega) (by omega) (by omega)), if_pos (hsp_eq 64)]; exact hs1_15
  have hs2_sp72 : s2.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_pos (hsp_eq 72)]; exact hs1_16
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval, BinOp.eval, hs1_24]
    exact bv_ofNat_sub hh (by decide)
  have hs2_27 : s2.getReg .x27 = 0xffffffffffffffff#64 := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval]
  -- 3. Optional bboBlkClimbSt (116..118, 0 or 2 steps) → arrive at s3 (idx 118)
  have hS3 : ∃ k12 s3, k12 ≤ 11 ∧ Steps signImage s k12 k12 s3 ∧
      s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) ∧
      s3.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧
      s3.getReg .x27 = bboMergeS11 h targetLeaf ∧
      s3.getMem (sp1 + 56#64) = nodeLo0 right ∧
      s3.getMem (sp1 + 64#64) = nodeLo1 right ∧
      s3.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x26, .x27] s s3 ∧
      MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s s3 := by
    cases htl : targetLeaf with
    | none =>
      rw [htl] at htgt
      have hs1_19 : s1.getReg .x19 = 0xffffffffffffffff#64 := by rw [hr0 .x19 (by decide), htgt]
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19,
          show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]; decide
      exact ⟨9, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl, hpc2, hs2_26, hs2_27,
        hs2_sp56, hs2_sp64, hs2_sp72, hr0.trans hr1 (by decide) (by decide),
        fun a ha => (hm1 a ha).trans (hm0 a)⟩
    | some tl =>
      rw [htl] at htgt
      rcases htgt with ⟨htl_lt, hs3_reg, _, _⟩
      have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 tl := by rw [hr0 .x19 (by decide), hs3_reg]
      have hslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 105) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19, hslt0,
          Bool.false_eq_true, ↓reduceIte]; decide
      have hst2 := symRun_reloc bboSymClimbSt bboIndepClimbSt (bboSub 105 2 (by omega)) s2 hpc2 trivial
      set s3 := bboSymClimbSt.res.st.toState s2
        (bboSymClimbSt.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 105) - 0x1000#64))
      have hr2 : RegsPreserved [.x27] s2 s3 := SymState.regsPreserved bboPresClimbSt s2 _
      have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilClimbSt s2 _
      have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 tl := by rw [hr1 .x19 (by decide), hs1_19]
      have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hr1 .x24 (by decide), hs1_24]
      have hs3_27 : s3.getReg .x27 = bboMergeS11 h (some tl) := by
        simp only [s3, SymState.toState_getReg, bboSymClimbSt.res, RegFile.get, E.eval, BinOp.eval,
          hs2_19, hs2_24, bboMergeS11]
        rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : h < 64),
            bv_ofNat_shr (by omega), bv_xor1_eq_sib (by have := Nat.div_le_self tl (2 ^ h); omega)]
      exact ⟨11, s3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
        by simp only [s3, SymState.toState_pc, bboSymClimbSt.res, E.eval]; decide,
        by rw [hr2 .x26 (by decide), hs2_26], hs3_27,
        (hm2 _).trans hs2_sp56, (hm2 _).trans hs2_sp64, (hm2 _).trans hs2_sp72,
        (rpApp (rpApp hr0 hr1) hr2).mono (by decide),
        fun a ha => (hm2 a).trans ((hm1 a ha).trans (hm0 a))⟩
  obtain ⟨k12, s3, hk12_le, hst12, hs3_pc, hs3_26, hs3_27, hs3_sp56, hs3_sp64, hs3_sp72, hr_s_s3, hm_s_s3⟩ := hS3
  -- 4. bboBlkGlPreA (118..125, 7 steps): load left from TSTACK[h]
  have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 h := by rw [hr_s_s3 .x24 (by decide), hs8]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hobl3 : bboSymGlPreA.res.obligs s3 := by
    simp only [Result.obligs, bboSymGlPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs3_24, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst3 := symRun_reloc bboSymGlPreA bboIndepGlPreA (bboSub 107 6 (by omega)) s3 hs3_pc hobl3
  set s4 := bboSymGlPreA.res.st.toState s3
    (bboSymGlPreA.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) - 0x1000#64))
  have hpc4 : s4.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) := by
    simp only [s4, SymState.toState_pc, bboSymGlPreA.res, E.eval]; decide
  have hr3 : RegsPreserved [.x5, .x6, .x14, .x15, .x16] s3 s4 := SymState.regsPreserved bboPresGlPreA s3 _
  have hm3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilGlPreA s3 _
  have htsk_s3 : TStackSlot s3 h left := by
    have hkeep : ∀ off ≤ 16, s3.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) := fun off hoff =>
      hm_s_s3 _ (fun r hr => by
        simp at hr; subst hr; left
        rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega)
    exact ⟨(hkeep 0 (by omega)).trans htsk.1, (hkeep 8 (by omega)).trans htsk.2.1,
           (hkeep 16 (by omega)).trans htsk.2.2⟩
  have hs4_14 : s4.getReg .x14 = nodeLo0 left := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]; rw [bbo_tstack_0]; exact htsk_s3.1
  have hs4_15 : s4.getReg .x15 = nodeLo1 left := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]
    rw [bbo_tstack_8]; exact htsk_s3.2.1
  have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]
    rw [bbo_tstack_16]; exact htsk_s3.2.2
  -- 5. bboBlkGlPreB (125..137, 12 steps) + lbu a2, 0(t0) (idx 137, 1 step) + bboBlkGlChk (138..141, 3 steps)
  have hst4 := symRun_reloc bboSymGlPreB bboIndepGlPreB (bboSub 113 11 (by omega)) s4 hpc4 trivial
  set s5 := bboSymGlPreB.res.st.toState s4
    (bboSymGlPreB.res.pc.eval s4 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hpc5 : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 124) := by
    simp only [s5, SymState.toState_pc, bboSymGlPreB.res, E.eval]; decide
  have hr4 : RegsPreserved [.x5, .x7, .x10, .x11] s4 s5 := SymState.regsPreserved bboPresGlPreB s4 _
  have hm4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bboMemNilGlPreB s4 _
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 layer := by rw [hr3 .x8 (by decide), hr_s_s3 .x8 (by decide), hs0]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr3 .x9 (by decide), hr_s_s3 .x9 (by decide), hs1]
  have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr3 .x25 (by decide), hr_s_s3 .x25 (by decide), hs9]
  have hs4_26 : s4.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr3 .x26 (by decide), hs3_26]
  have hs5_5 : s5.getReg .x5 = BitVec.ofNat 64 (5 - h) + 4096#64 := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, BinOp.eval, hs4_26]
  have hs5_10 : s5.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, BinOp.eval, hs4_8, hs4_25, hs4_26]
    rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega]
    exact packHdr0_bgsGuard layer (2 * base) (5 - h) hl (by omega) (by omega)
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, hs4_9]
  have hv5 : accessValid (s5.getReg .x5 + signExtend12 800#12) 1 = true := by
    rw [hs5_5, capOffset (5 - h)]
    simpa only [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using
      accessValid_ccap_add (5 - h) (by omega)
  have hst5 := bboLbuAt 124 0x3202c603#32 .x12 .x5 800#12 rfl rfl s5 hpc5 hv5
  set s6 := (s5.setReg .x12 ((s5.getByte (s5.getReg .x5 + signExtend12 800#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125))
  have hr5 : RegsPreserved [.x12] s5 s6 :=
    (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm5 : ∀ a, s6.getMem a = s5.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5_5, capOffset]
    have hb : s5.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = BitVec.ofNat 8 (bgsCap (5 - h)) := by
      have hm_b : s5.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) := by
        have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (5 - h)).toNat < sp1.toNat + 56 := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
        unfold MachineState.getByte
        rw [hm4, hm3, hm_s_s3 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
      rw [hm_b]; exact hccap (5 - h) (by omega)
    rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_9 (5 - h); omega)
  have hst6 := symRun_reloc bboSymGlChk bboIndepGlChk (bboSub 125 3 (by omega)) s6 rfl trivial
  set s7 := bboSymGlChk.res.st.toState s6
    (bboSymGlChk.res.pc.eval s6 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
  have hr6 : RegsPreserved [.x7, .x13] s6 s7 := SymState.regsPreserved bboPresGlChk s6 _
  have hm6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil bboMemNilGlChk s6 _
  have hr_s3_s7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s3 s7 :=
    (rpApp (rpApp (rpApp hr3 hr4) hr5) hr6).mono (by decide)
  have hm_s3_s7 : ∀ a, s7.getMem a = s3.getMem a := fun a => (hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm3 a)))
  have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr5 .x25 (by decide), hr4 .x25 (by decide), hs4_25]
  have hs6_27 : s6.getReg .x27 = bboMergeS11 h targetLeaf := by
    rw [hr5 .x27 (by decide), hr4 .x27 (by decide), hr3 .x27 (by decide), hs3_27]
  have hs7_13 : s7.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s7, SymState.toState_getReg, bboSymGlChk.res, RegFile.get, E.eval]
  -- Helper for non-saving exit from s7 (pc = idx 146)
  have finishNoSave : s7.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 130) →
      mergeSaveL h base targetLeaf cw = none →
      ∃ k t, k ≤ (if (mergeSaveL h base targetLeaf cw).isSome then 40 else 35) ∧
        Steps signImage s k k t ∧ t.pc = AutoLayout.SG_PC_bgs_edge_guard ∧
        t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131) ∧
        t.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧ t.getReg .x27 = bboMergeS11 h targetLeaf ∧
        t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 ∧
        t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
        t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
        t.getReg .x14 = nodeLo0 left ∧ t.getReg .x15 = nodeLo1 left ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) ∧
        (match mergeSaveL h base targetLeaf cw with
          | none => t.getReg .x13 = 0xffffffffffffffff#64
          | some v => v ≤ bgsCap (5 - h) ∧ t.getReg .x13 = BitVec.ofNat 64 v ∧
              t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
        t.getMem (sp1 + 56#64) = nodeLo0 right ∧ t.getMem (sp1 + 64#64) = nodeLo1 right ∧
        t.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s t ∧
        MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s t := by
    intro hpc7 hnone
    have hstC := bboCallBegLeft s7 hpc7
    set t := (s7.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131))).setPC AutoLayout.SG_PC_bgs_edge_guard
    have hrC : RegsPreserved [.x1] s7 t :=
      (setReg_regsPreserved (by decide) s7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    rw [hnone]
    refine ⟨k12 + 22, t, by simp; omega,
      Steps.of_eq (((((hst12.trans hst3).trans hst4).trans hst5).trans hst6).trans hstC) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hrC .x26 (by decide), hr_s3_s7 .x26 (by decide), hs3_26],
      by rw [hrC .x27 (by decide), hr_s3_s7 .x27 (by decide), hs3_27],
      by rw [hrC .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hs5_10],
      by rw [hrC .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hs5_11],
      by rw [hrC .x12 (by decide), hr6 .x12 (by decide), hs6_12],
      by rw [hrC .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide), hs4_14],
      by rw [hrC .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide), hs4_15],
      by rw [hrC .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide), hr4 .x16 (by decide), hs4_16],
      by rw [hrC .x13 (by decide), hs7_13],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp56],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp64],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp72],
      (rpApp (rpApp hr_s_s3 hr_s3_s7) hrC).mono (by decide),
      fun a ha => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7 a, hm_s_s3 a ha]⟩
  cases targetLeaf with
  | none =>
    refine finishNoSave ?_ (by simp [mergeSaveL])
    simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
      hs6_25, hs6_27, bboMergeS11]
    rw [bv_ofNat_sub1_small (by omega) (by omega)]
    have hne : BitVec.ofNat 64 (2 * base + 1 - 1) ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    rw [if_pos (bne_true_of_ne hne)]; decide
  | some tl =>
    rcases htgt with ⟨htl_lt, _, hs4_reg, d, rfl, hdb, hdig⟩
    have hdv : (d ⟨5 - h, by omega⟩).val ≤ bgsCap (5 - h) := hdb ⟨5 - h, by omega⟩
    by_cases hmatch : tl / 2 ^ h = 2 * base + 1
    · have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base :=
        (sib_eq_even_iff _ _).mpr hmatch
      have hpc7 : s7.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 128) := by
        simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6_25, hs6_27, bboMergeS11]
        rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega, hsib]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      -- 6a. bboBlkGlSvPre (141..144, 3 steps) + lbu a3, 0(t0) (148, 1 step) + bboBlkGlSvPost (149, 1 step) + call (150, 1 step)
      have hst7 := symRun_reloc bboSymGlSvPre bboIndepGlSvPre (bboSub 128 0 (by omega)) s7 hpc7 trivial
      set s8 := bboSymGlSvPre.res.st.toState s7
        (bboSymGlSvPre.res.pc.eval s7 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 128) - 0x1000#64))
      have hpc8 : s8.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 128) := by
        simp only [s8, SymState.toState_pc, bboSymGlSvPre.res, E.eval]; decide
      have hr7 : RegsPreserved [.x5] s7 s8 := SymState.regsPreserved bboPresGlSvPre s7 _
      have hm7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil bboMemNilGlSvPre s7 _
      have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr_s3_s7 .x26 (by decide), hs3_26]
      have hs8_5 : s8.getReg .x5 = BitVec.ofNat 64 (5 - h) + 4096#64 := by
        simp only [s8, SymState.toState_getReg, bboSymGlSvPre.res, RegFile.get, E.eval, BinOp.eval, hs7_26]
        rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hs5_5]
      have hv8 : accessValid (s8.getReg .x5 + signExtend12 768#12) 1 = true := by
        rw [hs8_5, digitOffset (5 - h)]
        simpa only [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using
          accessValid_digits_add (5 - h) (by omega)
      have hst8 := bboLbuAt 128 0x3002c683#32 .x13 .x5 768#12 rfl rfl s8 hpc8 hv8
      set s9 := (s8.setReg .x13 ((s8.getByte (s8.getReg .x5 + signExtend12 768#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 129))
      have hr8 : RegsPreserved [.x13] s8 s9 :=
        (setReg_regsPreserved (by decide) s8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm8 : ∀ a, s9.getMem a = s8.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs9_13 : s9.getReg .x13 = BitVec.ofNat 64 (d ⟨5 - h, by omega⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs8_5, digitOffset]
        have hb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
            BitVec.ofNat 8 (d ⟨5 - h, by omega⟩).val := by
          have hm_b : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
              s.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) := by
            have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)).toNat < sp1.toNat + 56 := by
              rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
            unfold MachineState.getByte
            rw [hm7, hm_s3_s7, hm_s_s3 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
          rw [hm_b]; exact hdig (5 - h) (by omega)
        rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_9 (5 - h); omega)
      have hst9 := symRun_reloc bboSymGlSvPost bboIndepGlSvPost (bboSub 129 1 (by omega)) s9 rfl trivial
      set s10 := bboSymGlSvPost.res.st.toState s9
        (bboSymGlSvPost.res.pc.eval s9 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 129) - 0x1000#64))
      have hpc10 : s10.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 130) := by
        simp only [s10, SymState.toState_pc, bboSymGlSvPost.res, E.eval]; decide
      have hr9 : RegsPreserved [.x17] s9 s10 := SymState.regsPreserved bboPresGlSvPost s9 _
      have hm9 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil bboMemNilGlSvPost s9 _
      have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 sigBase := by
        rw [hr8 .x20 (by decide), hr7 .x20 (by decide), hr_s3_s7 .x20 (by decide), hr_s_s3 .x20 (by decide), hs4_reg]
      have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
        rw [hr8 .x26 (by decide), hr7 .x26 (by decide), hs7_26]
      have hs10_17 : s10.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) := by
        simp only [s10, SymState.toState_getReg, bboSymGlSvPost.res, RegFile.get, E.eval, BinOp.eval,
          hs9_20, hs9_26, bv_ofNat_add]
      have hstC := bboCallBegLeft s10 hpc10
      set t := (s10.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131))).setPC AutoLayout.SG_PC_bgs_edge_guard
      have hrC : RegsPreserved [.x1] s10 t :=
        (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr7t : RegsPreserved [.x1, .x5, .x13, .x17] s7 t :=
        (rpApp (rpApp (rpApp hr7 hr8) hr9) hrC).mono (by decide)
      have hm7t : ∀ a, t.getMem a = s7.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm9 a, hm8 a, hm7 a]
      have hms_eq : mergeSaveL h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
        simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte]
      rw [hms_eq]
      refine ⟨k12 + 24, t, by simp; omega,
        Steps.of_eq ((((((((hst12.trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8).trans hst9).trans hstC)
          rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr7t .x26 (by decide), hs7_26],
        by rw [hr7t .x27 (by decide), hr_s3_s7 .x27 (by decide), hs3_27],
        by rw [hr7t .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hs5_10],
        by rw [hr7t .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hs5_11],
        by rw [hr7t .x12 (by decide), hr6 .x12 (by decide), hs6_12],
        by rw [hr7t .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide), hs4_14],
        by rw [hr7t .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide), hs4_15],
        by rw [hr7t .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide), hr4 .x16 (by decide), hs4_16],
        ⟨hdv,
         by rw [hrC .x13 (by decide), hr9 .x13 (by decide), hs9_13],
         by rw [hrC .x17 (by decide), hs10_17]⟩,
        by rw [hm7t, hm_s3_s7, hs3_sp56], by rw [hm7t, hm_s3_s7, hs3_sp64], by rw [hm7t, hm_s3_s7, hs3_sp72],
        (rpApp (rpApp hr_s_s3 hr_s3_s7) hr7t).mono (by decide),
        fun a ha => by rw [hm7t a, hm_s3_s7 a, hm_s_s3 a ha]⟩
    · refine finishNoSave ?_ (by simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte])
      simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
        hs6_25, hs6_27, bboMergeS11]
      rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega]
      have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base :=
        fun h => hmatch ((sib_eq_even_iff _ _).mp h)
      have hne : BitVec.ofNat 64 (2 * base) ≠
          BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) := by
        intro heq; apply hne_nat
        have := (bv_ofNat_eq_iff_small (by omega) (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega)).mp heq
        exact this.symm
      rw [if_pos (bne_true_of_ne hne)]; decide

/-- Phase 3b: `idx 144..173` stores `gL` to `TSTACK[h]`, reloads `right` from `sp1 + 56..72`,
    prepares right guard args, and calls `bgs_edge_guard` with `ra = idx 177`. -/
private theorem bboMergeMidRight_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (gL right : Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (5 - h))
    (hs11 : s.getReg .x27 = bboMergeS11 h targetLeaf)
    (ha4 : s.getReg .x14 = nodeLo0 gL)
    (ha5 : s.getReg .x15 = nodeLo1 gL)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL))
    (hsp56 : s.getMem (sp1 + 56#64) = nodeLo0 right)
    (hsp64 : s.getMem (sp1 + 64#64) = nodeLo1 right)
    (hsp72 : s.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right))
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => True
      | some tl => tl < 64 ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) ∧
      Steps signImage s k k t ∧
      t.pc = AutoLayout.SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
      t.getReg .x14 = nodeLo0 right ∧
      t.getReg .x15 = nodeLo1 right ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) ∧
      (match mergeSaveR h base targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap (5 - h) ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
      TStackSlot t h gL ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkGrStore (147..154, 7 steps): store gL to TSTACK[h]
  have hobl0 : bboSymGrStore.res.obligs s := by
    simp only [Result.obligs, bboSymGrStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst0 := symRun_reloc bboSymGrStore bboIndepGrStore (bboSub 131 6 (by omega)) s hpc hobl0
  set s1 := bboSymGrStore.res.st.toState s
    (bboSymGrStore.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 137) := by
    simp only [s1, SymState.toState_pc, bboSymGrStore.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved bboPresGrStore s _
  have hm0 : MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp)
    simp only [bboSymGrStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs8, hsh5]
       intro heq; rw [heq] at h1
       rw [bv_add_small_toNat (by simp; omega)] at h1; simp at h1; omega)
  have htsk_s1 : TStackSlot s1 h gL := by
    have hne : ∀ a b : Nat, a ≤ 16 → b ≤ 16 → a ≠ b →
        ADDR_TSTACK + BitVec.ofNat 64 (32 * h + a) ≠
        ADDR_TSTACK + BitVec.ofNat 64 (32 * h) + BitVec.ofNat 64 b := by
      intro a b ha hb hab heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.add_assoc, bv_ofNat_add, bv_add_small_toNat (by simp [ADDR_TSTACK]; omega),
          bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)] at h1; omega
    have n0_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
      have := hne 0 16 (by omega) (by omega) (by omega)
      rwa [Nat.add_zero, BitVec.add_assoc, bv_ofNat_add] at this
    have n0_8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
      have := hne 0 8 (by omega) (by omega) (by omega)
      rwa [Nat.add_zero, BitVec.add_assoc, bv_ofNat_add] at this
    have n8_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
      have := hne 8 16 (by omega) (by omega) (by omega)
      rwa [BitVec.add_assoc, bv_ofNat_add] at this
    refine ⟨?_, ?_, ?_⟩
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_0, bbo_tstack_8, bbo_tstack_16, n0_16, n0_8, ↓reduceIte, ha4]
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_8, bbo_tstack_16, n8_16, ↓reduceIte, ha5]
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_16, ↓reduceIte, ha6]
  -- 2. bboBlkGrLoad (154..157, 3 steps): reload right from sp1 + 56, 64, 72
  have hs1_2 : s1.getReg .x2 = sp1 := by rw [hr0 .x2 (by decide), hsp]
  have hobl1 : bboSymGrLoad.res.obligs s1 := by
    simp only [Result.obligs, bboSymGrLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymGrLoad bboIndepGrLoad (bboSub 137 3 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymGrLoad.res.st.toState s1
    (bboSymGrLoad.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 140) := by
    simp only [s2, SymState.toState_pc, bboSymGrLoad.res, E.eval]; decide
  have hr1 : RegsPreserved [.x14, .x15, .x16] s1 s2 := SymState.regsPreserved bboPresGrLoad s1 _
  have hm1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilGrLoad s1 _
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  have hs1_sp : ∀ off ≤ 72, s1.getMem (sp1 + BitVec.ofNat 64 off) = s.getMem (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hm0 _ (fun r hr => by simp at hr; subst hr; right; rw [bv_add_small_toNat (by omega)]; omega)
  have hs2_14 : s2.getReg .x14 = nodeLo0 right := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 56 (by omega)).trans hsp56
  have hs2_15 : s2.getReg .x15 = nodeLo1 right := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 64 (by omega)).trans hsp64
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 72 (by omega)).trans hsp72
  -- 3. bboBlkGrPreB (157..168, 11 steps) + lbu 172 + bboBlkGrChk (169..171, 2 steps)
  have hst2 := symRun_reloc bboSymGrPreB bboIndepGrPreB (bboSub 140 10 (by omega)) s2 hpc2 trivial
  set s3 := bboSymGrPreB.res.st.toState s2
    (bboSymGrPreB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 140) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 150) := by
    simp only [s3, SymState.toState_pc, bboSymGrPreB.res, E.eval]; decide
  have hr2 : RegsPreserved [.x5, .x7, .x10, .x11] s2 s3 := SymState.regsPreserved bboPresGrPreB s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilGrPreB s2 _
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 layer := by rw [hr1 .x8 (by decide), hr0 .x8 (by decide), hs0]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), hs1]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr1 .x25 (by decide), hr0 .x25 (by decide), hs9]
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr1 .x26 (by decide), hr0 .x26 (by decide), hs10]
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (5 - h) + 4096#64 := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, BinOp.eval, hs2_26]
  have hs3_10 : s3.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, BinOp.eval, hs2_8, hs2_25, hs2_26]
    exact packHdr0_bgsGuard layer (2 * base + 1) (5 - h) hl (by omega) (by omega)
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, hs2_9]
  have hv3 : accessValid (s3.getReg .x5 + signExtend12 800#12) 1 = true := by
    rw [hs3_5, capOffset (5 - h)]
    simpa only [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using
      accessValid_ccap_add (5 - h) (by omega)
  have hst3 := bboLbuAt 150 0x3202c603#32 .x12 .x5 800#12 rfl rfl s3 hpc3 hv3
  set s4 := (s3.setReg .x12 ((s3.getByte (s3.getReg .x5 + signExtend12 800#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))
  have hr3 : RegsPreserved [.x12] s3 s4 :=
    (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm3 : ∀ a, s4.getMem a = s3.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3_5, capOffset]
    have hb : s3.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = BitVec.ofNat 8 (bgsCap (5 - h)) := by
      have hm_b : s3.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) := by
        have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (5 - h)).toNat < 0x1600 + 32 * h := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
        unfold MachineState.getByte
        rw [hm2, hm1, hm0 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
      rw [hm_b]; exact hccap (5 - h) (by omega)
    rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_9 (5 - h); omega)
  have hst4 := symRun_reloc bboSymGrChk bboIndepGrChk (bboSub 151 2 (by omega)) s4 rfl trivial
  set s5 := bboSymGrChk.res.st.toState s4
    (bboSymGrChk.res.pc.eval s4 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) - 0x1000#64))
  have hr4 : RegsPreserved [.x13] s4 s5 := SymState.regsPreserved bboPresGrChk s4 _
  have hm4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bboMemNilGrChk s4 _
  have hr_s_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s s5 :=
    (rpApp (rpApp (rpApp (rpApp hr0 hr1) hr2) hr3) hr4).mono (by decide)
  have hm_s1_s5 : ∀ a, s5.getMem a = s1.getMem a := fun a => (hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))
  have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr3 .x25 (by decide), hr2 .x25 (by decide), hs2_25]
  have hs4_27 : s4.getReg .x27 = bboMergeS11 h targetLeaf := by
    rw [hr3 .x27 (by decide), hr2 .x27 (by decide), hr1 .x27 (by decide), hr0 .x27 (by decide), hs11]
  have hs5_13 : s5.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s5, SymState.toState_getReg, bboSymGrChk.res, RegFile.get, E.eval]
  have finishNoSave : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 155) →
      mergeSaveR h base targetLeaf cw = none →
      ∃ k t, k ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) ∧
        Steps signImage s k k t ∧ t.pc = AutoLayout.SG_PC_bgs_edge_guard ∧
        t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) ∧
        t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 ∧
        t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
        t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
        t.getReg .x14 = nodeLo0 right ∧ t.getReg .x15 = nodeLo1 right ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) ∧
        (match mergeSaveR h base targetLeaf cw with
          | none => t.getReg .x13 = 0xffffffffffffffff#64
          | some v => v ≤ bgsCap (5 - h) ∧ t.getReg .x13 = BitVec.ofNat 64 v ∧
              t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
        TStackSlot t h gL ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
        MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
    intro hpc5 hnone
    have hstC := bboCallBegRight s5 hpc5
    set t := (s5.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156))).setPC AutoLayout.SG_PC_bgs_edge_guard
    have hrC : RegsPreserved [.x1] s5 t :=
      (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    rw [hnone]
    refine ⟨23, t, by simp,
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstC) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hrC .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hs3_10],
      by rw [hrC .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hs3_11],
      by rw [hrC .x12 (by decide), hr4 .x12 (by decide), hs4_12],
      by rw [hrC .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hs2_14],
      by rw [hrC .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hs2_15],
      by rw [hrC .x16 (by decide), hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hs2_16],
      by rw [hrC .x13 (by decide), hs5_13],
      ⟨by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.1],
       by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.2.1],
       by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.2.2]⟩,
      hr_s_s5.trans hrC (by decide) (by decide),
      fun a ha => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5 a, hm0 a ha]⟩
  cases targetLeaf with
  | none =>
    refine finishNoSave ?_ (by simp [mergeSaveR])
    simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11]
    have hne : BitVec.ofNat 64 (2 * base + 1) ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    rw [if_pos (bne_true_of_ne hne)]; decide
  | some tl =>
    rcases htgt with ⟨htl_lt, hs4_reg, d, rfl, hdb, hdig⟩
    have hdv : (d ⟨5 - h, by omega⟩).val ≤ bgsCap (5 - h) := hdb ⟨5 - h, by omega⟩
    by_cases hmatch : tl / 2 ^ h = 2 * base
    · have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base + 1 :=
        (sib_eq_odd_iff _ _).mpr hmatch
      have hpc5 : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153) := by
        simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11, hsib,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hst5 := symRun_reloc bboSymGrSvPre bboIndepGrSvPre (bboSub 153 0 (by omega)) s5 hpc5 trivial
      set s6 := bboSymGrSvPre.res.st.toState s5
        (bboSymGrSvPre.res.pc.eval s5 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153) - 0x1000#64))
      have hpc6 : s6.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153) := by
        simp only [s6, SymState.toState_pc, bboSymGrSvPre.res, E.eval]; decide
      have hr5 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved bboPresGrSvPre s5 _
      have hm5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bboMemNilGrSvPre s5 _
      have hs5_26 : s5.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr_s_s5 .x26 (by decide), hs10]
      have hs6_5 : s6.getReg .x5 = BitVec.ofNat 64 (5 - h) + 4096#64 := by
        simp only [s6, SymState.toState_getReg, bboSymGrSvPre.res, RegFile.get, E.eval, BinOp.eval, hs5_26]
        rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hs3_5]
      have hv6 : accessValid (s6.getReg .x5 + signExtend12 768#12) 1 = true := by
        rw [hs6_5, digitOffset (5 - h)]
        simpa only [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] using
          accessValid_digits_add (5 - h) (by omega)
      have hst6 := bboLbuAt 153 0x3002c683#32 .x13 .x5 768#12 rfl rfl s6 hpc6 hv6
      set s7 := (s6.setReg .x13 ((s6.getByte (s6.getReg .x5 + signExtend12 768#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154))
      have hr6 : RegsPreserved [.x13] s6 s7 :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm6 : ∀ a, s7.getMem a = s6.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 (d ⟨5 - h, by omega⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs6_5, digitOffset]
        have hb : s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
            BitVec.ofNat 8 (d ⟨5 - h, by omega⟩).val := by
          have hm_b : s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
              s.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) := by
            have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)).toNat < 0x1600 + 32 * h := by
              rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
            unfold MachineState.getByte
            rw [hm5, hm_s1_s5, hm0 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
          rw [hm_b]; exact hdig (5 - h) (by omega)
        rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_9 (5 - h); omega)
      have hst7 := symRun_reloc bboSymGrSvPost bboIndepGrSvPost (bboSub 154 1 (by omega)) s7 rfl trivial
      set s8 := bboSymGrSvPost.res.st.toState s7
        (bboSymGrSvPost.res.pc.eval s7 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154) - 0x1000#64))
      have hpc8 : s8.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 155) := by
        simp only [s8, SymState.toState_pc, bboSymGrSvPost.res, E.eval]; decide
      have hr7 : RegsPreserved [.x17] s7 s8 := SymState.regsPreserved bboPresGrSvPost s7 _
      have hm7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil bboMemNilGrSvPost s7 _
      have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 sigBase := by
        rw [hr6 .x20 (by decide), hr5 .x20 (by decide), hr_s_s5 .x20 (by decide), hs4_reg]
      have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
        rw [hr6 .x26 (by decide), hr5 .x26 (by decide), hs5_26]
      have hs8_17 : s8.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) := by
        simp only [s8, SymState.toState_getReg, bboSymGrSvPost.res, RegFile.get, E.eval, BinOp.eval,
          hs7_20, hs7_26, bv_ofNat_add]
      have hstC := bboCallBegRight s8 hpc8
      set t := (s8.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156))).setPC AutoLayout.SG_PC_bgs_edge_guard
      have hrC : RegsPreserved [.x1] s8 t :=
        (setReg_regsPreserved (by decide) s8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr5t : RegsPreserved [.x1, .x5, .x13, .x17] s5 t :=
        (rpApp (rpApp (rpApp hr5 hr6) hr7) hrC).mono (by decide)
      have hm5t : ∀ a, t.getMem a = s5.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm7 a, hm6 a, hm5 a]
      have hms_eq : mergeSaveR h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
        simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte]
      rw [hms_eq]
      refine ⟨25, t, by simp,
        Steps.of_eq ((((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstC)
          rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr5t .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hs3_10],
        by rw [hr5t .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hs3_11],
        by rw [hr5t .x12 (by decide), hr4 .x12 (by decide), hs4_12],
        by rw [hr5t .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hs2_14],
        by rw [hr5t .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hs2_15],
        by rw [hr5t .x16 (by decide), hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hs2_16],
        ⟨hdv,
         by rw [hrC .x13 (by decide), hr7 .x13 (by decide), hs7_13],
         by rw [hrC .x17 (by decide), hs8_17]⟩,
        ⟨by rw [hm5t, hm_s1_s5, htsk_s1.1], by rw [hm5t, hm_s1_s5, htsk_s1.2.1], by rw [hm5t, hm_s1_s5, htsk_s1.2.2]⟩,
        hr_s_s5.trans hr5t (by decide) (by decide),
        fun a ha => by rw [hm5t a, hm_s1_s5 a, hm0 a ha]⟩
    · refine finishNoSave ?_ (by simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte])
      simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11]
      have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base + 1 :=
        fun h => hmatch ((sib_eq_odd_iff _ _).mp h)
      have hne : BitVec.ofNat 64 (2 * base + 1) ≠
          BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) := by
        intro heq; apply hne_nat
        have := (bv_ofNat_eq_iff_small (by omega) (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega)).mp heq
        exact this.symm
      rw [if_pos (bne_true_of_ne hne)]; decide

/-- Phase 3c: `idx 174..207` (33 steps) loads `gL` from `TSTACK[h]`, shifts `s9 := base`,
    and packs `wireBgsNode pos 0 layer owner (5 - h) base gL gR` into `ADDR_HBUF`. -/
private theorem bboMergeNodePack_spec
    (pos layer owner h base : Nat) (gL gR : Node)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (5 - h))
    (ha4 : s.getReg .x14 = nodeLo0 gR)
    (ha5 : s.getReg .x15 = nodeLo1 gR)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR))
    (htsk : TStackSlot s h gL) :
    ∃ t : MachineState,
      Steps signImage s 31 31 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 187) ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x10 = ADDR_HBUF ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      t.getReg .x25 = BitVec.ofNat 64 base ∧
      hashArgumentsValid t = true ∧
      hashInput t = wireBgsNode pos 0 layer owner (5 - h) base gL gR ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkNodeA (177..185, 8 steps)
  have hoblA : bboSymNodeA.res.obligs s := by
    simp only [Result.obligs, bboSymNodeA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hstA := symRun_reloc bboSymNodeA bboIndepNodeA (bboSub 156 7 (by omega)) s hpc hoblA
  set s1 := bboSymNodeA.res.st.toState s
    (bboSymNodeA.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 163) := by
    simp only [s1, SymState.toState_pc, bboSymNodeA.res, E.eval]; decide
  have hrA : RegsPreserved [.x6, .x7, .x25, .x28, .x29, .x30] s s1 := SymState.regsPreserved bboPresNodeA s _
  have hmA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilNodeA s _
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 base := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval, hs9]
    change BitVec.ofNat 64 (2 * base + 1) >>> 1 = BitVec.ofNat 64 base
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hs1_28 : s1.getReg .x28 = nodeLo0 gL := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_0]; exact htsk.1
  have hs1_29 : s1.getReg .x29 = nodeLo1 gL := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_8]; exact htsk.2.1
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit gL) := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_16]; exact htsk.2.2
  -- 2. bboBlkNodeB (185..197, 12 steps)
  have hstB := symRun_reloc bboSymNodeB bboIndepNodeB (bboSub 163 12 (by omega)) s1 hpc1 trivial
  set s2 := bboSymNodeB.res.st.toState s1
    (bboSymNodeB.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 163) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 175) := by
    simp only [s2, SymState.toState_pc, bboSymNodeB.res, E.eval]; decide
  have hrB : RegsPreserved [.x5, .x6, .x7, .x30] s1 s2 := SymState.regsPreserved bboPresNodeB s1 _
  have hmB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilNodeB s1 _
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 layer := by rw [hrA .x8 (by decide), hs0]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hrA .x26 (by decide), hs10]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR) := by rw [hrA .x16 (by decide), ha6]
  have hs2_5 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer base (5 - h) 0 (hiMaskOf [gL, gR]) := by
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, BinOp.eval,
      hs1_8, hs1_25, hs1_26, hs1_30, hs1_16, hsh12, hsh16, hsh28, hsh40, hsh41]
    exact packHdr0_bgsNode layer base (5 - h) gL gR hl (by omega) (by omega)
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, ADDR_HBUF]
  -- 3. bboBlkNodeC (197..210, 13 steps)
  have hoblC : bboSymNodeC.res.obligs s2 := by
    simp only [Result.obligs, bboSymNodeC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, ADDR_HBUF]; decide
  have hstC := symRun_reloc bboSymNodeC bboIndepNodeC (bboSub 175 12 (by omega)) s2 hpc2 hoblC
  set t := bboSymNodeC.res.st.toState s2
    (bboSymNodeC.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 175) - 0x1000#64))
  have hpcT : t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 187) := by
    simp only [t, SymState.toState_pc, bboSymNodeC.res, E.eval]; decide
  have ht5 : t.getReg .x5 = 0#64 := by simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval]
  have ht10 : t.getReg .x10 = ADDR_HBUF := by
    simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval, BinOp.eval, hs2_6, ADDR_HBUF]
  have ht11 : t.getReg .x11 = 64#64 := by simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval]
  have ht12 : t.getReg .x12 = ADDR_HOUT := by
    simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval, BinOp.eval, hs2_6, ADDR_HBUF, ADDR_HOUT]
    rfl
  have hrC : RegsPreserved [.x5, .x10, .x11, .x12] s2 t := SymState.regsPreserved bboPresNodeC s2 _
  have hmC : MemEqOutside [(0x1000, 0x1040)] s2 t := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymNodeC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hs2_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hrB .x9 (by decide), hrA .x9 (by decide), hs1]
  have hs2_28 : s2.getReg .x28 = nodeLo0 gL := by rw [hrB .x28 (by decide), hs1_28]
  have hs2_29 : s2.getReg .x29 = nodeLo1 gL := by rw [hrB .x29 (by decide), hs1_29]
  have hs2_14 : s2.getReg .x14 = nodeLo0 gR := by rw [hrB .x14 (by decide), hrA .x14 (by decide), ha4]
  have hs2_15 : s2.getReg .x15 = nodeLo1 gR := by rw [hrB .x15 (by decide), hrA .x15 (by decide), ha5]
  have hval : hashArgumentsValid t = true :=
    hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 ht10 (ht11.trans rfl) ht12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t = wireBgsNode pos 0 layer owner (5 - h) base gL gR := by
    rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl ht10 (ht11.trans rfl) (by decide) (by decide)]
    unfold wireBgsNode wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [SymState.toState_getMem]; dsimp only [bboSymNodeC.res, memEval, Addr.eval, E.eval]
       simp [hs2_6, ADDR_HBUF, hs2_5, hs2_9, hs2_28, hs2_29, hs2_14, hs2_15, nodesPayloadWord])
  refine ⟨t, Steps.of_eq ((hstA.trans hstB).trans hstC) rfl rfl,
    hpcT, ht5, ht10, ht11, ht12, by rw [hrC .x25 (by decide), hrB .x25 (by decide), hs1_25],
    hval, hq, (rpApp (rpApp hrA hrB) hrC).mono (by decide),
    fun a ha => (hmC a ha).trans ((hmB a).trans (hmA a))⟩
private theorem eg_frame_mono {sp1 : Word} {h idx : Nat} :
    ∀ x ∈ narrRange idx :: bgsEdgeGuardMem sp1, ∃ y ∈ narrRange idx :: bboMergeMem sp1 h,
      y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨narrRange idx, by simp, le_rfl, le_rfl⟩
  · exact ⟨(0x1000, 0x1040), by simp [bboMergeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [bboMergeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp1.toNat - 48, sp1.toNat), by simp [bboMergeMem], le_rfl, le_rfl⟩

private theorem eg_frame_mono0 {sp1 : Word} {h : Nat} :
    ∀ x ∈ bgsEdgeGuardMem sp1, ∃ y ∈ bboMergeMem sp1 h, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1040), by simp [bboMergeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [bboMergeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp1.toNat - 48, sp1.toNat), by simp [bboMergeMem], le_rfl, le_rfl⟩

private theorem mm_cons_mono {sp1 : Word} {h idx : Nat} (r : List (Nat × Nat))
    (hr : ∀ x ∈ r, ∃ y ∈ bboMergeMem sp1 h, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    ∀ x ∈ r, ∃ y ∈ narrRange idx :: bboMergeMem sp1 h, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := fun x hx => by
  obtain ⟨y, hy, h1, h2⟩ := hr x hx
  exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩

/-- `NARR[idx]` survives any frame drawn from `bboMergeMem` (all of it is outside `NARR`). -/
private theorem narr_keep_mm {sp1 : Word} {h idx : Nat} {s t : MachineState} {nd : Node}
    (hlo : 0x6000 ≤ sp1.toNat) (hh : h ≤ 5) (hidx : idx < N_NARR)
    (hm : MemEqOutside (bboMergeMem sp1 h) s t) (hn : NarrAt s idx nd) : NarrAt t idx nd :=
  narrAt_keep hidx hm (fun r hr => by
    unfold N_NARR at hidx
    simp only [bboMergeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega) hn

/-- Exact lockstep simulation of one `bbo_climb` merge iteration (`idx 104..213` → `107`)
    against `Scheme.bgsMergeEdgeM`. -/
theorem bboMergeEdge_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (hsb : sigBase + 6 ≤ N_NARR)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          sigBase + 6 ≤ N_NARR ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    SimRun signImage s (bgsMergeEdgeM pos layer owner h base targetLeaf cw left right svL svR)
      (bboMergeMaxSteps h)
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) ∧
        t.getReg .x14 = nodeLo0 (ownerRed h res.1) ∧
        t.getReg .x15 = nodeLo1 (ownerRed h res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h res.1)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 base ∧
        RegsPreserved bboMergeClob s t ∧
        (match targetLeaf with
          | none =>
              res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t
          | some tl =>
              if tl / 2 ^ (h + 1) = base then
                ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
                NarrAt t (sigBase + (5 - h)) m ∧
                MemEqOutside (narrRange (sigBase + (5 - h)) :: bboMergeMem sp1 h) s t
              else
                res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t) ∧
        cost.steps ≤ bboMergeMaxSteps h ∧
        cost.cycles ≤ bboMergeMaxCycles h ∧
        cost.blocks = bboMergeQueries h ∧
        cost.calls = bboMergeQueries h) := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  have hsp_hi0 : sp1.toNat ≤ MEMORY_BYTES := by omega
  have hcap_le : bgsCap (5 - h) ≤ 64 := le_trans (bgsCap_le_9 (5 - h)) (by decide)
  set idx := sigBase + (5 - h) with hidx_def
  have hidx182 : idx + 1 ≤ 181 := by unfold N_NARR at hsb; omega
  have htgt_pre : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d) := by
    cases targetLeaf with
    | none => exact htgt
    | some tl => rcases htgt with ⟨h1, h2, h3, _, h6⟩; exact ⟨h1, h2, h3, h6⟩
  -- 1. PreLeft (107..146)
  obtain ⟨kL, s1, hkL_le, hstL, hs1_pc, hs1_ra, hs1_26, hs1_27, hs1_10, hs1_11, hs1_12, hs1_14, hs1_15, hs1_16,
    hs1_svL, hs1_sp56, hs1_sp64, hs1_sp72, hrL, hmL⟩ :=
    bboMergePreLeft_spec pos layer owner h base sigBase targetLeaf cw left right sp1
      hl hh hbn hsp_al hsp_lo hsp_hi s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hccap htgt_pre
  have hkL : kL ≤ 40 := by split at hkL_le <;> omega
  have hs1_sp : s1.getReg .x2 = sp1 := by rw [hrL .x2 (by decide), hsp]
  have hsaveL_eg : match (generalizing := false) mergeSaveL h base targetLeaf cw with
      | none => s1.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ bgsCap (5 - h) ∧ s1.getReg .x13 = BitVec.ofNat 64 v ∧
          s1.getReg .x17 = BitVec.ofNat 64 idx ∧ idx < N_NARR := by
    cases targetLeaf with
    | none => simpa [mergeSaveL] using hs1_svL
    | some tl =>
      rcases htgt with ⟨_, _, _, hsb_le, d, hcw, _⟩
      subst hcw
      by_cases hm : tl / 2 ^ h = 2 * base + 1
      · simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hm, ↓reduceIte] at hs1_svL ⊢
        rcases hs1_svL with ⟨hv, h13, h17⟩
        exact ⟨hv, h13, h17, by omega⟩
      · simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hm, ↓reduceIte] at hs1_svL ⊢
        exact hs1_svL
  have hEGL := bgsEdgeGuard_clean pos layer owner (5 - h) (2 * base) (bgsCap (5 - h)) idx
    (mergeSaveL h base targetLeaf cw) left hl (by omega) (by omega) hcap_le s1 hs1_pc
    (by rw [hs1_sp]; exact hsp_al) (by rw [hs1_sp]; exact hsp_lo) (by rw [hs1_sp]; exact hsp_hi0)
    hs1_10 hs1_11 hs1_12 hs1_14 hs1_15 hs1_16 hsaveL_eg
  have hRunL := SimRun.steps_then hstL hEGL
  unfold bgsMergeEdgeM
  change SimRun signImage s (do
    let gpL ← bgsGuardWithSave pos layer owner (5 - h) (2 * base) (bgsCap (5 - h))
      (mergeSaveL h base targetLeaf cw) left
    let gpR ← bgsGuardWithSave pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h))
      (mergeSaveR h base targetLeaf cw) right
    let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
    let root := ans
    match targetLeaf with
    | none => pure (root, [])
    | some tl =>
        if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
        else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
        else pure (root, [])) (bboMergeMaxSteps h) _
  refine (SimRun.bind
    (ideal₂ := fun gpL => do
      let gpR ← bgsGuardWithSave pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h))
        (mergeSaveR h base targetLeaf cw) right
      let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
      let root := ans
      match targetLeaf with
      | none => pure (root, [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
          else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
          else pure (root, []))
    (m₂ := 30 + (62 + 26 * bgsCap (5 - h)) + 54)
    (P₂ := fun _ gpL _ t res cRest =>
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) ∧
      t.getReg .x14 = nodeLo0 (ownerRed h res.1) ∧
      t.getReg .x15 = nodeLo1 (ownerRed h res.1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h res.1)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 base ∧
      RegsPreserved bboMergeClob s t ∧
      (match targetLeaf with
        | none =>
            res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t
        | some tl =>
            if tl / 2 ^ (h + 1) = base then
              ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
              NarrAt t idx m ∧
              MemEqOutside (narrRange idx :: bboMergeMem sp1 h) s t
            else
              res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t) ∧
      cRest.steps ≤ 30 + (62 + 26 * bgsCap (5 - h)) + 54 ∧
      cRest.cycles ≤ 30 + (62 + 158 * bgsCap (5 - h)) + 186 ∧
      cRest.blocks = bgsCap (5 - h) + 1 ∧
      cRest.calls = bgsCap (5 - h) + 1)
    hRunL (fun u1 gpL _ ⟨cEGL, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hrEGL, hmEGL, _, _, _, _⟩, _, _⟩ _ => by
      have hu1_pc' : u1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 131) := by
        rw [hu1_pc, hs1_ra]; exact bv_and_not1_even (by decide)
      have hr_s_u1 : RegsPreserved bboMergeClob s u1 :=
        hrL.trans hrEGL (by decide) (by decide)
      rw [hs1_sp] at hmEGL
      have hu1_m_s1 : MemEqOutside (narrRange idx :: bgsEdgeGuardMem sp1) s1 u1 := by
        cases hse : mergeSaveL h base targetLeaf cw with
        | none => rw [hse] at hmEGL; exact memEq_cons hmEGL.2
        | some v => rw [hse] at hmEGL; obtain ⟨_, _, _, hme⟩ := hmEGL; exact hme
      have hal_eg : ∀ rng ∈ narrRange idx :: bgsEdgeGuardMem sp1, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        intro rng hr
        simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega
      have hm_s_u1 : MemEqOutside (narrRange idx :: bboMergeMem sp1 h) s u1 :=
        (memEq_sub hmL (mm_cons_mono _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
          exact ⟨(sp1.toNat + 56, sp1.toNat + 80), by simp [bboMergeMem], le_rfl, le_rfl⟩))).trans
          (memEq_sub hu1_m_s1 eg_frame_mono)
      have hu1_sp_slot : ∀ off ∈ ([56, 64, 72] : List Nat),
          u1.getMem (sp1 + BitVec.ofNat 64 off) = s1.getMem (sp1 + BitVec.ofNat 64 off) := fun off hoff => by
        have hoff_p : off % 8 = 0 ∧ off ≤ 72 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl <;> omega
        apply hu1_m_s1
        intro r hr; simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_add_small_toNat (by omega)]
        rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega
      have hu1_ccap : CCapAt u1 := fun j hj => by
        have hba : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]
        have h1 : u1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) :=
          hu1_m_s1.getByte hal_eg _ (fun r hr => by
            simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [hba]; rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega)
        have h2 : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
          unfold MachineState.getByte
          rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat, hba]; omega)]
        rw [h1, h2]; exact hccap j hj
      have hu1_tgt : match (generalizing := false) targetLeaf with
          | none => True
          | some tl => tl < 64 ∧ u1.getReg .x20 = BitVec.ofNat 64 sigBase ∧
              (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt u1 d) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          rcases htgt with ⟨htl_lt, _, hs4_reg, _, d, hcw, hdb, hdig⟩
          refine ⟨htl_lt, by rw [hr_s_u1 .x20 (by decide), hs4_reg], d, hcw, hdb, fun j hj => ?_⟩
          have hba : (ADDR_DIGITS + BitVec.ofNat 64 j).toNat = 0x1300 + j := by
            rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]
          have h1 : u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) :=
            hu1_m_s1.getByte hal_eg _ (fun r hr => by
              simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [hba]; rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega)
          have h2 : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte
            rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat, hba]; omega)]
          rw [h1, h2]; exact hdig j hj
      -- 2. MidRight (147..176)
      obtain ⟨kR, u2, hkR_le, hstR, hu2_pc, hu2_ra, hu2_10, hu2_11, hu2_12, hu2_14, hu2_15, hu2_16,
        hu2_svR, hu2_tsk, hrR, hmR⟩ :=
        bboMergeMidRight_spec pos layer owner h base sigBase targetLeaf cw gpL.1 right sp1
          hl hh hbn hsp_al hsp_lo hsp_hi u1 hu1_pc'
          (by rw [hr_s_u1 .x2 (by decide), hsp])
          (by rw [hr_s_u1 .x8 (by decide), hs0])
          (by rw [hr_s_u1 .x9 (by decide), hs1])
          (by rw [hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
          (by rw [hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
          (by rw [hrEGL .x26 (by decide), hs1_26])
          (by rw [hrEGL .x27 (by decide), hs1_27])
          hu1_14 hu1_15 hu1_16
          ((hu1_sp_slot 56 (by simp)).trans hs1_sp56)
          ((hu1_sp_slot 64 (by simp)).trans hs1_sp64)
          ((hu1_sp_slot 72 (by simp)).trans hs1_sp72)
          hu1_ccap hu1_tgt
      have hkR : kR ≤ 30 := by split at hkR_le <;> omega
      have hu2_sp : u2.getReg .x2 = sp1 := by rw [hrR .x2 (by decide), hr_s_u1 .x2 (by decide), hsp]
      have hsaveR_eg : match (generalizing := false) mergeSaveR h base targetLeaf cw with
          | none => u2.getReg .x13 = 0xffffffffffffffff#64
          | some v =>
              v ≤ bgsCap (5 - h) ∧ u2.getReg .x13 = BitVec.ofNat 64 v ∧
              u2.getReg .x17 = BitVec.ofNat 64 idx ∧ idx < N_NARR := by
        cases htl : targetLeaf with
        | none => simpa [mergeSaveR, htl] using hu2_svR
        | some tl =>
          rw [htl] at htgt
          rcases htgt with ⟨_, _, _, hsb_le, d, hcw, _⟩
          subst hcw
          by_cases hm : tl / 2 ^ h = 2 * base
          · simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hm, ↓reduceIte]
              at hu2_svR ⊢
            rcases hu2_svR with ⟨hv, h13, h17⟩
            exact ⟨hv, h13, h17, by omega⟩
          · simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hm, ↓reduceIte]
              at hu2_svR ⊢
            exact hu2_svR
      have hEGR := bgsEdgeGuard_clean pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h)) idx
        (mergeSaveR h base targetLeaf cw) right hl (by omega) (by omega) hcap_le u2 hu2_pc
        (by rw [hu2_sp]; exact hsp_al) (by rw [hu2_sp]; exact hsp_lo) (by rw [hu2_sp]; exact hsp_hi0)
        hu2_10 hu2_11 hu2_12 hu2_14 hu2_15 hu2_16 hsaveR_eg
      have hRunR := SimRun.steps_then hstR hEGR
      -- Inner bind after right guard → NodePack + Hash + NodeRed
      refine (SimRun.bind
        (ideal₂ := fun gpR => do
          let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
          let root := ans
          match targetLeaf with
          | none => pure (root, [])
          | some tl =>
              if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
              else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
              else pure (root, []))
        (m₂ := 54)
        (P₂ := fun _ gpR _ t res cN =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) ∧
          t.getReg .x14 = nodeLo0 (ownerRed h res.1) ∧
          t.getReg .x15 = nodeLo1 (ownerRed h res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h res.1)) ∧
          t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 base ∧
          RegsPreserved bboMergeClob s t ∧
          (match targetLeaf with
            | none =>
                res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t
            | some tl =>
                if tl / 2 ^ (h + 1) = base then
                  ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
                  NarrAt t idx m ∧
                  MemEqOutside (narrRange idx :: bboMergeMem sp1 h) s t
                else
                  res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t) ∧
          cN = ⟨52, 184, 1, 1⟩)
        hRunR (fun u3 gpR _ ⟨cEGR, ⟨hu3_pc, hu3_14, hu3_15, hu3_16, hrEGR, hmEGR, _, _, _, _⟩, _, _⟩ _ => by
          have hu3_pc' : u3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) := by
            rw [hu3_pc, hu2_ra]; exact bv_and_not1_even (by decide)
          have hr_u1_u3 : RegsPreserved bboMergeClob u1 u3 :=
            hrR.trans hrEGR (by decide) (by decide)
          have hr_s_u3 : RegsPreserved bboMergeClob s u3 :=
            hr_s_u1.trans hr_u1_u3 (fun _ h => h) (fun _ h => h)
          rw [hu2_sp] at hmEGR
          have hu3_m_u2 : MemEqOutside (narrRange idx :: bgsEdgeGuardMem sp1) u2 u3 := by
            cases hse : mergeSaveR h base targetLeaf cw with
            | none => rw [hse] at hmEGR; exact memEq_cons hmEGR.2
            | some v => rw [hse] at hmEGR; obtain ⟨_, _, _, hme⟩ := hmEGR; exact hme
          have hu3_tsk : TStackSlot u3 h gpL.1 := by
            have hkeep : ∀ off ≤ 16,
                u3.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) =
                u2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) := fun off hoff => by
              have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)).toNat = 0x1600 + 32 * h + off := by
                rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega
              exact hu3_m_u2 _ (fun r hr => by
                simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                rw [ha]; rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega)
            exact ⟨by simpa using (hkeep 0 (by omega)).trans hu2_tsk.1,
                   (hkeep 8 (by omega)).trans hu2_tsk.2.1,
                   (hkeep 16 (by omega)).trans hu2_tsk.2.2⟩
          obtain ⟨u4, hstNP, hu4_pc, hu4_5, hu4_10, hu4_11, hu4_12, hu4_25, hvalN, hqN, hrNP, hmNP⟩ :=
            bboMergeNodePack_spec pos layer owner h base gpL.1 gpR.1 hl hh hbn u3 hu3_pc'
              (by rw [hr_s_u3 .x8 (by decide), hs0])
              (by rw [hr_s_u3 .x9 (by decide), hs1])
              (by rw [hrEGR .x24 (by decide), hrR .x24 (by decide), hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
              (by rw [hrEGR .x25 (by decide), hrR .x25 (by decide), hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
              (by rw [hrEGR .x26 (by decide), hrR .x26 (by decide), hrEGL .x26 (by decide), hs1_26])
              hu3_14 hu3_15 hu3_16 hu3_tsk
          have hfEc : fetch signImage u4 = some (.base .ECALL) := by
            rw [CodeAt.fetch_at codeAt_bgsBuildOwner_sign 187 0x00000073#32 bboEcallNode u4 hu4_pc, decode_ecall]
          have hHashN := SimRun.steps_then hstNP (SimRun.of_hash hfEc hu4_5 hvalN hqN)
          have hPostN := SimRun.then_exists
            (Q := fun w ans _ t =>
              t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) ∧
              t.getReg .x14 = nodeLo0 (ownerRed h ans) ∧
              t.getReg .x15 = nodeLo1 (ownerRed h ans) ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h ans)) ∧
              t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
              RegsPreserved bboNodeRedClob w t ∧
              (∀ a, t.getMem a = w.getMem a))
            (k := 20) (cyc := 23) hHashN
            (fun w ans _ ⟨_, ⟨hw_eq, _⟩, _, _⟩ _ => by
              subst hw_eq
              have hpcW : (writeHash u4 ans).pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 188) := by
                rw [writeHash_pc, hu4_pc]; decide
              have hww := writeHash_getMem_words u4 ans
              rw [hu4_12] at hww
              exact bboNodeRed_spec ans h hh (writeHash u4 ans) hpcW
                (by rw [writeHash_regsPreserved [] u4 ans .x24 (by simp), hrNP .x24 (by decide),
                        hrEGR .x24 (by decide), hrR .x24 (by decide), hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
                (by rw [writeHash_regsPreserved [] u4 ans .x26 (by simp), hrNP .x26 (by decide),
                        hrEGR .x26 (by decide), hrR .x26 (by decide), hrEGL .x26 (by decide), hs1_26])
                hww.1 hww.2.1 hww.2.2.1)
          let mkRes : BitVec 256 → BitVec 256 × List Node := fun ans =>
            let root := ans
            match (generalizing := false) targetLeaf with
            | none => (root, [])
            | some tl =>
                if tl / 2 ^ h = 2 * base then (root, (match gpR.2 with | some m => m :: svL | none => svL))
                else if tl / 2 ^ h = 2 * base + 1 then (root, (match gpL.2 with | some m => m :: svR | none => svR))
                else (root, [])
          have hmap_eq : (do
              let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
              let root := ans
              match targetLeaf with
              | none => pure (root, [])
              | some tl =>
                  if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
                  else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
                  else pure (root, [])) =
              mkRes <$> hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1) := by
            rw [map_eq_pure_bind]
            congr 1; funext ans; dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          rw [hmap_eq]
          refine (SimRun.map mkRes hPostN).conseq (m₂ := 54) (by omega) ?_
          rintro t res cN ⟨ans, ⟨w, cNa, ⟨cH, ⟨rfl, rfl⟩, _, rfl⟩, _,
            ⟨htpc, ht14, ht15, ht16, ht24, hrPostN, hmPostN⟩, rfl⟩, rfl⟩ _
          have hmem_u3_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u3 t := fun a ha => by
            have h1 := ha (0x1000, 0x1040) (by simp)
            have h2 := ha (0x1200, 0x1220) (by simp)
            rw [hmPostN a,
              writeHash_getMem_ne u4 ans a
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
              hmNP a (fun r hr => by simp at hr; rwa [hr])]
          have hmm_u3_t : MemEqOutside (bboMergeMem sp1 h) u3 t :=
            memEq_sub hmem_u3_t (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ⟨(0x1000, 0x1040), by simp [bboMergeMem], le_rfl, le_rfl⟩
              · exact ⟨(0x1200, 0x1220), by simp [bboMergeMem], le_rfl, le_rfl⟩)
          have hmm_u1_u2 : MemEqOutside (bboMergeMem sp1 h) u1 u2 :=
            memEq_sub hmR (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
              exact ⟨(0x1600 + 32 * h, 0x1600 + 32 * h + 24), by simp [bboMergeMem], le_rfl, le_rfl⟩)
          have hmm_s_s1 : MemEqOutside (bboMergeMem sp1 h) s s1 :=
            memEq_sub hmL (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
              exact ⟨(sp1.toNat + 56, sp1.toNat + 80), by simp [bboMergeMem], le_rfl, le_rfl⟩)
          have hm_u1_t : MemEqOutside (narrRange idx :: bboMergeMem sp1 h) u1 t :=
            ((memEq_cons hmm_u1_u2).trans (memEq_sub hu3_m_u2 eg_frame_mono)).trans (memEq_cons hmm_u3_t)
          have hm_s_t : MemEqOutside (narrRange idx :: bboMergeMem sp1 h) s t := hm_s_u1.trans hm_u1_t
          have hr_u3_t : RegsPreserved bboMergeClob u3 t :=
            (rpApp (rpApp hrNP (writeHash_regsPreserved [] u4 ans)) hrPostN).mono (by decide)
          have hres1 : (mkRes ans).1 = ans := by
            dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          refine ⟨htpc, by rw [hres1]; exact ht14, by rw [hres1]; exact ht15, by rw [hres1]; exact ht16,
            ht24, by rw [hrPostN .x25 (by decide), writeHash_regsPreserved [] u4 ans .x25 (by simp), hu4_25],
            hr_s_u3.trans hr_u3_t (fun _ h => h) (fun _ h => h), ?_,
            by simp [ExecCost.add, blocks_wireBgsNode, ORACLE_QUERY_RISCV_CYCLES]⟩
          -- Helper for both-none MemEqOutside
          have hboth_none : mergeSaveL h base targetLeaf cw = none → mergeSaveR h base targetLeaf cw = none →
              MemEqOutside (bboMergeMem sp1 h) s t := by
            intro hnL hnR
            rw [hnL] at hmEGL; rw [hnR] at hmEGR
            exact (((hmm_s_s1.trans (memEq_sub hmEGL.2 eg_frame_mono0)).trans hmm_u1_u2).trans
              (memEq_sub hmEGR.2 eg_frame_mono0)).trans hmm_u3_t
          cases htl : targetLeaf with
          | none =>
            exact ⟨by simp [mkRes, htl], hboth_none (by simp [mergeSaveL, htl]) (by simp [mergeSaveR, htl])⟩
          | some tl =>
            rw [htl] at htgt
            rcases htgt with ⟨_, _, _, hsb_le, d, hcw, _⟩
            have hidx_lt : idx < N_NARR := by omega
            by_cases hsub : tl / 2 ^ (h + 1) = base
            · simp only [hsub, ↓reduceIte]
              rcases (div_pow_succ_eq_iff tl h base).mp hsub with hLcase | hRcase
              · -- tl / 2^h = 2 * base → saveL = none, saveR = some
                have hsR : mergeSaveR h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
                  simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hLcase, ↓reduceIte]
                rw [htl, hcw, hsR] at hmEGR
                rcases hmEGR with ⟨m, hm_eq, hsig_u3, _⟩
                refine ⟨m, by simp only [mkRes, htl, hLcase, ↓reduceIte, hm_eq],
                  narr_keep_mm hsp_lo hh hidx_lt hmm_u3_t hsig_u3, hm_s_t⟩
              · -- tl / 2^h = 2 * base + 1 → saveL = some, saveR = none
                have hsL : mergeSaveL h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
                  simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hRcase, ↓reduceIte]
                have hnR : mergeSaveR h base (some tl) (some d) = none := by
                  simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte,
                    show ¬ (tl / 2 ^ h = 2 * base) by omega, ↓reduceIte]
                rw [htl, hcw, hsL] at hmEGL; rw [htl, hcw, hnR] at hmEGR
                rcases hmEGL with ⟨m, hm_eq, hsig_u1, _⟩
                refine ⟨m, by simp only [mkRes, htl, hRcase, show ¬ (2 * base + 1 = 2 * base) by omega,
                    ↓reduceIte, hm_eq],
                  narr_keep_mm hsp_lo hh hidx_lt hmm_u3_t
                    (narr_keep_mm hsp_lo hh hidx_lt (memEq_sub hmEGR.2 eg_frame_mono0)
                      (narr_keep_mm hsp_lo hh hidx_lt hmm_u1_u2 hsig_u1)), hm_s_t⟩
            · simp only [hsub, ↓reduceIte]
              have hn0 : tl / 2 ^ h ≠ 2 * base := fun h0 => hsub ((div_pow_succ_eq_iff tl h base).mpr (Or.inl h0))
              have hn1 : tl / 2 ^ h ≠ 2 * base + 1 := fun h1 => hsub ((div_pow_succ_eq_iff tl h base).mpr (Or.inr h1))
              exact ⟨by simp only [mkRes, htl, hn0, hn1, ↓reduceIte],
                hboth_none
                  (by simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hcw, hn1, ↓reduceIte])
                  (by simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hcw, hn0, ↓reduceIte])⟩
          )).conseq (m₂ := 30 + (62 + 26 * bgsCap (5 - h)) + 54) (by omega) ?_
      rintro t res cRest ⟨u3, gpR, c1, c2, ⟨cEGR, ⟨_, _, _, _, _, _, hcR_st, hcR_cy, hcR_bl, hcR_ca⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, rfl⟩, _, rfl⟩ _
      refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hcR_bl, Nat.zero_add],
        by simp only [ExecCost.add, hcR_ca, Nat.zero_add]⟩)).conseq (m₂ := bboMergeMaxSteps h) (by
    unfold bboMergeMaxSteps; omega) ?_
  rintro t res cost ⟨u1, gpL, c1, cRest, ⟨cEGL, ⟨_, _, _, _, _, _, hcL_st, hcL_cy, hcL_bl, hcL_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, hR_st, hR_cy, hR_bl, hR_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, by cases targetLeaf <;> exact hsig, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add, bboMergeMaxSteps]; omega
  · simp only [ExecCost.add, bboMergeMaxCycles]; omega
  · simp only [ExecCost.add, hcL_bl, hR_bl, bboMergeQueries]; omega
  · simp only [ExecCost.add, hcL_ca, hR_ca, bboMergeQueries]; omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge
