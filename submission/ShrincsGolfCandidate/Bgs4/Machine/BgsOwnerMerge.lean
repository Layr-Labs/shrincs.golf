import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

/-!
# `S = 2,883 B` `bgs_build_owner` merge sub-proof (`BgsOwnerMerge.lean`)

`bboMergeEdge_spec` (`idx 93..156 → 93`): one `bbo_climb` merge iteration at height `h` (depth `j = 4 - h`)
against `Scheme.bgsMergeEdgeM` (which takes the two children as reduced `Node`s): left edge guard on `left`
(from `TSTACK[h]` via `bbo_call_edge`), right edge guard on `right` (from `a4..a6` via `bbo_call_edge`),
the `wireBgsNode` query, and `ecall_hash_red(56 + [j ≠ 0])`, leaving `ownerRed h ans` in `a4..a6`. The
sibling's intermediate guard node is saved at `NARR[sigBase + j]` (`sigBase = s4 = narrEdge layer 0` in `sign`).
Bounds: `steps ≤ 252 + 52·cap`, `cycles ≤ 384 + 316·cap`, `blocks = calls = 2·cap + 1` (`cap = bgsCap j`;
the edge caps `[5,6,7,6,5,8]`).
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
    `bboMergeEdge_spec` phases (`idx 93..156 → 93` ↔ `Scheme.bgsMergeEdgeM`)
    ============================================================================ -/

private def mergeSaveL (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 6 then
        if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
      else none
  | _, _ => none

private def mergeSaveR (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 6 then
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

private theorem bgs_j_eq (h : Nat) : BGS_L - 1 - h = 4 - h := rfl

/-- Phase 3a: `idx 93..112` checks `s9` odd, spills `right` at `sp1 + 56..72`, sets `s10 = 4 - h`,
    `s11 = bboMergeS11 h targetLeaf`, loads `left` from `TSTACK[h]`, sets `t2 = 2 * base`,
    and calls `bbo_call_edge` with `ra = idx 113`. -/
private theorem bboMergePreLeft_spec
    (h base : Nat)
    (targetLeaf : Option Nat)
    (left right : Node) (sp1 : Word)
    (hh : h ≤ 4) (hbn : 2 * base + 1 < 32)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93))
    (hsp : s.getReg .x2 = sp1)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl => tl < 32 ∧ s.getReg .x19 = BitVec.ofNat 64 tl) :
    ∃ k t,
      k ≤ 20 ∧
      Steps signImage s k k t ∧
      t.pc = AutoLayout.SG_PC_bbo_call_edge ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) ∧
      t.getReg .x7 = BitVec.ofNat 64 (2 * base) ∧
      t.getReg .x26 = BitVec.ofNat 64 (4 - h) ∧
      t.getReg .x27 = bboMergeS11 h targetLeaf ∧
      t.getReg .x14 = nodeLo0 left ∧
      t.getReg .x15 = nodeLo1 left ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) ∧
      t.getMem (sp1 + 56#64) = nodeLo0 right ∧
      t.getMem (sp1 + 64#64) = nodeLo1 right ∧
      t.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x26, .x27] s t ∧
      MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s t := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  -- 1. bboBlkClimbChk (93..95, 2 steps)
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk (bboSub 93 2 (by omega)) s hpc trivial
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) := by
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
  -- 2. bboBlkClimbHdr (95..102, 7 steps)
  have hobl1 : bboSymClimbHdr.res.obligs s1 := by
    simp only [Result.obligs, bboSymClimbHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymClimbHdr bboIndepClimbHdr (bboSub 95 7 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymClimbHdr.res.st.toState s1
    (bboSymClimbHdr.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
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
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (4 - h) := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval, BinOp.eval, hs1_24]
    exact bv_ofNat_sub hh (by decide)
  have hs2_27 : s2.getReg .x27 = 0xffffffffffffffff#64 := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval]
  -- 3. Optional bboBlkClimbSt (102..104, 0 or 2 steps) → arrive at s3 (idx 104)
  have hS3 : ∃ k12 s3, k12 ≤ 11 ∧ Steps signImage s k12 k12 s3 ∧
      s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 104) ∧
      s3.getReg .x26 = BitVec.ofNat 64 (4 - h) ∧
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
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 104) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19,
          show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]; decide
      exact ⟨9, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl, hpc2, hs2_26, hs2_27,
        hs2_sp56, hs2_sp64, hs2_sp72, hr0.trans hr1 (by decide) (by decide),
        fun a ha => (hm1 a ha).trans (hm0 a)⟩
    | some tl =>
      rw [htl] at htgt
      rcases htgt with ⟨htl_lt, hs3_reg⟩
      have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 tl := by rw [hr0 .x19 (by decide), hs3_reg]
      have hslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 102) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19, hslt0,
          Bool.false_eq_true, ↓reduceIte]; decide
      have hst2 := symRun_reloc bboSymClimbSt bboIndepClimbSt (bboSub 102 2 (by omega)) s2 hpc2 trivial
      set s3 := bboSymClimbSt.res.st.toState s2
        (bboSymClimbSt.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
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
  -- 4. bboBlkGlPreA (104..111, 7 steps): load left from TSTACK[h]
  have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 h := by rw [hr_s_s3 .x24 (by decide), hs8]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hobl3 : bboSymGlPreA.res.obligs s3 := by
    simp only [Result.obligs, bboSymGlPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs3_24, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst3 := symRun_reloc bboSymGlPreA bboIndepGlPreA (bboSub 104 7 (by omega)) s3 hs3_pc hobl3
  set s4 := bboSymGlPreA.res.st.toState s3
    (bboSymGlPreA.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 104) - 0x1000#64))
  have hpc4 : s4.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) := by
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
      hs3_24, hsh5]; rw [bbo_tstack_8]; exact htsk_s3.2.1
  have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]; rw [bbo_tstack_16]; exact htsk_s3.2.2
  -- 5. bboBlkGlCall (111..112, 1 step): `addi t2, s9, -1`, then call bbo_call_edge at 112 (1 step)
  have hst4 := symRun_reloc bboSymGlCall bboIndepGlCall (bboSub 111 1 (by omega)) s4 hpc4 trivial
  set s5 := bboSymGlCall.res.st.toState s4
    (bboSymGlCall.res.pc.eval s4 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) - 0x1000#64))
  have hpc5 : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 112) := by
    simp only [s5, SymState.toState_pc, bboSymGlCall.res, E.eval]; decide
  have hr4 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved bboPresGlCall s4 _
  have hm4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bboMemNilGlCall s4 _
  have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by
    rw [hr3 .x25 (by decide), hr_s_s3 .x25 (by decide), hs9]
  have hs5_7 : s5.getReg .x7 = BitVec.ofNat 64 (2 * base) := by
    simp only [s5, SymState.toState_getReg, bboSymGlCall.res, RegFile.get, E.eval, BinOp.eval, hs4_25]
    rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega]
  have hstC := bboCallBceLeft s5 hpc5
  set t := (s5.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113))).setPC AutoLayout.SG_PC_bbo_call_edge
  have hrC : RegsPreserved [.x1] s5 t :=
    (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hr_s3_t : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x15, .x16] s3 t :=
    (rpApp (rpApp hr3 hr4) hrC).mono (by decide)
  have hm_s3_t : ∀ a, t.getMem a = s3.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm4 a, hm3 a]
  exact ⟨k12 + 9, t, by omega,
    Steps.of_eq (((hst12.trans hst3).trans hst4).trans hstC) rfl rfl,
    rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [hrC .x7 (by decide), hs5_7],
    by rw [hr_s3_t .x26 (by decide), hs3_26],
    by rw [hr_s3_t .x27 (by decide), hs3_27],
    by rw [hrC .x14 (by decide), hr4 .x14 (by decide), hs4_14],
    by rw [hrC .x15 (by decide), hr4 .x15 (by decide), hs4_15],
    by rw [hrC .x16 (by decide), hr4 .x16 (by decide), hs4_16],
    by rw [hm_s3_t, hs3_sp56], by rw [hm_s3_t, hs3_sp64], by rw [hm_s3_t, hs3_sp72],
    (rpApp hr_s_s3 hr_s3_t).mono (by decide),
    fun a ha => by rw [hm_s3_t a, hm_s_s3 a ha]⟩

/-- Phase 3b: `idx 113..125` stores `gL` to `TSTACK[h]`, reloads `right` from `sp1 + 56..72`,
    sets `t2 = 2 * base + 1`, and calls `bbo_call_edge` with `ra = idx 125` (`12` steps). -/
private theorem bboMergeMidRight_spec
    (h base : Nat)
    (gL right : Node) (sp1 : Word)
    (hh : h ≤ 4) (hbn : 2 * base + 1 < 32)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113))
    (hsp : s.getReg .x2 = sp1)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 gL)
    (ha5 : s.getReg .x15 = nodeLo1 gL)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL))
    (hsp56 : s.getMem (sp1 + 56#64) = nodeLo0 right)
    (hsp64 : s.getMem (sp1 + 64#64) = nodeLo1 right)
    (hsp72 : s.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right)) :
    ∃ t,
      Steps signImage s 12 12 t ∧
      t.pc = AutoLayout.SG_PC_bbo_call_edge ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125) ∧
      t.getReg .x7 = BitVec.ofNat 64 (2 * base + 1) ∧
      t.getReg .x14 = nodeLo0 right ∧
      t.getReg .x15 = nodeLo1 right ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) ∧
      TStackSlot t h gL ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x15, .x16] s t ∧
      MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkGrStore (113..120, 7 steps): store gL to TSTACK[h]
  have hobl0 : bboSymGrStore.res.obligs s := by
    simp only [Result.obligs, bboSymGrStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst0 := symRun_reloc bboSymGrStore bboIndepGrStore (bboSub 113 7 (by omega)) s hpc hobl0
  set s1 := bboSymGrStore.res.st.toState s
    (bboSymGrStore.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 120) := by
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
  -- 2. bboBlkGrLoad (120..123, 3 steps): reload right from sp1 + 56, 64, 72
  have hs1_2 : s1.getReg .x2 = sp1 := by rw [hr0 .x2 (by decide), hsp]
  have hobl1 : bboSymGrLoad.res.obligs s1 := by
    simp only [Result.obligs, bboSymGrLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymGrLoad bboIndepGrLoad (bboSub 120 3 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymGrLoad.res.st.toState s1
    (bboSymGrLoad.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 120) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 123) := by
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
  -- 3. bboBlkGrCall (123..124, 1 step): `mv t2, s9`, then call bbo_call_edge at 124 (1 step)
  have hst2 := symRun_reloc bboSymGrCall bboIndepGrCall (bboSub 123 1 (by omega)) s2 hpc2 trivial
  set s3 := bboSymGrCall.res.st.toState s2
    (bboSymGrCall.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 123) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 124) := by
    simp only [s3, SymState.toState_pc, bboSymGrCall.res, E.eval]; decide
  have hr2 : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved bboPresGrCall s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilGrCall s2 _
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by
    rw [hr1 .x25 (by decide), hr0 .x25 (by decide), hs9]
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 (2 * base + 1) := by
    simp only [s3, SymState.toState_getReg, bboSymGrCall.res, RegFile.get, E.eval, BinOp.eval, hs2_25]
  have hstC := bboCallBceRight s3 hpc3
  set t := (s3.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125))).setPC AutoLayout.SG_PC_bbo_call_edge
  have hrC : RegsPreserved [.x1] s3 t :=
    (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm_s1_t : ∀ a, t.getMem a = s1.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm2 a, hm1 a]
  exact ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstC) rfl rfl,
    rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [hrC .x7 (by decide), hs3_7],
    by rw [hrC .x14 (by decide), hr2 .x14 (by decide), hs2_14],
    by rw [hrC .x15 (by decide), hr2 .x15 (by decide), hs2_15],
    by rw [hrC .x16 (by decide), hr2 .x16 (by decide), hs2_16],
    ⟨by rw [hm_s1_t, htsk_s1.1], by rw [hm_s1_t, htsk_s1.2.1], by rw [hm_s1_t, htsk_s1.2.2]⟩,
    (rpApp (rpApp (rpApp hr0 hr1) hr2) hrC).mono (by decide),
    fun a ha => by rw [hm_s1_t a, hm0 a ha]⟩

/-- Phase 3c: `idx 125..151` (`26` steps) loads `gL` from `TSTACK[h]`, shifts `s9 := base`,
    and packs `wireBgsNode pos 0 layer owner (4 - h) base gL gR` words `0..5` into `ADDR_HBUF`. -/
private theorem bboMergeNodePack_spec
    (pos layer owner h base : Nat) (gL gR : Node)
    (hl : layer < 9) (hh : h ≤ 4) (hbn : 2 * base + 1 < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (4 - h))
    (ha4 : s.getReg .x14 = nodeLo0 gR)
    (ha5 : s.getReg .x15 = nodeLo1 gR)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR))
    (htsk : TStackSlot s h gL) :
    ∃ t : MachineState,
      Steps signImage s 26 26 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) ∧
      t.getReg .x6 = ADDR_HBUF ∧
      t.getReg .x25 = BitVec.ofNat 64 base ∧
      mkQuery 1 le_rfl (fun j => if j < 6 then t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) =
        wireBgsNode pos 0 layer owner (4 - h) base gL gR ∧
      RegsPreserved [.x5, .x6, .x7, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkNodeA (125..133, 8 steps)
  have hoblA : bboSymNodeA.res.obligs s := by
    simp only [Result.obligs, bboSymNodeA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hstA := symRun_reloc bboSymNodeA bboIndepNodeA (bboSub 125 8 (by omega)) s hpc hoblA
  set s1 := bboSymNodeA.res.st.toState s
    (bboSymNodeA.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 133) := by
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
  -- 2. bboBlkNodeB (133..145, 12 steps)
  have hstB := symRun_reloc bboSymNodeB bboIndepNodeB (bboSub 133 12 (by omega)) s1 hpc1 trivial
  set s2 := bboSymNodeB.res.st.toState s1
    (bboSymNodeB.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 133) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 145) := by
    simp only [s2, SymState.toState_pc, bboSymNodeB.res, E.eval]; decide
  have hrB : RegsPreserved [.x5, .x6, .x7, .x30] s1 s2 := SymState.regsPreserved bboPresNodeB s1 _
  have hmB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilNodeB s1 _
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 layer := by rw [hrA .x8 (by decide), hs0]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (4 - h) := by rw [hrA .x26 (by decide), hs10]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR) := by rw [hrA .x16 (by decide), ha6]
  have hs2_5 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer base (4 - h) 0 (hiMaskOf [gL, gR]) := by
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, BinOp.eval,
      hs1_8, hs1_25, hs1_26, hs1_30, hs1_16, hsh12, hsh16, hsh28, hsh40, hsh41]
    exact packHdr0_bgsNode layer base (4 - h) gL gR (by omega) (by omega) (by omega)
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, ADDR_HBUF]
  -- 3. bboBlkNodeC (145..151, 6 steps)
  have hoblC : bboSymNodeC.res.obligs s2 := by
    simp only [Result.obligs, bboSymNodeC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, ADDR_HBUF]; decide
  have hstC := symRun_reloc bboSymNodeC bboIndepNodeC (bboSub 145 6 (by omega)) s2 hpc2 hoblC
  set t := bboSymNodeC.res.st.toState s2
    (bboSymNodeC.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
  have hpcT : t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) := by
    simp only [t, SymState.toState_pc, bboSymNodeC.res, E.eval]; decide
  have hrC : RegsPreserved [] s2 t := SymState.regsPreserved bboPresNodeC s2 _
  have hmC : MemEqOutside [(0x1000, 0x1040)] s2 t := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymNodeC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hs2_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hrB .x9 (by decide), hrA .x9 (by decide), hs1]
  have hs2_28 : s2.getReg .x28 = nodeLo0 gL := by rw [hrB .x28 (by decide), hs1_28]
  have hs2_29 : s2.getReg .x29 = nodeLo1 gL := by rw [hrB .x29 (by decide), hs1_29]
  have hs2_14 : s2.getReg .x14 = nodeLo0 gR := by rw [hrB .x14 (by decide), hrA .x14 (by decide), ha4]
  have hs2_15 : s2.getReg .x15 = nodeLo1 gR := by rw [hrB .x15 (by decide), hrA .x15 (by decide), ha5]
  have hq : mkQuery 1 le_rfl (fun j => if j < 6 then t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) =
      wireBgsNode pos 0 layer owner (4 - h) base gL gR := by
    unfold wireBgsNode wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try simp only [Nat.reduceLT, ↓reduceIte]
      try
        (rw [SymState.toState_getMem]; dsimp only [bboSymNodeC.res, memEval, Addr.eval, E.eval]
         simp [hs2_6, ADDR_HBUF, hs2_5, hs2_9, hs2_28, hs2_29, hs2_14, hs2_15, nodesPayloadWord])
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
  exact ⟨t, Steps.of_eq ((hstA.trans hstB).trans hstC) rfl rfl,
    hpcT, by rw [hrC .x6 (by decide), hs2_6],
    by rw [hrC .x25 (by decide), hrB .x25 (by decide), hs1_25],
    hq, (rpApp (rpApp hrA hrB) hrC).mono (by decide),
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
    (hlo : 0x6000 ≤ sp1.toNat) (hh : h ≤ 4) (hidx : idx < N_NARR)
    (hm : MemEqOutside (bboMergeMem sp1 h) s t) (hn : NarrAt s idx nd) : NarrAt t idx nd :=
  narrAt_keep hidx hm (fun r hr => by
    unfold N_NARR at hidx
    simp only [bboMergeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega) hn

/-- Exact lockstep simulation of one `bbo_climb` merge iteration (`idx 93..156` → `93`)
    against `Scheme.bgsMergeEdgeM`. -/
theorem bboMergeEdge_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) (sp1 : Word)
    (hl : layer < 9) (hh : h ≤ 4) (hbn : 2 * base + 1 < 32)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (hsb : sigBase + 5 ≤ N_NARR)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 sigBase)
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
          tl < 32 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          sigBase + 5 ≤ N_NARR ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 6, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d))
    (hsb_eq : sigBase = narrEdge layer 0 := by rfl) :
    SimRun signImage s (bgsMergeEdgeM pos layer owner h base targetLeaf cw left right svL svR)
      (bboMergeMaxSteps h)
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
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
                NarrAt t (sigBase + (4 - h)) m ∧
                MemEqOutside (narrRange (sigBase + (4 - h)) :: bboMergeMem sp1 h) s t
              else
                res.2 = [] ∧ MemEqOutside (bboMergeMem sp1 h) s t) ∧
        cost.steps ≤ bboMergeMaxSteps h ∧
        cost.cycles ≤ bboMergeMaxCycles h ∧
        cost.blocks = bboMergeQueries h ∧
        cost.calls = bboMergeQueries h) := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  have hsp_hi0 : sp1.toNat ≤ MEMORY_BYTES := by omega
  have hcap_le : bgsCap (4 - h) ≤ 64 := le_trans (bgsCap_le_9 (4 - h)) (by decide)
  set idx := sigBase + (4 - h) with hidx_def
  have hidx_eq_edge : idx = narrEdge layer (4 - h) := by simp [idx, hsb_eq, narrEdge]
  have hidx180 : idx + 1 ≤ 180 := by unfold N_NARR at hsb; omega
  have htgt_pre : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl => tl < 32 ∧ s.getReg .x19 = BitVec.ofNat 64 tl := by
    cases targetLeaf with
    | none => exact htgt
    | some tl => rcases htgt with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  -- 1. PreLeft (`idx 93..113` → `SG_PC_bbo_call_edge`) + `bboCallEdge_spec`
  obtain ⟨kL, s1, hkL_le, hstL, hs1_pc, hs1_ra, hs1_7, hs1_26, hs1_27, hs1_14, hs1_15, hs1_16,
    hs1_sp56, hs1_sp64, hs1_sp72, hrL, hmL⟩ :=
    bboMergePreLeft_spec h base targetLeaf left right sp1 hh hbn hsp_al hsp_lo hsp_hi s hpc hsp
      hs8 hs9 ha4 ha5 ha6 htsk htgt_pre
  have hs1_sp : s1.getReg .x2 = sp1 := by rw [hrL .x2 (by decide), hsp]
  have hs1_cc : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) = BitVec.ofNat 8 (bgsCap (4 - h)) := by
    have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (4 - h)).toNat < sp1.toNat + 56 := by
      rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
    have hm_b : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) =
        s.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) := by
      unfold MachineState.getByte
      rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
    rw [hm_b]
    exact hccap (4 - h) (by omega)
  have hs1_save : match (generalizing := false) mergeSaveL h base targetLeaf cw with
      | none => s1.getReg .x27 ≠ BitVec.ofNat 64 (2 * base)
      | some v =>
          v ≤ bgsCap (4 - h) ∧ s1.getReg .x27 = BitVec.ofNat 64 (2 * base) ∧
          s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) = BitVec.ofNat 8 v ∧
          idx = narrEdge layer (4 - h) := by
    cases htl : targetLeaf with
    | none =>
      rw [htl] at hs1_27
      simp only [mergeSaveL, hs1_27, bboMergeS11]
      exact (bv_ofNat_ne_neg1 (by omega)).symm
    | some tl =>
      rw [htl] at htgt hs1_27
      rcases htgt with ⟨htl_lt, _, _, _, d, hcw, hdb, hdig⟩
      subst hcw
      have hdv : (d ⟨4 - h, by omega⟩).val ≤ bgsCap (4 - h) := hdb ⟨4 - h, by omega⟩
      by_cases hm : tl / 2 ^ h = 2 * base + 1
      · simp only [mergeSaveL, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hm, ↓reduceIte]
        have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base :=
          (sib_eq_even_iff _ _).mpr hm
        have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)).toNat < sp1.toNat + 56 := by
          rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
        have hm_b : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) =
            s.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) := by
          unfold MachineState.getByte
          rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
        exact ⟨hdv, by simp only [hs1_27, bboMergeS11, hsib], by rw [hm_b]; exact hdig (4 - h) (by omega), hidx_eq_edge⟩
      · simp only [mergeSaveL, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hm, ↓reduceIte]
        simp only [hs1_27, bboMergeS11]
        have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base :=
          fun h0 => hm ((sib_eq_even_iff _ _).mp h0)
        intro heq; apply hne_nat
        exact (bv_ofNat_eq_iff_small (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega) (by omega)).mp heq
  have hEGL := bboCallEdge_spec pos layer owner (4 - h) (2 * base) (bgsCap (4 - h)) idx
    (mergeSaveL h base targetLeaf cw) left (by omega) (by omega) (by omega) hcap_le s1 hs1_pc
    (by rw [hs1_sp]; exact hsp_al) (by rw [hs1_sp]; exact hsp_lo) (by rw [hs1_sp]; exact hsp_hi0)
    hs1_7 (by rw [hrL .x8 (by decide), hs0]) (by rw [hrL .x9 (by decide), hs1])
    (by rw [hrL .x20 (by decide), hs4, hsb_eq]) hs1_26 hs1_14 hs1_15 hs1_16 hs1_cc hs1_save
  have hRunL := SimRun.steps_then hstL hEGL
  unfold bgsMergeEdgeM
  change SimRun signImage s (do
    let gpL ← bgsGuardWithSave pos layer owner (4 - h) (2 * base) (bgsCap (4 - h))
      (mergeSaveL h base targetLeaf cw) left
    let gpR ← bgsGuardWithSave pos layer owner (4 - h) (2 * base + 1) (bgsCap (4 - h))
      (mergeSaveR h base targetLeaf cw) right
    let ans ← hQuery (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1)
    let root := ans
    match targetLeaf with
    | none => pure (root, [])
    | some tl =>
        if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
        else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
        else pure (root, [])) (bboMergeMaxSteps h) _
  refine (SimRun.bind
    (ideal₂ := fun gpL => do
      let gpR ← bgsGuardWithSave pos layer owner (4 - h) (2 * base + 1) (bgsCap (4 - h))
        (mergeSaveR h base targetLeaf cw) right
      let ans ← hQuery (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1)
      let root := ans
      match targetLeaf with
      | none => pure (root, [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
          else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
          else pure (root, []))
    (m₂ := 12 + (81 + 26 * bgsCap (4 - h)) + 57)
    (P₂ := fun _ gpL _ t res cRest =>
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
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
      cRest.steps ≤ 12 + (81 + 26 * bgsCap (4 - h)) + 57 ∧
      cRest.cycles ≤ 12 + (81 + 158 * bgsCap (4 - h)) + 189 ∧
      cRest.blocks = bgsCap (4 - h) + 1 ∧
      cRest.calls = bgsCap (4 - h) + 1)
    hRunL (fun u1 gpL _ ⟨cEGL, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hrEGL, hmEGL, _, _, _, _⟩, _, _⟩ _ => by
      have hu1_pc' : u1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) := by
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
      have hu1_dig : ∀ d, BgsDigitsAt s d → BgsDigitsAt u1 d := fun d hdig j hj => by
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
      -- 2. MidRight (`idx 113..125` → `SG_PC_bbo_call_edge`) + `bboCallEdge_spec`
      obtain ⟨u2, hstR, hu2_pc, hu2_ra, hu2_7, hu2_14, hu2_15, hu2_16, hu2_tsk, hrR, hmR⟩ :=
        bboMergeMidRight_spec h base gpL.1 right sp1 hh hbn hsp_al hsp_lo hsp_hi u1 hu1_pc'
          (by rw [hr_s_u1 .x2 (by decide), hsp])
          (by rw [hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
          (by rw [hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
          hu1_14 hu1_15 hu1_16
          ((hu1_sp_slot 56 (by simp)).trans hs1_sp56)
          ((hu1_sp_slot 64 (by simp)).trans hs1_sp64)
          ((hu1_sp_slot 72 (by simp)).trans hs1_sp72)
      have hu2_sp : u2.getReg .x2 = sp1 := by rw [hrR .x2 (by decide), hr_s_u1 .x2 (by decide), hsp]
      have hu2_cc : u2.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) = BitVec.ofNat 8 (bgsCap (4 - h)) := by
        have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (4 - h)).toNat < 0x1600 + 32 * h := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
        have hm_b : u2.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) =
            u1.getByte (ADDR_CCAP + BitVec.ofNat 64 (4 - h)) := by
          unfold MachineState.getByte
          rw [hmR _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
        rw [hm_b]
        exact hu1_ccap (4 - h) (by omega)
      have hu2_27 : u2.getReg .x27 = bboMergeS11 h targetLeaf := by
        rw [hrR .x27 (by decide), hrEGL .x27 (by decide), hs1_27]
      have hu2_save : match (generalizing := false) mergeSaveR h base targetLeaf cw with
          | none => u2.getReg .x27 ≠ BitVec.ofNat 64 (2 * base + 1)
          | some v =>
              v ≤ bgsCap (4 - h) ∧ u2.getReg .x27 = BitVec.ofNat 64 (2 * base + 1) ∧
              u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) = BitVec.ofNat 8 v ∧
              idx = narrEdge layer (4 - h) := by
        cases htl : targetLeaf with
        | none =>
          rw [htl] at hu2_27
          simp only [mergeSaveR, hu2_27, bboMergeS11]
          exact (bv_ofNat_ne_neg1 (by omega)).symm
        | some tl =>
          rw [htl] at htgt hu2_27
          rcases htgt with ⟨_, _, _, _, d, hcw, hdb, hdig⟩
          subst hcw
          have hdv : (d ⟨4 - h, by omega⟩).val ≤ bgsCap (4 - h) := hdb ⟨4 - h, by omega⟩
          by_cases hm : tl / 2 ^ h = 2 * base
          · simp only [mergeSaveR, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hm, ↓reduceIte]
            have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base + 1 :=
              (sib_eq_odd_iff _ _).mpr hm
            have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)).toNat < 0x1600 + 32 * h := by
              rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
            have hm_b : u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) =
                u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 (4 - h)) := by
              unfold MachineState.getByte
              rw [hmR _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
            exact ⟨hdv, by simp only [hu2_27, bboMergeS11, hsib],
              by rw [hm_b]; exact hu1_dig d hdig (4 - h) (by omega), hidx_eq_edge⟩
          · simp only [mergeSaveR, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hm, ↓reduceIte]
            simp only [hu2_27, bboMergeS11]
            have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base + 1 :=
              fun h0 => hm ((sib_eq_odd_iff _ _).mp h0)
            intro heq; apply hne_nat
            exact (bv_ofNat_eq_iff_small (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega) (by omega)).mp heq
      have hEGR := bboCallEdge_spec pos layer owner (4 - h) (2 * base + 1) (bgsCap (4 - h)) idx
        (mergeSaveR h base targetLeaf cw) right (by omega) (by omega) (by omega) hcap_le u2 hu2_pc
        (by rw [hu2_sp]; exact hsp_al) (by rw [hu2_sp]; exact hsp_lo) (by rw [hu2_sp]; exact hsp_hi0)
        hu2_7 (by rw [hrR .x8 (by decide), hr_s_u1 .x8 (by decide), hs0])
        (by rw [hrR .x9 (by decide), hr_s_u1 .x9 (by decide), hs1])
        (by rw [hrR .x20 (by decide), hr_s_u1 .x20 (by decide), hs4, hsb_eq])
        (by rw [hrR .x26 (by decide), hrEGL .x26 (by decide), hs1_26])
        hu2_14 hu2_15 hu2_16 hu2_cc hu2_save
      have hRunR := SimRun.steps_then hstR hEGR
      -- Inner bind after right guard → NodePack + NodeQueryRed
      refine (SimRun.bind
        (ideal₂ := fun gpR => do
          let ans ← hQuery (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1)
          let root := ans
          match targetLeaf with
          | none => pure (root, [])
          | some tl =>
              if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
              else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
              else pure (root, []))
        (m₂ := 57)
        (P₂ := fun _ gpR _ t res cN =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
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
          cN.steps = 57 ∧ cN.cycles ≤ 189 ∧ cN.blocks = 1 ∧ cN.calls = 1)
        hRunR (fun u3 gpR _ ⟨cEGR, ⟨hu3_pc, hu3_14, hu3_15, hu3_16, hrEGR, hmEGR, _, _, _, _⟩, _, _⟩ _ => by
          have hu3_pc' : u3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125) := by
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
          obtain ⟨u4, hstNP, hu4_pc, hu4_6, hu4_25, hqN, hrNP, hmNP⟩ :=
            bboMergeNodePack_spec pos layer owner h base gpL.1 gpR.1 hl hh hbn u3 hu3_pc'
              (by rw [hr_s_u3 .x8 (by decide), hs0])
              (by rw [hr_s_u3 .x9 (by decide), hs1])
              (by rw [hrEGR .x24 (by decide), hrR .x24 (by decide), hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
              (by rw [hrEGR .x25 (by decide), hrR .x25 (by decide), hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
              (by rw [hrEGR .x26 (by decide), hrR .x26 (by decide), hrEGL .x26 (by decide), hs1_26])
              hu3_14 hu3_15 hu3_16 hu3_tsk
          have hPostN := SimRun.steps_then hstNP (bboNodeQueryRed_spec
            (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1) (by rw [blocks_wireBgsNode])
            h hh u4 hu4_pc hu4_6
            (by rw [hrNP .x24 (by decide), hrEGR .x24 (by decide), hrR .x24 (by decide),
                    hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
            (by rw [hrNP .x26 (by decide), hrEGR .x26 (by decide), hrR .x26 (by decide),
                    hrEGL .x26 (by decide), hs1_26])
            hqN)
          let mkRes : BitVec 256 → BitVec 256 × List Node := fun ans =>
            let root := ans
            match (generalizing := false) targetLeaf with
            | none => (root, [])
            | some tl =>
                if tl / 2 ^ h = 2 * base then (root, (match gpR.2 with | some m => m :: svL | none => svL))
                else if tl / 2 ^ h = 2 * base + 1 then (root, (match gpL.2 with | some m => m :: svR | none => svR))
                else (root, [])
          have hmap_eq : (do
              let ans ← hQuery (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1)
              let root := ans
              match targetLeaf with
              | none => pure (root, [])
              | some tl =>
                  if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
                  else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
                  else pure (root, [])) =
              mkRes <$> hQuery (wireBgsNode pos 0 layer owner (4 - h) base gpL.1 gpR.1) := by
            rw [map_eq_pure_bind]
            congr 1; funext ans; dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          rw [hmap_eq]
          refine (SimRun.map mkRes hPostN).conseq (m₂ := 57) (by omega) ?_
          rintro t res cN ⟨ans, ⟨cRed, ⟨htpc, ht14, ht15, ht16, ht24, hrRed, hmRed,
            hRst, hRcy, hRbl, hRca⟩, _, rfl⟩, rfl⟩ _
          have hmem_u3_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u3 t := fun a ha => by
            rw [hmRed a ha, hmNP a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1040) (by simp))]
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
            hrNP.trans (c := bboMergeClob) hrRed (by decide) (by decide)
          have hres1 : (mkRes ans).1 = ans := by
            dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          refine ⟨htpc, by rw [hres1]; exact ht14, by rw [hres1]; exact ht15, by rw [hres1]; exact ht16,
            ht24, by rw [hrRed .x25 (by decide), hu4_25],
            hr_s_u3.trans hr_u3_t (fun _ h => h) (fun _ h => h), ?_,
            by simp [ExecCost.add, hRst],
            by simp [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *; omega,
            by simp [ExecCost.add, hRbl],
            by simp [ExecCost.add, hRca]⟩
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
                have hsR : mergeSaveR h base (some tl) (some d) = some (d ⟨4 - h, by omega⟩).val := by
                  simp only [mergeSaveR, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hLcase, ↓reduceIte]
                rw [htl, hcw, hsR] at hmEGR
                rcases hmEGR with ⟨m, hm_eq, hsig_u3, _⟩
                refine ⟨m, by simp only [mkRes, htl, hLcase, ↓reduceIte, hm_eq],
                  narr_keep_mm hsp_lo hh hidx_lt hmm_u3_t hsig_u3, hm_s_t⟩
              · -- tl / 2^h = 2 * base + 1 → saveL = some, saveR = none
                have hsL : mergeSaveL h base (some tl) (some d) = some (d ⟨4 - h, by omega⟩).val := by
                  simp only [mergeSaveL, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, hRcase, ↓reduceIte]
                have hnR : mergeSaveR h base (some tl) (some d) = none := by
                  simp only [mergeSaveR, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte,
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
                  (by simp only [mergeSaveL, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, htl, hcw, hn1, ↓reduceIte])
                  (by simp only [mergeSaveR, bgs_j_eq, show 4 - h < 6 by omega, ↓reduceDIte, htl, hcw, hn0, ↓reduceIte])⟩
          )).conseq (m₂ := 12 + (81 + 26 * bgsCap (4 - h)) + 57) (by omega) ?_
      rintro t res cRest ⟨u3, gpR, c1, c2, ⟨cEGR, ⟨_, _, _, _, _, _, hcR_st, hcR_cy, hcR_bl, hcR_ca⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, hcN_st, hcN_cy, hcN_bl, hcN_ca⟩, _, rfl⟩ _
      refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hcR_bl, hcN_bl, Nat.zero_add],
        by simp only [ExecCost.add, hcR_ca, hcN_ca, Nat.zero_add]⟩)).conseq (m₂ := bboMergeMaxSteps h) (by
    unfold bboMergeMaxSteps; omega) ?_
  rintro t res cost ⟨u1, gpL, c1, cRest, ⟨cEGL, ⟨_, _, _, _, _, _, hcL_st, hcL_cy, hcL_bl, hcL_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, hR_st, hR_cy, hR_bl, hR_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, by cases targetLeaf <;> exact hsig, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add, bboMergeMaxSteps]; omega
  · simp only [ExecCost.add, bboMergeMaxCycles]; omega
  · simp only [ExecCost.add, hcL_bl, hR_bl, bboMergeQueries]; omega
  · simp only [ExecCost.add, hcL_ca, hR_ca, bboMergeQueries]; omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge
