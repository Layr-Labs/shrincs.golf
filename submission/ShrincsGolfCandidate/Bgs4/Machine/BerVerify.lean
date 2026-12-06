import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

/-!
# `bgs_extract_ranks`, verify copy (`43` insns): `BerVerify.lean`

The verify image's `bgs_extract_ranks` derives `BGS_N5 = 2300^5` with three `mul` and `BGS_N4 = BGS_N5 / 2300`
with one `divu` (the sign copy, `CodebookHelpers.bgsExtractRanks_spec`, keeps the `53`-insn literal chains).
Same registers, memory footprint and result as `bgsExtractRanks_spec`; `164` steps / `236` cycles
(`-10` steps, `+2` cycles).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BerVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-- The `43` RV64IM instructions of `bgs_extract_ranks` in `verifyImage`. -/
def bgsExtractRanksCodeV : List (BitVec 32) := AutoLayout.VR_CODE_bgs_extract_ranks

set_option maxRecDepth 100000 in
theorem codeAt_bgsExtractRanksV_verify :
    CodeAt verifyImage AutoLayout.VR_PC_bgs_extract_ranks bgsExtractRanksCodeV :=
  AutoLayout.codeAt_VR_bgs_extract_ranks

private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

private theorem getHalfword_setPC (s : MachineState) (p a : Word) : (s.setPC p).getHalfword a = s.getHalfword a := rfl

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

private theorem accessValid_ranks_hw {idx : Nat} (hidx : idx < 9) :
    accessValid (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) 2 = true := by
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem ranks_addr_ne {a b : Nat} (ha : a < 9) (hb : b < 9) (hne : a ≠ b) :
    ADDR_RANKS + BitVec.ofNat 64 (2 * a) ≠ ADDR_RANKS + BitVec.ofNat 64 (2 * b) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1


private def brvBlkInit0 : List (BitVec 32) := (bgsExtractRanksCodeV.drop 0).take 13
private def brvBlkL0A   : List (BitVec 32) := (bgsExtractRanksCodeV.drop 13).take 3
private def brvBlkL0B   : List (BitVec 32) := (bgsExtractRanksCodeV.drop 17).take 3
private def brvBlkMid   : List (BitVec 32) := (bgsExtractRanksCodeV.drop 20).take 4
private def brvBlkL1A   : List (BitVec 32) := (bgsExtractRanksCodeV.drop 24).take 3
private def brvBlkL1B   : List (BitVec 32) := (bgsExtractRanksCodeV.drop 28).take 3

shrincs_block brvSymInit0 := symRun {} brvBlkInit0 0x1000#64 20
shrincs_block brvSymL0A   := symRun {} brvBlkL0A 0x1000#64 6
shrincs_block brvSymL0B   := symRun {} brvBlkL0B 0x1000#64 6
shrincs_block brvSymMid   := symRun {} brvBlkMid 0x1000#64 8
shrincs_block brvSymL1A   := symRun {} brvBlkL1A 0x1000#64 6
shrincs_block brvSymL1B   := symRun {} brvBlkL1B 0x1000#64 6

private theorem brvIndepInit0 : allPcIndep brvBlkInit0 = true := rfl
private theorem brvIndepL0A   : allPcIndep brvBlkL0A = true := rfl
private theorem brvIndepL0B   : allPcIndep brvBlkL0B = true := rfl
private theorem brvIndepMid   : allPcIndep brvBlkMid = true := rfl
private theorem brvIndepL1A   : allPcIndep brvBlkL1A = true := rfl
private theorem brvIndepL1B   : allPcIndep brvBlkL1B = true := rfl

private theorem brvPresInit0 : regFilePreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] brvSymInit0.res.st.regs = true := rfl
private theorem brvPresL0A   : regFilePreserved [.x11, .x31] brvSymL0A.res.st.regs = true := rfl
private theorem brvPresL0B   : regFilePreserved [.x7, .x29] brvSymL0B.res.st.regs = true := rfl
private theorem brvPresMid   : regFilePreserved [.x7, .x28, .x30] brvSymMid.res.st.regs = true := rfl
private theorem brvPresL1A   : regFilePreserved [.x11, .x31] brvSymL1A.res.st.regs = true := rfl
private theorem brvPresL1B   : regFilePreserved [.x7, .x29] brvSymL1B.res.st.regs = true := rfl

private theorem brvMemNilInit0 : brvSymInit0.res.st.mem = [] := rfl
private theorem brvMemNilL0A   : brvSymL0A.res.st.mem = [] := rfl
private theorem brvMemNilL0B   : brvSymL0B.res.st.mem = [] := rfl
private theorem brvMemNilMid   : brvSymMid.res.st.mem = [] := rfl
private theorem brvMemNilL1A   : brvSymL1A.res.st.mem = [] := rfl
private theorem brvMemNilL1B   : brvSymL1B.res.st.mem = [] := rfl

private theorem decode_sh_x11_x31_0 : decodeInstruction 0x01f59023#32 = some (.base (.SH .x11 .x31 0#12)) := rfl

private theorem setHalfword_ranks_mem (s : MachineState) {idx : Nat} (hidx : idx < 9) (h : BitVec 16) :
    MemEqOutside bgsExtractRanksMem s (s.setHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1330, 0x1348) (by simp [bgsExtractRanksMem])
  rw [heq, alignToDword_toNat, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bgs_n5_word : (0x00e4aa32d5acfc00#64 : Word) = BitVec.ofNat 64 BGS_N5 := by decide
private theorem bgs_np_word : (2300#64 : Word) = BitVec.ofNat 64 BGS_NP := by decide

/-- Generic `nIters`-iteration base-`BGS_NP` rank extraction loop (used identically for loops `0` (`5`) and `1` (`4`)). -/
private theorem brv_radix_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCodeV)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : bgsExtractRanksCodeV[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) brvBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) brvBlkL0B)
    (nIters N idxBase v : Nat) (hN : N < 2 ^ 64) (hv : v < N) (hnIters : 1 ≤ nIters)
    (hidxBase : idxBase + nIters ≤ 9) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = nIters → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_NP →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + nIters) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + nIters) ∧
        (∀ j < rem,
          (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k + j)))).toNat =
            (v / BGS_NP ^ (k + j)) % BGS_NP) ∧
        (∀ idx < idxBase + k,
          t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
            s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx))) ∧
        RegsPreserved [.x7, .x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hx7 hx10 hx29 hx30
    have hv64 : v < 2 ^ 64 := lt_trans hv hN
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. brvBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc brvSymL0A brvIndepL0A hsubA s hpc trivial
    set s1 := brvSymL0A.res.st.toState s
      (brvSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved brvPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil brvMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, brvSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, brvSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, brvSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
      rw [bv_ofNat_shl1_eq (by omega)]
    -- 2. sh x31, 0(x11) (1 step, 1 cyc)
    have hfetch_sh : fetch image s1 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode (loopOff + 3) 0x01f59023#32 hsh_code s1 hs1_pc, decode_sh_x11_x31_0]
    have hvalid_sh : accessValid (s1.getReg .x11 + signExtend12 0#12) 2 = true := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ranks_hw (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s2 := (s1.setHalfword (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 16)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x11, .x31] s s2 :=
      hregs1.trans ((setHalfword_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => by
      have h1 := setHalfword_ranks_mem s1 (idx := idxBase + k) (by omega) ((s1.getReg .x31).truncate 16) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (loopOff + 4)) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add,
          show 4 * (loopOff + 3) + 4 = 4 * (loopOff + 4) by omega]
    have hs2_hw_eq : (s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)))).toNat =
        (v / BGS_NP ^ k) % BGS_NP := by
      simp only [s2, getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsNP_pos) (by decide))]
    have hs2_hw_ne : ∀ idx < 9, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. brvBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc brvSymL0B brvIndepL0B hsubB s2 hs2_pc trivial
    set s3 := brvSymL0B.res.st.toState s2
      (brvSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved brvPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil brvMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + nIters) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, brvSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, brvSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + nIters)) =
        decide (idxBase + (k + 1) < idxBase + nIters) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, brvSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show ¬ (idxBase + (k + 1) < idxBase + nIters) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xc#64
        have hadd : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 7)) := by
          rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
              show 4 * (loopOff + 4) + 12 = 4 * (loopOff + 7) by omega]
        rwa [hadd] at hrel
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSh).trans hstB) rfl rfl, hs3_pc,
        by simpa [show idxBase + (k + 1) = idxBase + nIters by omega] using hs3_x29, ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
      · intro idx hidx
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * loopOff) := by
        simp only [s3, SymState.toState_pc, brvSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show idxBase + (k + 1) < idxBase + nIters by omega, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xfffffffffffffff0#64
        have hback : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xfffffffffffffff0#64 =
            BitVec.ofNat 64 (4 * loopOff) := by
          rw [show (0xfffffffffffffff0#64 : Word) = -BitVec.ofNat 64 16 by rfl, ← BitVec.sub_eq_add_neg]
          simpa [show 4 * (loopOff + 4) - 16 = 4 * loopOff by omega] using
            bv_ofNat_sub (a := 4 * (loopOff + 4)) (b := 16) (by omega) (by omega)
        simpa [hback] using hrel
      obtain ⟨t, hstTail, htpc, htx29, hthw, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc ((hregs3 .x6 (by decide)).trans hx6)
          hs3_x7 ((hregs3 .x10 (by decide)).trans hx10) hs3_x29 ((hregs3 .x30 (by decide)).trans hx30)
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail) (by simp only [brvSymL0A.res, brvSymL0B.res]; try omega) (by simp only [brvSymL0A.res, brvSymL0B.res]; try omega),
        htpc, htx29, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev (idxBase + k) (by omega)]
          unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
        | succ j' =>
          have h1 := hthw j' (by omega)
          rwa [show idxBase + (k + 1) + j' = idxBase + k + (j' + 1) by omega,
               show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)

/-! ### D180 select-table lookup loop `ber_m` (words `33..41`): `RANKS[i] ← d180Sel RANKS[i]`, `i = 8 .. 0` -/

private theorem d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private def brvBlkP  : List (BitVec 32) := (bgsExtractRanksCodeV.drop 31).take 2
private def brvBlkM1 : List (BitVec 32) := (bgsExtractRanksCodeV.drop 33).take 3
private def brvBlkM2 : List (BitVec 32) := (bgsExtractRanksCodeV.drop 37).take 2
private def brvBlkM3 : List (BitVec 32) := (bgsExtractRanksCodeV.drop 41).take 1
shrincs_block brvSymP := symRun {} brvBlkP 0x1000#64 4
shrincs_block brvSymM1 := symRun {} brvBlkM1 0x1000#64 4
shrincs_block brvSymM2 := symRun {} brvBlkM2 0x1000#64 4
shrincs_block brvSymM3 := symRun {} brvBlkM3 0x1000#64 4

private theorem brvIndepP : allPcIndep brvBlkP = true := rfl
private theorem brvPresP : regFilePreserved [.x13] brvSymP.res.st.regs = true := rfl
private theorem brvMemNilP : brvSymP.res.st.mem = [] := rfl
private theorem brvIndepM1 : allPcIndep brvBlkM1 = true := rfl
private theorem brvIndepM2 : allPcIndep brvBlkM2 = true := rfl
private theorem brvIndepM3 : allPcIndep brvBlkM3 = true := rfl
private theorem brvPresM1 : regFilePreserved [.x11, .x29] brvSymM1.res.st.regs = true := rfl
private theorem brvPresM2 : regFilePreserved [.x31] brvSymM2.res.st.regs = true := rfl
private theorem brvPresM3 : regFilePreserved [] brvSymM3.res.st.regs = true := rfl
private theorem brvMemNilM1 : brvSymM1.res.st.mem = [] := rfl
private theorem brvMemNilM2 : brvSymM2.res.st.mem = [] := rfl
private theorem brvMemNilM3 : brvSymM3.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem decode_lhu_x31_x31_0 : decodeInstruction 0x000fdf83#32 = some (.base (.LHU .x31 .x31 0#12)) := rfl

set_option maxRecDepth 4000 in
private theorem brv_m_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCodeV)
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) brvBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) brvBlkM2)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) brvBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 9, rk i < BGS_NP) :
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 9 →
      s.pc = base + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x13 = SEL_BASE →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 9 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      SelTableAt s →
      ∃ t : MachineState,
        Steps image s (9 * n) (9 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 42) ∧
        (∀ i < 9, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved [.x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  have hlhu1_code : bgsExtractRanksCodeV[36]? = some 0x0005df83#32 := rfl
  have hlhu2_code : bgsExtractRanksCodeV[39]? = some 0x000fdf83#32 := rfl
  have hsh_code : bgsExtractRanksCodeV[40]? = some 0x01f59023#32 := rfl
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn9 hpc hx6 hx13 hx29 hlo hhi hsel
    have hrkn : rk n < BGS_NP := hrk n (by omega)
    have hrkn' : rk n < 2300 := by unfold BGS_NP at hrkn; exact hrkn
    -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
    have hst1 := symRun_reloc brvSymM1 brvIndepM1 hsubM1 s hpc trivial
    set s1 := brvSymM1.res.st.toState s (brvSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil brvMemNilM1 s _
    have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved brvPresM1 s _
    have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [s1, SymState.toState_pc, brvSymM1.res, E.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 0xc#64
      rwa [show BitVec.ofNat 64 (4 * 33) + 0xc#64 = BitVec.ofNat 64 (4 * 36) by decide] at hrel
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
      simp only [s1, SymState.toState_getReg, brvSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s1, SymState.toState_getReg, brvSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
      congr 2; omega
    -- 2. lhu x31, 0(x11) (1 step): x31 := rk n
    have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 36 _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
    have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
    set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
    have hregs2 : RegsPreserved [.x11, .x29, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (clob := [.x11, .x29, .x31]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (by simp) (by simp)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 37) := by
      change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (rk n) := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hlo n (by omega)
      unfold MachineState.getHalfword at this ⊢; rw [hmem1]; exact this
    have hs2_x11 : s2.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 .x11 _ (by decide)]
      exact hs1_x11
    -- 3. M2 (2 steps): x31 := (x31 <<< 1) + x13 = SEL_BASE + 2 rk n
    have hst3 := symRun_reloc brvSymM2 brvIndepM2 hsubM2 s2 hs2_pc trivial
    set s3 := brvSymM2.res.st.toState s2 (brvSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil brvMemNilM2 s2 _ a).trans (hmem2 a)
    have hregs3 : RegsPreserved [.x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved brvPresM2 s2 _) (fun _ h => h) (by decide)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 39) := by
      simp only [s3, SymState.toState_pc, brvSymM2.res, E.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 0x8#64
      rwa [show BitVec.ofNat 64 (4 * 37) + 0x8#64 = BitVec.ofNat 64 (4 * 39) by decide] at hrel
    have hs3_x31 : s3.getReg .x31 = SEL_BASE + BitVec.ofNat 64 (2 * rk n) := by
      have hx13' : s2.getReg .x13 = SEL_BASE := (hregs2 .x13 (by decide)).trans hx13
      simp only [s3, SymState.toState_getReg, brvSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31, hx13']
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl (rk n) 1, BitVec.add_comm]
      congr 2; omega
    have hs3_x11 : s3.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) :=
      (SymState.regsPreserved brvPresM2 s2 _ .x11 (by decide)).trans hs2_x11
    -- 4. lhu x31, 0(x31) (1 step): x31 := d180Sel (rk n)
    have hf_lhu2 : fetch image s3 = some (.base (.LHU .x31 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 39 _ hlhu2_code s3 hs3_pc, decode_lhu_x31_x31_0]
    have haddr3 : s3.getReg .x31 + signExtend12 0#12 = SEL_BASE + BitVec.ofNat 64 (2 * rk n) := by
      rw [hs3_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst4 := Steps.of_lhu hf_lhu2 (by
      rw [haddr3]
      exact accessValid_of_nat _ 2
        (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; simp [MEMORY_BYTES]; omega)
        (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega))
    set s4 := (s3.setReg .x31 ((s3.getHalfword (s3.getReg .x31 + signExtend12 0#12)).zeroExtend 64)).setPC (s3.pc + 4#64)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by
      simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem3 a
    have hregs4 : RegsPreserved [.x11, .x29, .x31] s s4 :=
      hregs3.trans ((setReg_regsPreserved (clob := [.x11, .x29, .x31]) (by decide) s3 _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
      change s3.pc + 4#64 = _; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hsel3 : SelTableAt s3 := hsel.of_getMem_eq fun a _ => hmem3 a
    have hs4_x31 : s4.getReg .x31 = BitVec.ofNat 64 (d180Sel (rk n)) := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr3]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, SelTableAt.getHalfword_sel hsel3 (rk n) hrkn,
        bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]
    have hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x31 .x11 _ (by decide)]
      exact hs3_x11
    -- 5. sh x31, 0(x11) (1 step): RANKS[n] := d180Sel (rk n)
    have hf_sh : fetch image s4 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 40 _ hsh_code s4 hs4_pc, decode_sh_x11_x31_0]
    have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
    set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x31).truncate 16)).setPC
      (s4.pc + 4#64)
    have hregs5 : RegsPreserved [.x11, .x29, .x31] s s5 :=
      hregs4.trans ((setHalfword_regsPreserved [] s4 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem5 : MemEqOutside bgsExtractRanksMem s s5 := fun a ha => by
      have h1 := setHalfword_ranks_mem s4 (idx := n) (by omega) ((s4.getReg .x31).truncate 16) a ha
      simp only [s5, MachineState.getMem_setPC, haddr4]
      exact h1.trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 41) := by
      change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_hw : ∀ i < 9, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
      intro i hi
      simp only [s5, getHalfword_setPC, haddr4]
      by_cases hin : i = n
      · subst hin
        rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x31, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
      · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
          (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (ranks_addr_ne hi (by omega) hin)]
        unfold MachineState.getHalfword; rw [hmem4]
    have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n := by
      simp only [s4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x31 .x29 _ (by decide)]
      refine (SymState.regsPreserved brvPresM2 s2 _ .x29 (by decide)).trans ?_
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 .x29 _ (by decide)]
      exact hs1_x29
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
      have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
        ((s4.getReg .x31).truncate 16)) .x29 (by simp)
      simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
    have hst_pre : Steps image s 8 8 s5 :=
      Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl
    -- 6. M3 (1 step): bnez x29, ber_m
    have hst6 := symRun_reloc brvSymM3 brvIndepM3 hsubM3 s5 hs5_pc trivial
    set s6 := brvSymM3.res.st.toState s5 (brvSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
    have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil brvMemNilM3 s5 _
    have hregs6 : RegsPreserved [.x11, .x29, .x31] s s6 :=
      hregs5.trans (SymState.regsPreserved brvPresM3 s5 _) (fun _ h => h) (by decide)
    have hmem6 : MemEqOutside bgsExtractRanksMem s s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
    have hs6_hw : ∀ i < 9, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
      intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
    cases n with
    | zero =>
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 42) := by
        simp only [s6, SymState.toState_pc, brvSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29]
        simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 0x4#64
      refine ⟨s6, Steps.of_eq (hst_pre.trans hst6) rfl rfl, hs6_pc, ?_, hregs6, hmem6⟩
      intro i hi
      rw [hs6_hw i hi]
      split_ifs with hin
      · subst hin; rfl
      · exact hhi i (by omega) hi
    | succ n' =>
      have hne0 : (BitVec.ofNat 64 (n' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 33) := by
        simp only [s6, SymState.toState_pc, brvSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hne0, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 41)) 0xffffffffffffffe0#64
        rw [show BitVec.ofNat 64 (4 * 41) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (4 * 33) by decide] at hrel
        exact hrel
      have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 (n' + 1) :=
        (SymState.regsPreserved brvPresM3 s5 _ .x29 (by decide)).trans hs5_x29
      obtain ⟨t, hst', htpc, htw, hregs', hmem'⟩ :=
        ih s6 (by omega) (by omega) hs6_pc ((hregs6 .x6 (by decide)).trans hx6)
          ((hregs6 .x13 (by decide)).trans hx13) hs6_x29
          (fun i hi => by rw [hs6_hw i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hs6_hw i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (hsel.of_memEqOutside hmem6 (by
            intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng
            unfold SEL_LO; decide))
      refine ⟨t, Steps.of_eq ((hst_pre.trans hst6).trans hst') (by simp only [brvSymM3.res]; omega)
          (by simp only [brvSymM3.res]; omega), htpc, htw,
        hregs6.trans hregs' (fun _ h => h) (fun _ h => h), hmem6.trans hmem'⟩

/-- Verified relocatable RV64IM specification for the `43`-insn verify copy of `bgs_extract_ranks`: writes the `9` rank
    indices `k_s` (base-`2300` digits of `W2 mod 2300^5` (`0..4`) and `W3 mod 2300^4` (`5..8`)) as `u16` to
    `ADDR_RANKS + 2s`, then replaces each by its D180 select-table entry `d180Sel k_s = (d180SelFin k_s).val`
    (`lhu` at `SEL_BASE + 2 k_s`), so `RANKS[s]` is the `bgsUnrank` rank of `d180Unrank k_s`. No rejection,
    no return value (`a0` is clobbered). Exactly `164` steps and `236` cycles (`20` `remu`/`divu`, `3` `mul`;
    `BGS_N5 = 2300^5` by `mul`, `BGS_N4 = BGS_N5 / 2300` by `divu`). -/
theorem bgsExtractRanksV_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCodeV)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 164 236 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hsh0_code : bgsExtractRanksCodeV[16]? = some 0x01f59023#32 := rfl
  have hsh1_code : bgsExtractRanksCodeV[27]? = some 0x01f59023#32 := rfl
  have hret_code : bgsExtractRanksCodeV[42]? = some 0x00008067#32 := rfl
  have hsubInit0 : CodeAt image base brvBlkInit0 := by simpa [brvBlkInit0] using CodeAt.sub hcode 0 13 (by decide)
  have hsubL0A   : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) brvBlkL0A := CodeAt.sub hcode 13 3 (by decide)
  have hsubL0B   : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) brvBlkL0B := CodeAt.sub hcode 17 3 (by decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) brvBlkMid := CodeAt.sub hcode 20 4 (by decide)
  have hsubL1A   : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) brvBlkL0A := by
    rw [show brvBlkL0A = brvBlkL1A from rfl]; exact CodeAt.sub hcode 24 3 (by decide)
  have hsubL1B   : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) brvBlkL0B := by
    rw [show brvBlkL0B = brvBlkL1B from rfl]; exact CodeAt.sub hcode 28 3 (by decide)
  have hsubP     : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) brvBlkP := CodeAt.sub hcode 31 2 (by decide)
  have hsubM1    : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) brvBlkM1 := CodeAt.sub hcode 33 3 (by decide)
  have hsubM2    : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) brvBlkM2 := CodeAt.sub hcode 37 2 (by decide)
  have hsubM3    : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) brvBlkM3 := CodeAt.sub hcode 41 1 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. brvBlkInit0 (13 steps): t0 = DIG, t1 = RANKS, a0 = 2300, t3 = 2300^5, t2 = W2 mod t3
  have hobl0 : brvSymInit0.res.obligs s := by simp [Result.obligs, brvSymInit0.res, Oblig.all]
  have hstInit0 := symRun_reloc brvSymInit0 brvIndepInit0 hsubInit0 s hpc hobl0
  set s1 := brvSymInit0.res.st.toState s (brvSymInit0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s s1 :=
    SymState.regsPreserved brvPresInit0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil brvMemNilInit0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [s1, SymState.toState_pc, brvSymInit0.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x34#64
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 BGS_N5 := by
    simp only [s1, SymState.toState_getReg, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval]
    decide
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 BGS_NP := by
    simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, bgs_np_word]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (((hMsgW2 ans).toNat % BGS_N5) / BGS_NP ^ 0) := by
    have e : s1.getReg .x7 = rv64_remu (hMsgW2 ans) (s1.getReg .x28) := by
      simp only [s1, SymState.toState_getReg, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hm2']
    rw [e, hs1_x28, pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW2 ans = BitVec.ofNat 64 (hMsgW2 ans).toNat by simp]
    exact rv64_remu_ofNat _ _ (hMsgW2 ans).isLt bgsN5_pos (by decide)
  -- 2. Loop 0 (35 steps, 65 cyc)
  obtain ⟨s2, hstL0, hs2_pc, hs2_x29, hhw0, _, hregsL0, hmemL0⟩ :=
    brv_radix_loop hcode 13 (by decide) hsh0_code hsubL0A hsubL0B 5 BGS_N5 0 ((hMsgW2 ans).toNat % BGS_N5)
      (by decide) (Nat.mod_lt _ bgsN5_pos) (by decide) (by decide) 5 0 s1 rfl (by decide) hs1_pc
      (by simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS])
      hs1_x7
      hs1_x10
      (by simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsExtractRanksClob s s2 :=
    hregs1.trans hregsL0 (by decide) (by decide)
  have hmem2 : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => (hmemL0 a ha).trans (hmem1 a)
  have hs2_x5 : s2.getReg .x5 = 0x1240#64 :=
    (hregsL0 .x5 (by decide)).trans (by simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hs2_m3 : s2.getMem (0x1240#64 + 24#64) = hMsgW3 ans := by
    rw [hmem2 (0x1240#64 + 24#64) (by
      intro r hr; simp only [bgsExtractRanksMem, List.mem_singleton] at hr; subst hr
      left; decide)]
    exact hm3'
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 BGS_N5 := (hregsL0 .x28 (by decide)).trans hs1_x28
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregsL0 .x10 (by decide)).trans hs1_x10
  -- 3. brvBlkMid (4 steps): t2 = W3, t3 = t3 / 2300 = 2300^4, t2 = W3 mod t3, t5 = 9
  have hoblMid : brvSymMid.res.obligs s2 := by
    simp only [Result.obligs, brvSymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
    decide
  have hstMid := symRun_reloc brvSymMid brvIndepMid hsubMid s2 hs2_pc hoblMid
  set s3 := brvSymMid.res.st.toState s2
    (brvSymMid.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have hregs3 : RegsPreserved bgsExtractRanksClob s s3 :=
    hregs2.trans (SymState.regsPreserved brvPresMid s2 _) (fun _ h => h) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil brvMemNilMid s2 _
  have hmem3 : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [s3, SymState.toState_pc, brvSymMid.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x10#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (((hMsgW3 ans).toNat % BGS_N4) / BGS_NP ^ 0) := by
    have e : s3.getReg .x7 = rv64_remu (hMsgW3 ans) (rv64_divu (s2.getReg .x28) (s2.getReg .x10)) := by
      simp only [s3, SymState.toState_getReg, brvSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hs2_x5, hs2_m3]
    rw [e, hs2_x28, hs2_x10, rv64_divu_ofNat _ _ (by decide) bgsNP_pos (by decide), pow_zero, Nat.div_one,
      show BGS_N5 / BGS_NP = BGS_N4 by decide]
    conv_lhs => rw [show hMsgW3 ans = BitVec.ofNat 64 (hMsgW3 ans).toNat by simp]
    exact rv64_remu_ofNat _ _ (hMsgW3 ans).isLt bgsN4_pos (by decide)
  have hs3_x6 : s3.getReg .x6 = ADDR_RANKS :=
    (SymState.regsPreserved brvPresMid s2 _ .x6 (by decide)).trans
      ((hregsL0 .x6 (by decide)).trans (by simp [s1, brvSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS]))
  -- 4. Loop 1 (28 steps, 52 cyc)
  obtain ⟨s4, hstL1, hs4_pc, hs4_x29, hhw1, hprev1, hregsL1, hmemL1⟩ :=
    brv_radix_loop hcode 24 (by decide) hsh1_code hsubL1A hsubL1B 4 BGS_N4 5 ((hMsgW3 ans).toNat % BGS_N4)
      (by decide) (Nat.mod_lt _ bgsN4_pos) (by decide) (by decide) 4 0 s3 rfl (by decide) hs3_pc hs3_x6
      hs3_x7
      ((SymState.regsPreserved brvPresMid s2 _ .x10 (by decide)).trans hs2_x10)
      ((SymState.regsPreserved brvPresMid s2 _ .x29 (by decide)).trans hs2_x29)
      (by simp [s3, brvSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs4 : RegsPreserved bgsExtractRanksClob s s4 :=
    hregs3.trans hregsL1 (fun _ h => h) (by decide)
  have hmem4 : MemEqOutside bgsExtractRanksMem s s4 := hmem3.trans hmemL1
  have hranks4 : ∀ idx : Fin BGS_R,
      (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val := by
    intro idx
    have hidx9 : idx.val < 9 := idx.isLt
    unfold extractRank
    by_cases h5 : idx.val < 5
    · simp only [h5, ↓reduceIte]
      rw [hprev1 idx.val (by omega)]
      have hget3 : s3.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) =
          s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) := by
        unfold MachineState.getHalfword; rw [hmem3_eq]
      rw [hget3]
      simpa [Nat.zero_add] using hhw0 idx.val h5
    · simp only [h5, ↓reduceIte]
      have h1 := hhw1 (idx.val - 5) (by omega)
      simpa [show 5 + 0 + (idx.val - 5) = idx.val by omega] using h1
  -- 5. brvBlkP (2 steps): x13 := SEL_BASE
  have hstP := symRun_reloc brvSymP brvIndepP hsubP s4 hs4_pc trivial
  set s5 := brvSymP.res.st.toState s4 (brvSymP.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil brvMemNilP s4 _
  have hregs5 : RegsPreserved bgsExtractRanksClob s s5 :=
    hregs4.trans (SymState.regsPreserved brvPresP s4 _) (fun _ h => h) (by decide)
  have hmem5 : MemEqOutside bgsExtractRanksMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4 a ha)
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 33) := by
    simp only [s5, SymState.toState_pc, brvSymP.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 0x8#64
  have hs5_x13 : s5.getReg .x13 = SEL_BASE := by simp [s5, brvSymP.res, RegFile.get, E.eval, SEL_BASE]
  have hs5_x6 : s5.getReg .x6 = ADDR_RANKS :=
    (SymState.regsPreserved brvPresP s4 _ .x6 (by decide)).trans ((hregsL1 .x6 (by decide)).trans hs3_x6)
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 9 :=
    (SymState.regsPreserved brvPresP s4 _ .x29 (by decide)).trans hs4_x29
  have hrk : ∀ i < 9, extractRankNat ans i < BGS_NP := fun i hi => by
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]; exact (extractRank ans _).isLt
  have hhw5 : ∀ i < 9, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i := by
    intro i hi
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]
    unfold MachineState.getHalfword; rw [hmem5_eq]
    exact hranks4 ⟨i, by unfold BGS_R; omega⟩
  have hsel5 : SelTableAt s5 := hsel.of_memEqOutside hmem5 (by
    intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng; unfold SEL_LO; decide)
  -- 6. Select-table lookup loop (81 steps = cycles)
  obtain ⟨t6, hstM, ht6pc, ht6hw, hregsM, hmemM⟩ :=
    brv_m_loop hcode hsubM1 hsubM2 hsubM3 (extractRankNat ans) hrk 9 s5
      (by decide) le_rfl hs5_pc hs5_x6 hs5_x13 hs5_x29 hhw5 (fun i h1 h2 => by omega) hsel5
  -- 7. ret
  have hstRet := Steps.of_ret hcode 42 hret_code t6 ht6pc
  refine ⟨t6.setPC (t6.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hstInit0.trans hstL0).trans hstMid).trans hstL1).trans hstP).trans hstM).trans hstRet)
      (by simp only [brvSymInit0.res, brvSymMid.res, brvSymP.res])
      (by simp only [brvSymInit0.res, brvSymMid.res, brvSymP.res]),
    by change t6.getReg .x1 &&& ~~~1#64 = _; rw [hregsM .x1 (by decide), hregs5 .x1 (by decide)], ?_,
    (hregs5.trans hregsM (fun _ h => h) (by decide)).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemM a ha).trans (hmem5 a ha)⟩
  intro idx
  rw [getHalfword_setPC, ht6hw idx.val idx.isLt]
  unfold extractRankNat; rw [dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _

end ShrincsGolfCandidate.Bgs4.Machine.BerVerify
