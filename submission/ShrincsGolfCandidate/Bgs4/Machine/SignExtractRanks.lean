import ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.GammaSelectSign
import ShrincsGolfCandidate.Bgs4.D180GammaSign

namespace ShrincsGolfCandidate.Bgs4.Machine.SignExtractRanks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers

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

private theorem accessValid_ranks_hw {idx : Nat} (hidx : idx < 8) :
    accessValid (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) 2 = true := by
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem ranks_addr_ne {a b : Nat} (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    ADDR_RANKS + BitVec.ofNat 64 (2 * a) ≠ ADDR_RANKS + BitVec.ofNat 64 (2 * b) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem decode_sh_x11_x31_0 : decodeInstruction 0x01f59023#32 = some (.base (.SH .x11 .x31 0#12)) := rfl

private theorem setHalfword_ranks_mem (s : MachineState) {idx : Nat} (hidx : idx < 8) (h : BitVec 16) :
    MemEqOutside bgsExtractRanksMem s (s.setHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1330, 0x1340) (by simp [bgsExtractRanksMem])
  rw [heq, alignToDword_toNat, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega


private def berBlkL0A : List (BitVec 32) := (bgsExtractRanksSignCode.drop 6).take 3
private def berBlkL0B : List (BitVec 32) := (bgsExtractRanksSignCode.drop 10).take 3

shrincs_block berSymL0A := symRun {} berBlkL0A 0x1000#64 4
shrincs_block berSymL0B := symRun {} berBlkL0B 0x1000#64 4

private theorem berIndepL0A : allPcIndep berBlkL0A = true := rfl
private theorem berIndepL0B : allPcIndep berBlkL0B = true := rfl
private theorem berPresL0A : regFilePreserved [.x11, .x31] berSymL0A.res.st.regs = true := rfl
private theorem berPresL0B : regFilePreserved [.x7, .x29] berSymL0B.res.st.regs = true := rfl
private theorem berMemNilL0A : berSymL0A.res.st.mem = [] := rfl
private theorem berMemNilL0B : berSymL0B.res.st.mem = [] := rfl

/-- Generic 4-iteration base-`BGS_NP` rank extraction loop (used identically for loops 0 and 1). -/
private theorem ber_radix_loop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : code[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) berBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) berBlkL0B)
    (idxBase v : Nat) (hv64 : v < 2 ^ 64) (hidxBase : idxBase + 4 ≤ 8) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 4 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_NP →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + 4) ∧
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
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. berBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc berSymL0A berIndepL0A hsubA s hpc trivial
    set s1 := berSymL0A.res.st.toState s
      (berSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved berPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, berSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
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
    have hs2_hw_ne : ∀ idx < 8, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. berBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc berSymL0B berIndepL0B hsubB s2 hs2_pc trivial
    set s3 := berSymL0B.res.st.toState s2
      (berSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + 4)) =
        decide (idxBase + (k + 1) < idxBase + 4) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show ¬ (idxBase + (k + 1) < idxBase + 4) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xc#64
        have hadd : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 7)) := by
          rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
              show 4 * (loopOff + 4) + 12 = 4 * (loopOff + 7) by omega]
        rwa [hadd] at hrel
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSh).trans hstB) rfl rfl, hs3_pc,
        by simpa [show idxBase + (k + 1) = idxBase + 4 by omega] using hs3_x29, ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
      · intro idx hidx
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * loopOff) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show idxBase + (k + 1) < idxBase + 4 by omega, decide_true, ↓reduceIte]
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
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail) (by simp only [berSymL0A.res, berSymL0B.res]; try omega) (by simp only [berSymL0A.res, berSymL0B.res]; try omega),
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

/-! ### D180 select-table lookup loop `ber_m` (words `22..32`): `RANKS[i] ← d180Sel RANKS[i]`, `i = 7 .. 0` -/

private theorem d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private def berBlkM1 : List (BitVec 32) := (bgsExtractRanksSignCode.drop 22).take 3
private def berBlkM3 : List (BitVec 32) := (bgsExtractRanksSignCode.drop 32).take 1
shrincs_block berSymM1 := symRun {} berBlkM1 0x1000#64 4
shrincs_block berSymM3 := symRun {} berBlkM3 0x1000#64 4

private theorem berIndepM1 : allPcIndep berBlkM1 = true := rfl
private theorem berIndepM3 : allPcIndep berBlkM3 = true := rfl
private theorem berPresM1 : regFilePreserved [.x11, .x29] berSymM1.res.st.regs = true := rfl
private theorem berPresM3 : regFilePreserved [] berSymM3.res.st.regs = true := rfl
private theorem berMemNilM1 : berSymM1.res.st.mem = [] := rfl
private theorem berMemNilM3 : berSymM3.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem decode_sh_x11_x7_0 : decodeInstruction 0x00759023#32 = some (.base (.SH .x11 .x7 0#12)) := rfl

private theorem jal_x5 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]

private abbrev selectLookupClob : List Reg := [.x5, .x11, .x29] ++ GammaSelectSign.Clob

def SIGN_RANK_LOOKUP_MAX : Nat := 12 + gammaSignMaxGapCycles

def SIGN_EXTRACT_STEPS : Nat := 65 + 8 * SIGN_RANK_LOOKUP_MAX

def SIGN_EXTRACT_CYCLES : Nat := 113 + 8 * SIGN_RANK_LOOKUP_MAX

private theorem alignedReturn (base : Word) (hal : base.toNat % 4 = 0) :
    (base + 124#64) &&& ~~~1#64 = base + 124#64 := by
  let x := base + 124#64
  have ha : x.toNat % 2 = 0 := by
    change ((base + 124#64).toNat) % 2 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 124) % 2 ^ 64) % 2 = 0
    omega
  have hb : x &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans ha
  change x &&& ~~~1#64 = x
  calc
    x &&& ~~~1#64 = (x &&& ~~~1#64) ||| (x &&& 1#64) := by rw [hb, BitVec.or_zero]
    _ = x := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem rankSlotAddress {image : Image} {base : Word}
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkM1)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 22))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved [.x11, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
  have hst1 := symRun_reloc berSymM1 berIndepM1 hsubM1 s hpc trivial
  set s1 := berSymM1.res.st.toState s (berSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilM1 s s1.pc
  have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved berPresM1 s s1.pc
  have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s1, SymState.toState_pc, berSymM1.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0xc#64
    rwa [show BitVec.ofNat 64 (4 * 22) + 0xc#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
  have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
    congr 2; omega
  have hs : Steps image s 3 3 s1 := hst1
  exact ⟨s1, hs, hs1_pc, hs1_x11, hs1_x29, hregs1, hmem1⟩

private theorem rankSlotLoad {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hlhu1_code : code[25]? = some 0x0005df83#32)
    (n k : Nat) (s1 : MachineState) (hn : n < 8) (hk : k < 5352)
    (hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 25))
    (hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hw : (s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s1 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
      t.getReg .x31 = BitVec.ofNat 64 k ∧ RegsPreserved [.x31] s1 t ∧
      (∀ a, t.getMem a = s1.getMem a) := by
  -- 2. lhu x31, 0(x11) (1 step): x31 := k
  have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
    rw [CodeAt.fetch_at hcode 25 _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
  have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
  set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hregs2 : RegsPreserved [.x31] s1 s2 := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 r _
        (Ne.symm (by simpa using hr))]
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 26) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (k) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact hw
  exact ⟨s2, hst2, hs2_pc, hs2_x31, hregs2, hmem2⟩

private theorem storeSelectedRank {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hsh_code : code[31]? = some 0x00759023#32)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) berBlkM3)
    (n k : Nat) (s4 : MachineState) (hn : n < 8)
    (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31))
    (hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k))
    (hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s4 2 2 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved [] s4 t ∧ MemEqOutside bgsExtractRanksMem s4 t := by
  -- 5. Store the selected rank in its original slot.
  have hf_sh : fetch image s4 = some (.base (.SH .x11 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 31 _ hsh_code s4 hs4_pc, decode_sh_x11_x7_0]
  have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
  set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x7).truncate 16)).setPC
    (s4.pc + 4#64)
  have hregs5 : RegsPreserved [] s4 s5 :=
    (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)).trans (setPC_regsPreserved [] _ _) (by simp) (by simp)
  have hmem5 : MemEqOutside bgsExtractRanksMem s4 s5 := fun a ha => by
    simp only [s5, MachineState.getMem_setPC, haddr4]
    exact setHalfword_ranks_mem s4 (idx := n) hn ((s4.getReg .x7).truncate 16) a ha
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 32) := by
    change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi
    simp only [s5, getHalfword_setPC, haddr4]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x7, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
    · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hi (by omega) hin)]
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
    have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)) .x29 (by simp)
    simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
  -- 6. M3 (1 step): bnez x29, ber_m
  have hst6 : Steps image s5 1 1 _ := symRun_reloc berSymM3 berIndepM3 hsubM3 s5 hs5_pc trivial
  set s6 := berSymM3.res.st.toState s5 (berSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
  have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil berMemNilM3 s5 _
  have hbranchRegs : RegsPreserved [] s5 s6 := SymState.regsPreserved berPresM3 s5 _
  have hregs6 : RegsPreserved [] s4 s6 :=
    hregs5.trans hbranchRegs (fun _ h => h) (by simp)
  have hmem6 : MemEqOutside bgsExtractRanksMem s4 s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
  have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 n :=
    (hbranchRegs .x29 (by simp)).trans hs5_x29
  have hpc6 : s6.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) := by
    by_cases hz : n = 0
    · have hzero : (BitVec.ofNat 64 n != 0#64) = false := by rw [hz] <;> decide
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hzero, hz, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 0x4#64
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have hh := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hz hh
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hz, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 0xffffffffffffffd8#64
  have hstep6 : Steps image s5 1 1 s6 := hst6
  have hrun : Steps image s4 2 2 s6 := hst5.trans hstep6
  exact ⟨s6, hrun, hpc6, hs6_x29, hs6_hw, hregs6, hmem6⟩

private def RankIteration (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
  ∀ (n : Nat) (s : MachineState), n < 8 →
    s.pc = base + BitVec.ofNat 64 (4 * 22) →
    s.getReg .x6 = ADDR_RANKS → s.getReg .x2 = stack →
    s.getReg .x29 = BitVec.ofNat 64 (n + 1) →
    (∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
    Table s →
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ lookupMax ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t

private def RankLoop (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x2 = stack →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      Table s →
      ∃ (t : MachineState) (cost : Nat),
        Steps image s cost cost t ∧ cost ≤ n * lookupMax ∧
        t.pc = base + BitVec.ofNat 64 (4 * 33) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved selectLookupClob s t ∧
        MemEqOutside bgsExtractRanksMem s t

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_loop {image : Image} {base stack : Word} {Table : MachineState → Prop}
    {lookupMax : Nat} {rk : Nat → Nat}
    (one : RankIteration image base stack Table lookupMax rk)
    (tableFrame : ∀ {s t}, Table s → MemEqOutside bgsExtractRanksMem s t → Table t) :
    RankLoop image base stack Table lookupMax rk := by
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hsp hx29 hlo hhi hsel
    obtain ⟨u, cost, hs, hc, hpcu, hcnt, hslots, hregs, hmem⟩ :=
      one n s (by omega) hpc hx6 hsp hx29 hlo hsel
    by_cases hz : n = 0
    · subst n
      refine ⟨u, cost, hs, by simpa only [Nat.zero_add, Nat.one_mul] using hc,
        by simpa using hpcu, ?_, hregs, hmem⟩
      intro i hi
      rw [hslots i hi]
      split_ifs with h
      · subst i; rfl
      · exact hhi i (by omega) hi
    · obtain ⟨t, tail, hst, htail, htpc, htw, hregs', hmem'⟩ :=
        ih u (by omega) (by omega) (by simpa only [hz, if_false] using hpcu)
          ((hregs .x6 (by decide)).trans hx6) ((hregs .x2 (by decide)).trans hsp) hcnt
          (fun i hi => by rw [hslots i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hslots i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (tableFrame hsel hmem)
      exact ⟨t, cost + tail, hs.trans hst, by rw [Nat.succ_mul]; omega, htpc, htw,
        hregs.trans hregs' (fun _ h => h) (fun _ h => h), hmem.trans hmem'⟩


private theorem signSelFrame {s t : MachineState} (tab : SignTableAt s)
    (mem : MemEqOutside bgsExtractRanksMem s t) : SignTableAt t :=
  tab.of_memEqOutside mem (by
    intro rng hrng
    simp only [bgsExtractRanksMem, List.mem_singleton] at hrng
    subst rng
    decide)

private def berBlkSignInit : List (BitVec 32) := (bgsExtractRanksSignCode.drop 26).take 4
shrincs_block berSymSignInit := symRun {} berBlkSignInit 0x1000#64 5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem callSignSelect {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x1774#21 = GammaSelectSign.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelectSign.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (hinit : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkSignInit)
    (k : Nat) (s : MachineState) (hk : k < 5352) (pc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (sp : s.getReg .x2 = SIGN_SEL_BASE) (tab : SignTableAt s) :
    ∃ t cost, Steps image s cost cost t ∧ cost ≤ 6 + gammaSignMaxGapCycles ∧
      t.pc = base + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧
      RegsPreserved (.x5 :: GammaSelectSign.Clob) s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have init := symRun_reloc berSymSignInit rfl hinit s pc trivial
  set u := berSymSignInit.res.st.toState s
    (berSymSignInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have iu : Steps image s 4 4 u := init
  have ur : RegsPreserved [.x7, .x28, .x30] s u := SymState.regsPreserved (st := berSymSignInit.res.st) rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil (st := berSymSignInit.res.st) rfl s _
  have urank : u.getReg .x7 = 0#64 := rfl
  have upos : u.getReg .x28 = 0#64 := rfl
  have upc : u.pc = (if k = 0 then base + BitVec.ofNat 64 (4 * 31) else base + BitVec.ofNat 64 (4 * 30)) := by
    simp only [u, SymState.toState_pc, berSymSignInit.res, E.eval, BinOp.eval, CmpOp.eval, idx]
    by_cases hz : k = 0
    · subst k
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 20#64
    · have hword : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h
        apply hz
        have hn := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega)] at hn
      simp only [hz, beq_eq_false_iff_ne.mpr hword, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 16#64
  have ur' : RegsPreserved (.x5 :: GammaSelectSign.Clob) s u := ur.mono (by decide)
  by_cases hz : k = 0
  · have rankZero : d180Sel 0 = 0 := by
      obtain ⟨out, walk, rankOut, _⟩ := gammaSignLookup_spec 0 (by decide)
      rw [gammaWalk, Option.some.injEq] at walk
      subst out
      exact rankOut.symm
    subst k
    exact ⟨u, 4, iu, by omega, by simpa using upc, by rw [rankZero]; exact urank, ur', um⟩
  have ucall : u.pc = base + BitVec.ofNat 64 (4 * 30) := by simpa only [hz, if_false] using upc
  have hf : fetch image u = some (.base (.JAL .x5 0x1774#21)) :=
    (CodeAt.fetch_at hcode 30 0x774012ef#32 rfl u ucall).trans rfl
  have stepJ := jal_x5 hf
  set j := (u.setReg .x5 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1774#21)
  have jr : RegsPreserved [.x5] u j :=
    (setReg_regsPreserved (clob := [.x5]) (by decide) u _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have jp : j.pc = GammaSelectSign.offset gammaBase 5 := by
    change u.pc + signExtend21 0x1774#21 = _
    rw [ucall, hdest]
  obtain ⟨t, cost, step, costBound, tpc, trank, tr, tm⟩ :=
    GammaSelectSign.signSelectRun hgamma k hk hz jp
      ((jr .x7 (by decide : Reg.x7 ∉ [.x5])).trans urank)
      ((show j.getReg .x28 = u.getReg .x28 from rfl).trans upos)
      ((show j.getReg .x31 = u.getReg .x31 from rfl).trans ((ur .x31 (by decide)).trans idx))
      ((jr .x2 (by decide)).trans ((ur .x2 (by decide)).trans sp))
      (tab.of_getMem_eq fun a _ => um a)
  refine ⟨t, 5 + cost, (iu.trans stepJ).trans step, by omega, ?_, ?_,
    (ur'.trans jr (fun _ x => x) (by decide)).trans tr (fun _ x => x) (by decide),
    fun a => (tm a).trans (um a)⟩
  · rw [tpc]
    have link : j.getReg .x5 = u.pc + 4#64 := rfl
    rw [link, ucall, BitVec.add_assoc]
    exact alignedReturn base hcode.2.1
  · apply BitVec.eq_of_toNat_eq
    rw [trank, bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_sign_one {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x1774#21 = GammaSelectSign.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelectSign.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP) :
    RankIteration image base SIGN_SEL_BASE SignTableAt SIGN_RANK_LOOKUP_MAX rk := by
  intro n s hn hpc hx6 hsp hx29 hlo hsel
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, run1, upc, u11, u29, ur, um⟩ :=
    rankSlotAddress (CodeAt.sub hcode 22 3 (by decide)) n s hn hpc hx6 hx29
  have hw : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = rk n := by
    unfold MachineState.getHalfword
    rw [um]
    exact hlo n (by omega)
  obtain ⟨v, run2, vpc, v31, vr, vm⟩ := rankSlotLoad hcode rfl n (rk n) u hn hk upc u11 hw
  have vr' : RegsPreserved selectLookupClob s v := ur.trans vr (by decide) (by decide)
  have vm' : ∀ a, v.getMem a = s.getMem a := fun a => (vm a).trans (um a)
  obtain ⟨w, cost, run3, lookupBound, wpc, w7, wr, wm⟩ :=
    callSignSelect hcode hdest hgamma (CodeAt.sub hcode 26 4 (by decide)) (rk n) v hk vpc v31
      ((vr' .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => vm' a)
  obtain ⟨t, run4, tpc, count, slots, tr, tm⟩ :=
    storeSelectedRank hcode rfl (CodeAt.sub hcode 32 1 (by decide)) n (rk n) w hn wpc w7
      ((wr .x11 (by decide)).trans ((vr .x11 (by decide)).trans u11))
      ((wr .x29 (by decide)).trans ((vr .x29 (by decide)).trans u29))
  have mem : ∀ a, w.getMem a = s.getMem a := fun a => (wm a).trans (vm' a)
  refine ⟨t, 4 + cost + 2, ((run1.trans run2).trans run3).trans run4,
    by unfold SIGN_RANK_LOOKUP_MAX; omega, tpc, count, ?_,
    (vr'.trans wr (fun _ x => x) (by decide)).trans tr (fun _ x => x) (by simp),
    fun a ha => (tm a ha).trans (mem a)⟩
  intro i hi
  rw [slots i hi]
  unfold MachineState.getHalfword
  rw [mem]

/-- Removal of the initial reduction preserves each of the four radix digits. -/
private theorem extract_digit_mod (v j : Nat) (hj : j < 4) :
    (v % BGS_N4 / BGS_NP ^ j) % BGS_NP = (v / BGS_NP ^ j) % BGS_NP := by
  have poweq : BGS_N4 = BGS_NP ^ j * BGS_NP ^ (4 - j) := by
    rw [← Nat.pow_add, show j + (4 - j) = 4 by omega]
    rfl
  rw [poweq, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private def compactExtractPrefix := bgsExtractRanksSignCode.take 22
private def compactExtractInit := compactExtractPrefix.take 6
private def compactExtractMiddle := (compactExtractPrefix.drop 13).take 2

shrincs_block compactExtractInitRun := symRun {} compactExtractInit 0x1000#64 7
shrincs_block compactExtractMiddleRun := symRun {} compactExtractMiddle 0x1000#64 3

private theorem compactExtractRadix_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactExtractPrefix)
    (ans : BitVec 256) (s : MachineState) (pc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ t, Steps image s 64 112 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
      t.getReg .x6 = ADDR_RANKS ∧ t.getReg .x29 = BitVec.ofNat 64 8 ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i) ∧
      RegsPreserved bgsExtractRanksClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hsI : CodeAt image base compactExtractInit := by
    simpa [compactExtractInit] using CodeAt.sub hcode 0 6 (by decide)
  have hsM : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) compactExtractMiddle :=
    CodeAt.sub hcode 13 2 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  have runI := symRun_reloc compactExtractInitRun rfl hsI s pc trivial
  set s1 := compactExtractInitRun.res.st.toState s (compactExtractInitRun.res.pc.eval s + (base - 0x1000#64))
  have p1 : s1.pc = base + BitVec.ofNat 64 (4 * 6) := bv_reloc_pc0 base 24#64
  have r1 : RegsPreserved [.x5, .x6, .x7, .x10, .x29, .x30] s s1 :=
    SymState.regsPreserved (st := compactExtractInitRun.res.st) rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil (st := compactExtractInitRun.res.st) rfl s _
  have val1 : s1.getReg .x7 = BitVec.ofNat 64 ((hMsgW2 ans).toNat / BGS_NP ^ 0) := by
    simp [s1, compactExtractInitRun.res, RegFile.get, E.eval, Addr.eval, hm2']
  have addr1 : s1.getReg .x6 = ADDR_RANKS := rfl
  obtain ⟨s2, run2, p2, n2, slots2, _, r2, m2⟩ :=
    ber_radix_loop hcode 6 (by decide) rfl
      (CodeAt.sub hcode 6 3 (by decide)) (CodeAt.sub hcode 10 3 (by decide))
      0 (hMsgW2 ans).toNat (hMsgW2 ans).isLt (by decide) 4 0 s1 rfl (by decide)
      p1 addr1 val1 rfl rfl rfl
  have addr2 : s2.getReg .x5 = 0x1000#64 := (r2 .x5 (by decide)).trans rfl
  have hm32 : s2.getMem 0x1258#64 = hMsgW3 ans := by
    rw [m2 _ (by
      intro rng hr
      simp only [bgsExtractRanksMem, List.mem_singleton] at hr
      subst rng
      left
      decide), m1, hm3']
  have oblM : compactExtractMiddleRun.res.obligs s2 := by
    simp only [Result.obligs, compactExtractMiddleRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, addr2]
    decide
  have runM := symRun_reloc compactExtractMiddleRun rfl hsM s2 p2 oblM
  set s3 := compactExtractMiddleRun.res.st.toState s2
    (compactExtractMiddleRun.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have p3 : s3.pc = base + BitVec.ofNat 64 (4 * 15) := bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 8#64
  have r3 : RegsPreserved [.x7, .x30] s2 s3 := SymState.regsPreserved (st := compactExtractMiddleRun.res.st) rfl s2 _
  have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil (st := compactExtractMiddleRun.res.st) rfl s2 _
  have val3 : s3.getReg .x7 = BitVec.ofNat 64 ((hMsgW3 ans).toNat / BGS_NP ^ 0) := by
    simp only [s3, SymState.toState_getReg, compactExtractMiddleRun.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      addr2, show 0x1000#64 + 600#64 = 0x1258#64 by decide, hm32, pow_zero, Nat.div_one]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have addr3 : s3.getReg .x6 = ADDR_RANKS := (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans addr1)
  obtain ⟨t, run4, p4, n4, slots4, prev4, r4, m4⟩ :=
    ber_radix_loop hcode 15 (by decide) rfl
      (CodeAt.sub hcode 15 3 (by decide)) (CodeAt.sub hcode 19 3 (by decide))
      4 (hMsgW3 ans).toNat (hMsgW3 ans).isLt (by decide) 4 0 s3 rfl (by decide)
      p3 addr3 val3 ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans rfl))
      ((r3 .x29 (by decide)).trans n2) rfl
  have regs1 : RegsPreserved bgsExtractRanksClob s s1 := r1.mono (by decide)
  have regs : RegsPreserved bgsExtractRanksClob s t :=
    ((regs1.trans r2 (fun _ x => x) (by decide)).trans r3 (fun _ x => x) (by decide)).trans
      r4 (fun _ x => x) (by decide)
  refine ⟨t, Steps.of_eq (((runI.trans run2).trans runM).trans run4) rfl rfl,
    p4, (r4 .x6 (by decide)).trans addr3, n4, ?_, regs,
    fun a ha => (m4 a ha).trans ((m3 a).trans ((m2 a ha).trans (m1 a)))⟩
  intro i hi
  rw [extractRankNat, dif_pos (show i < BGS_R from hi)]
  unfold extractRank
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte]
    rw [prev4 i (by omega)]
    unfold MachineState.getHalfword at slots2 ⊢
    rw [m3]
    rw [extract_digit_mod _ _ h4]
    simpa only [Nat.zero_add] using slots2 i h4
  · simp only [h4, ↓reduceIte]
    rw [extract_digit_mod _ _ (by omega : i - 4 < 4)]
    have hs := slots4 (i - 4) (by omega)
    simpa only [Nat.zero_add, show 4 + 0 + (i - 4) = i by omega] using hs


/-- Extract ranks for the signer using the anchorless gamma stream. -/
theorem bgsExtractRanksSign_spec {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x1774#21 = GammaSelectSign.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelectSign.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SignTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * SIGN_RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have pre : CodeAt image base compactExtractPrefix := by
    simpa [compactExtractPrefix] using CodeAt.sub hcode 0 22 (by decide)
  obtain ⟨mid, step, midpc, addr, count, slots, regs, mem⟩ :=
    compactExtractRadix_spec pre ans s hpc hm2 hm3
  have hrk : ∀ i < 8, extractRankNat ans i < BGS_NP := by
    intro i hi
    unfold extractRankNat
    rw [dif_pos (show i < BGS_R from hi)]
    exact (extractRank ans _).isLt
  obtain ⟨u, cost, walk, hcost, upc, ranks, r, m⟩ :=
    ber_m_loop (ber_m_sign_one hcode hdest hgamma (extractRankNat ans) hrk)
      signSelFrame 8 mid (by decide) le_rfl midpc addr
      ((regs .x2 (by decide)).trans hsp) count slots (fun i h1 h2 => by omega) (signSelFrame hsel mem)
  have ret := Steps.of_ret hcode 33 rfl u upc
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), cost,
    Steps.of_eq ((step.trans walk).trans ret) (by omega) (by omega), hcost,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r .x1 (by decide), regs .x1 (by decide)], ?_,
    (regs.trans r (fun _ x => x) (by decide)).trans (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (m a ha).trans (mem a ha)⟩
  intro idx
  rw [getHalfword_setPC, ranks idx.val idx.isLt, extractRankNat, dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _

end ShrincsGolfCandidate.Bgs4.Machine.SignExtractRanks
