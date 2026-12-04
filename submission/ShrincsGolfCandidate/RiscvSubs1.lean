import ShrincsGolfCandidate.RiscvStep

/-!
# Leaf RV64I Subroutines and Their `RunsP` Correctness Proofs

Defines and formally verifies the 5 leaf RV64I subroutines (which make no nested subroutine calls):
1. `subHash1` (6 instrs): 1-block `HASH` from `QBUF1` (`0x2000`) to `HOUT` (`0x2040`).
2. `subWotsChain` (22 instrs): exact simulation of `Spec.wotsChain`.
3. `subWotsSum` (23 instrs): exact computation of `Params.wotsDigitSum`.
4. `subMerkleClimb` (35 instrs): exact simulation of `Spec.merkleClimb` (FORS dom 7 & XMSS dom 11).
5. `subMerkleReduce` (53 instrs): exact simulation of `Spec.merkleReduce` (FORS dom 7 & XMSS dom 11).
-/

namespace ShrincsGolfCandidate.RiscvSubs1

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
open ShrincsGolfCandidate.RiscvAsm ShrincsGolfCandidate.RiscvHoare ShrincsGolfCandidate.RiscvStep

/-! ### Memory Address Constants -/

abbrev GP_BASE         : Nat := 0x2000
abbrev QBUF1_BASE      : Nat := 0x2000
abbrev HOUT_BASE       : Nat := 0x2040
abbrev MHASH_BASE      : Nat := 0x2060
abbrev TAIL_BASE       : Nat := 0x2080
abbrev CUR_BASE        : Nat := 0x20A0
abbrev PK_TMP_BASE     : Nat := 0x20B0
abbrev QBUF6_BASE      : Nat := 0x2400
abbrev TOP_LEAVES_BASE : Nat := 0x4000
abbrev MERKLE_BUF_BASE : Nat := 0x10000

/-- Predicate for addresses outside `[lo, hi)`. -/
abbrev Outside (lo hi : Nat) : Nat → Prop := fun a => a < lo ∨ hi ≤ a

/-- Predicate for addresses outside `[0x2000, 0x2060)` (the `QBUF1` + `HOUT` scratch area). -/
abbrev OutsideScratch : Nat → Prop := Outside QBUF1_BASE 0x2060

/-! ### Helper: `bv64` arithmetic & register/memory simplification -/

private theorem bv64_add_nat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  bv64_add_ofNat a b h

private theorem reg_ne_get {s : MachineState} {r r' : Reg} {v : Word} (h : r ≠ r') :
    (s.setReg r v).getReg r' = s.getReg r' :=
  MachineState.getReg_setReg_ne s r r' v h

private theorem reg_eq_get {s : MachineState} {r : Reg} {v : Word} (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v :=
  MachineState.getReg_setReg_eq h

/-- Normalize `BitVec.ofNat 64 n == BitVec.ofNat 64 m` for `n, m < 2^64`. -/
theorem bv64_beq_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := bv64_ne_ofNat h ha hb
    simp [h, hne]

theorem bv64_bne_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := by
  simp [bne, bv64_beq_iff a b ha hb]

theorem bv64_ult_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_xor_1 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow ha (by decide : 1 < 2 ^ 64)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt h1]

theorem sext12_nat (n : Nat) (hn : n < 2048) :
    signExtend12 (imm12 (OfNat.ofNat n)) = BitVec.ofNat 64 n :=
  sext12_ofNat n hn

theorem bv64_zero_imm12 (n : Nat) (hn : n < 2048) :
    0#64 + signExtend12 (imm12 (OfNat.ofNat n)) = BitVec.ofNat 64 n := by
  rw [sext12_nat n hn, BitVec.zero_add]

theorem bv64_add_4_mul (base k : Nat) (h : base + 4 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (base + 4 * k) + 4 = BitVec.ofNat 64 (base + 4 * (k + 1)) := by
  rw [bv64_add_4 (base + 4 * k) (by omega)]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem wordOf256_0_eq_nodeLo (ans : BitVec 256) :
    wordOf256 ans 0 = nodeLo (hashLoNode ans) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [wordOf256, nodeLo, hashLoNode, hi]

theorem wordOf256_1_eq_nodeHi (ans : BitVec 256) :
    wordOf256 ans 1 = nodeHi (hashLoNode ans) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [wordOf256, nodeHi, hashLoNode, hi]

theorem hashInput_qbuf1 (s : MachineState)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 0x2000)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 64) :
    hashInput s = query1 (s.getMem 0x2000#64) (s.getMem 0x2008#64) (s.getMem 0x2010#64)
      (s.getMem 0x2018#64) (s.getMem 0x2020#64) (s.getMem 0x2028#64)
      (s.getMem 0x2030#64) (s.getMem 0x2038#64) :=
  hashInput_eq_query1 s 0x2000 _ _ _ _ _ _ _ _ ha0 ha1 (by decide) (by dsimp [MEMORY_BYTES]; omega)
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem not_outsideScratch_of_range (a : Nat) (h1 : 0x2000 ≤ a) (h2 : a < 0x2060) :
    ¬ OutsideScratch a := by
  unfold OutsideScratch Outside QBUF1_BASE; omega

theorem supported_of_codeAt {img : Image} {base : Nat} {prog : List Instr} {k : Nat} {instr : Instr}
    (hcode : CodeAt img base prog) (hk : prog[k]? = some instr) : Supported instr := by
  have hk_lt : k < prog.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk; cases hk
  have heq : prog[k] = instr := by rw [List.getElem?_eq_getElem hk_lt] at hk; exact Option.some.inj hk
  exact heq ▸ (hcode.2.2 k hk_lt).2

/-! ### 1. `subHash1` (6 instructions) -/

def subHash1 : List Instr :=
  [ .ADDI rT0 rZero (imm12 0),
    .ADDI rA0 rGp (imm12 0),
    .ADDI rA1 rZero (imm12 64),
    .ADDI rA2 rGp (imm12 64),
    .ECALL,
    .JALR rZero rRa (imm12 0) ]

theorem subHash1_supported : ∀ i ∈ subHash1, Supported i := by
  intro i hi
  simp only [subHash1, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Specification of `subHash1`: hashes the 8-word buffer at `0x2000..0x2038` (`QBUF1`)
into `0x2040..0x2058` (`HOUT`) and returns to `ra`. Preserves all registers except `t0, a0, a1, a2`
and all memory outside `[0x2040, 0x2060)`. -/
theorem subHash1_runs {img : Image} {base retPC : Nat} {s : MachineState} {q : Query}
    (hcode : CodeAt img base subHash1)
    (hbase : base + 24 < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hq : query1 (s.getMem 0x2000#64) (s.getMem 0x2008#64) (s.getMem 0x2010#64) (s.getMem 0x2018#64)
                 (s.getMem 0x2020#64) (s.getMem 0x2028#64) (s.getMem 0x2030#64) (s.getMem 0x2038#64) = q) :
    RunsP img s (queryH q)
      (fun ans s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getMem 0x2040#64 = wordOf256 ans 0 ∧
        s'.getMem 0x2048#64 = wordOf256 ans 1 ∧
        s'.getMem 0x2050#64 = wordOf256 ans 2 ∧
        s'.getMem 0x2058#64 = wordOf256 ans 3 ∧
        (∀ r, r ≠ rT0 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s'.getReg r = s.getReg r) ∧
        MemAgree (Outside 0x2040 0x2060) s s')
      6 (5 + ORACLE_QUERY_RISCV_CYCLES) := by
  have hq_blocks : q.blocks = 1 := by rw [← hq]; rfl
  -- Step 0..3: ADDI t0, a0, a1, a2
  refine RunsP.conseq (s1 := 6) (c1 := 5 + ORACLE_QUERY_RISCV_CYCLES * q.blocks) ?_
    (fun _ _ h => h) le_rfl (by rw [hq_blocks, Nat.mul_one])
  rw [show (6 : Nat) = ((((0 + 1) + 1) + 1) + 1 + 1) + 1 by omega,
      show 5 + ORACLE_QUERY_RISCV_CYCLES * q.blocks =
        ((((0 + 1) + ORACLE_QUERY_RISCV_CYCLES * q.blocks) + 1) + 1) + 1 + 1 by omega]
  -- Instr 0: ADDI rT0, rZero, 0
  refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) trivial (by decide) rfl ?_
  -- Instr 1: ADDI rA0, rGp, 0
  refine RunsP.step_alu hcode (k := 1) rfl
    (by simp only [execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega)])
    (by omega) trivial (by decide) rfl ?_
  -- Instr 2: ADDI rA1, rZero, 64
  refine RunsP.step_alu hcode (k := 2) rfl
    (by simp only [execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega),
          bv64_add_4 (base + 4) (by omega)])
    (by omega) trivial (by decide) rfl ?_
  -- Instr 3: ADDI rA2, rGp, 64
  refine RunsP.step_alu hcode (k := 3) rfl
    (by simp only [execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega),
          bv64_add_4 (base + 4) (by omega), bv64_add_4 (base + 4 + 4) (by omega)])
    (by omega) trivial (by decide) rfl ?_
  -- Compute state s4 before ECALL
  set s4 := execInstrBr (execInstrBr (execInstrBr (execInstrBr s
    (.ADDI rT0 rZero (imm12 0))) (.ADDI rA0 rGp (imm12 0)))
    (.ADDI rA1 rZero (imm12 64))) (.ADDI rA2 rGp (imm12 64))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega),
      bv64_add_4 (base + 4) (by omega), bv64_add_4 (base + 4 + 4) (by omega),
      bv64_add_4 (base + 4 + 4 + 4) (by omega)]
  have hs4_t0 : s4.getReg rT0 = 0#64 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
      reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs4_a0 : s4.getReg rA0 = BitVec.ofNat 64 0x2000 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
      reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]
  have hs4_a1 : s4.getReg rA1 = BitVec.ofNat 64 64 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 64 (by decide)]
  have hs4_a2 : s4.getReg rA2 = BitVec.ofNat 64 0x2040 := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      reg_eq_get (show rA2 ≠ .x0 by decide),
      reg_ne_get (show rA1 ≠ rGp by decide), reg_ne_get (show rA0 ≠ rGp by decide),
      reg_ne_get (show rT0 ≠ rGp by decide), hgp, sext12_nat 64 (by decide),
      bv64_add_ofNat GP_BASE 64 (by decide)]
  have hs4_mem : ∀ a, s4.getMem a = s.getMem a := by
    intro a; simp only [s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4_reg : ∀ r, r ≠ rT0 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s4.getReg r = s.getReg r := by
    intro r ht0 ha0 ha1 ha2
    simp only [s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get ha2.symm, reg_ne_get ha1.symm, reg_ne_get ha0.symm, reg_ne_get ht0.symm]
  have hs4_val : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of_nat s4 0x2000 64 0x2040 hs4_a0 hs4_a1 hs4_a2
      (by decide) (by decide) (by decide) (by dsimp [MEMORY_BYTES]; omega)
      (by decide) (by dsimp [MEMORY_BYTES]; omega)
  have hs4_in : hashInput s4 = q := by
    rw [hashInput_qbuf1 s4 hs4_a0 hs4_a1]
    simp only [hs4_mem]; exact hq
  -- Instr 4: ECALL (HASH)
  have hbind : (queryH q >>= fun ans => pure ans) = queryH q := bind_pure _
  rw [← hbind]
  refine RunsP.hash_at hcode (k := 4) rfl hs4_pc (by omega) hs4_t0 hs4_val hs4_in fun ans => ?_
  -- Instr 5: JALR rZero, rRa, 0
  have hwh_pc : (writeHash s4 ans).pc = BitVec.ofNat 64 (base + 4 * 5) := by
    rw [pc_writeHash, hs4_pc, bv64_add_4_mul base 4 (by omega)]
  have hwh_ra : (writeHash s4 ans).getReg rRa = BitVec.ofNat 64 retPC := by
    rw [writeHash_getReg, hs4_reg rRa (by decide) (by decide) (by decide) (by decide), hra]
  refine RunsP.step_alu hcode (k := 5) rfl hwh_pc (by omega) trivial (by decide) rfl ?_
  refine RunsP.ret ?_
  have hfin_pc : (execInstrBr (writeHash s4 ans) (.JALR rZero rRa (imm12 0))).pc = BitVec.ofNat 64 retPC := by
    simp only [execInstrBr, pc_setPC, hwh_ra, sext12_nat 0 (by decide),
      bv64_add_ofNat retPC 0 (by omega), Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
  have hbd40 : 0x2040 + 32 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  refine ⟨hfin_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact writeHash_getMem_0 s4 ans 0x2040 hs4_a2 hbd40
  · simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact writeHash_getMem_1 s4 ans 0x2040 hs4_a2 hbd40
  · simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact writeHash_getMem_2 s4 ans 0x2040 hs4_a2 hbd40
  · simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact writeHash_getMem_3 s4 ans 0x2040 hs4_a2 hbd40
  · intro r ht0 ha0 ha1 ha2
    simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, writeHash_getReg]
    exact hs4_reg r ht0 ha0 ha1 ha2
  · intro a ha
    simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hma := MemAgree.writeHash (P := Outside 0x2040 0x2060) (ans := ans) hs4_a2 hbd40
      (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)
    rw [hma a ha, hs4_mem a]

/-! ### 2. `subWotsChain` (22 instructions) -/

def subWotsChain : List Instr :=
  [ .BEQ rA6 rZero (imm13 84),       -- [0] if steps == 0 goto done (21)
    .SD rGp rA4 (imm12 8),           -- [1] QBUF1[1] = tree
    .SD rGp rZero (imm12 32),        -- [2] QBUF1[4..7] = 0
    .SD rGp rZero (imm12 40),        -- [3]
    .SD rGp rZero (imm12 48),        -- [4]
    .SD rGp rZero (imm12 56),        -- [5]
    .ADDI rT0 rZero (imm12 0),       -- [6]
    .ADDI rA0 rGp (imm12 0),         -- [7]
    .ADDI rA1 rZero (imm12 64),      -- [8]
    .ADDI rA2 rGp (imm12 64),        -- [9]
    -- wc_loop [10]:
    .SLLI rT1 rA5 32#6,              -- [10] step << 32
    .OR rT1 rA3 rT1,                 -- [11] hdr0 9 layer leaf (chain*256 + step)
    .SD rGp rT1 (imm12 0),           -- [12] QBUF1[0]
    .SD rGp rS0 (imm12 16),          -- [13] QBUF1[2] = x_lo
    .SD rGp rS1 (imm12 24),          -- [14] QBUF1[3] = x_hi
    .ECALL,                          -- [15] HASH
    .LD rS0 rGp (imm12 64),          -- [16] x_lo = HOUT[0]
    .LD rS1 rGp (imm12 72),          -- [17] x_hi = HOUT[1]
    .ADDI rA5 rA5 (imm12 1),         -- [18] start += 1
    .ADDI rA6 rA6 (imm12 (-1)),      -- [19] steps -= 1
    .BNE rA6 rZero (imm13 (-40)),    -- [20] if steps != 0 goto wc_loop (10)
    -- wc_done [21]:
    .JALR rZero rRa (imm12 0) ]      -- [21] return

theorem subWotsChain_supported : ∀ i ∈ subWotsChain, Supported i := by
  intro i hi
  simp only [subWotsChain, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- Helper: combining `hdr0 9 layer leaf (chain * 256)` with `start <<< 32` gives
`hdr0 9 layer leaf (chain * 256 + start)`. -/
theorem hdr0_wotsChain_or (layer leaf chain start : Nat)
    (hl : layer < 256) (hleaf : leaf < 65536) (hc : chain < 256) (hs : start < 256) :
    hdr0 9 layer leaf (chain * 256) ||| (BitVec.ofNat 64 start <<< 32) =
      hdr0 9 layer leaf (chain * 256 + start) := by
  rw [hdr0_eq_or 9 layer leaf (chain * 256) (by decide) hl hleaf (by omega),
      hdr0_eq_or 9 layer leaf (chain * 256 + start) (by decide) hl hleaf (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, decide_false, Bool.not_false, Bool.true_and,
      show i - 32 < 64 by omega, decide_true]
    have hdisj : ((chain * 256).testBit (i - 32) || start.testBit (i - 32)) =
        (chain * 256 + start).testBit (i - 32) := by
      by_cases h8 : i - 32 < 8
      · have h0 : (chain * 256).testBit (i - 32) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdvd : 2 ^ (i - 32) * 2 ^ (8 - (i - 32)) = 256 := by
            rw [← Nat.pow_add, show (i - 32) + (8 - (i - 32)) = 8 by omega]
          have hre : chain * 256 = (chain * 2 ^ (8 - (i - 32))) * 2 ^ (i - 32) := by
            rw [← hdvd]; ring
          rw [hre, Nat.mul_div_cancel _ (by positivity)]
          have hev : 2 ∣ chain * 2 ^ (8 - (i - 32)) :=
            dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) chain
          obtain ⟨k, hk⟩ := hev; rw [hk]; simp
        have hm : (chain * 256 + start) % 2 ^ 8 = start := by omega
        have htb := congrArg (fun m => m.testBit (i - 32)) hm
        rw [Nat.testBit_mod_two_pow, decide_eq_true h8, Bool.true_and] at htb
        rw [h0, Bool.false_or, htb]
      · have hge8 : 8 ≤ i - 32 := by omega
        have hs0 : start.testBit (i - 32) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show start < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge8))
        have hd : (chain * 256 + start) / 2 ^ 8 = chain := by
          rw [show (2 ^ 8 : Nat) = 256 by decide, show chain * 256 + start = start + chain * 256 by omega,
            Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hs, Nat.zero_add]
        have hd' : (chain * 256) / 2 ^ 8 = chain := by
          rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.mul_div_cancel _ (by decide)]
        have htb1 := congrArg (fun m => m.testBit (i - 32 - 8)) hd
        have htb2 := congrArg (fun m => m.testBit (i - 32 - 8)) hd'
        simp only [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          show 8 + (i - 32 - 8) = i - 32 by omega] at htb1 htb2
        rw [hs0, Bool.or_false, htb1, htb2]
    cases (9 : Nat).testBit i <;> cases layer.testBit (i - 8) <;> cases leaf.testBit (i - 16) <;>
      simp [Bool.or_assoc, hdisj]

/-- Loop invariant for `subWotsChain` starting at instruction `[10]` (`wc_loop`), for `steps ≥ 1`. -/
private theorem subWotsChain_loop {img : Image} {base retPC layer tree leaf chain : Nat}
    (hcode : CodeAt img base subWotsChain) (hbase : base + 88 < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (hc : chain < 256) (htree : tree < 2 ^ 64)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64) :
    ∀ (steps : Nat) (hsteps : 0 < steps) (start : Nat) (hstart : start + steps ≤ 256)
      (x : Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 10) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rRa = BitVec.ofNat 64 retPC →
      s.getReg rT0 = 0#64 →
      s.getReg rA0 = BitVec.ofNat 64 0x2000 →
      s.getReg rA1 = BitVec.ofNat 64 64 →
      s.getReg rA2 = BitVec.ofNat 64 0x2040 →
      s.getReg rA3 = hdr0 9 layer leaf (chain * 256) →
      s.getReg rA5 = BitVec.ofNat 64 start →
      s.getReg rA6 = BitVec.ofNat 64 steps →
      s.getReg rS0 = nodeLo x →
      s.getReg rS1 = nodeHi x →
      s.getMem 0x2008#64 = BitVec.ofNat 64 tree →
      s.getMem 0x2020#64 = 0#64 →
      s.getMem 0x2028#64 = 0#64 →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      RunsP img s (wotsChain layer tree leaf chain start steps x)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rS0 = nodeLo res ∧
          s'.getReg rS1 = nodeHi res ∧
          s'.getReg rA5 = BitVec.ofNat 64 (start + steps) ∧
          s'.getReg rA6 = 0#64 ∧
          (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
                r ≠ rS0 → r ≠ rS1 → s'.getReg r = s.getReg r) ∧
          MemAgree OutsideScratch s s')
        (1 + 11 * steps) (1 + (10 + ORACLE_QUERY_RISCV_CYCLES) * steps) := by
  intro steps
  induction steps with
  | zero => intro h; omega
  | succ k ih =>
    intro _ start hstart x s hpc hgp hra ht0 ha0 ha1 ha2 ha3 ha5 ha6 hs0 hs1 hm1 hm4 hm5 hm6 hm7
    have hbd_mem : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2010 + 8 ≤ MEMORY_BYTES ∧
        0x2018 + 8 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES]; omega
    have hqbl : (qWotsChain layer tree leaf chain start x).blocks = 1 := rfl
    refine RunsP.conseq (s1 := ((((((1 + 11 * k) + 5) + 1) + 1) + 1) + 1) + 1 + 1)
      (c1 := ((((((1 + (10 + ORACLE_QUERY_RISCV_CYCLES) * k) + 5) +
        ORACLE_QUERY_RISCV_CYCLES * (qWotsChain layer tree leaf chain start x).blocks) + 1) + 1) + 1) + 1 + 1)
      ?_ (fun _ _ h => h) (by omega) (by rw [hqbl]; ring_nf; omega)
    -- [10] SLLI rT1, rA5, 32
    refine RunsP.step_alu hcode (k := 10) rfl hpc (by omega) trivial (by decide) rfl ?_
    set s11 := execInstrBr s (.SLLI rT1 rA5 32#6)
    have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
      simp only [s11, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
    -- [11] OR rT1, rA3, rT1
    refine RunsP.step_alu hcode (k := 11) rfl hs11_pc (by omega) trivial (by decide) rfl ?_
    set s12 := execInstrBr s11 (.OR rT1 rA3 rT1)
    have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
      simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul base 11 (by omega)]
    have hs12_gp : s12.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      simp only [s12, s11, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT1 ≠ rGp by decide), hgp]
    have hs12_t1 : s12.getReg rT1 = hdr0 9 layer leaf (chain * 256 + start) := by
      simp only [s12, s11, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rA3 by decide),
        ha3, ha5, show (32#6 : BitVec 6).toNat = 32 by decide]
      exact hdr0_wotsChain_or layer leaf chain start hl hleaf hc (by omega)
    -- [12] SD rGp, rT1, 0
    refine RunsP.step_sd hcode (k := 12) rfl hs12_pc (by omega)
      (by rw [hs12_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd_mem.1 ?_
    set s13 := (s12.setMem (BitVec.ofNat 64 0x2000) (s12.getReg rT1)).setPC (s12.pc + 4)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
      simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
    have hs13_gp : s13.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      simp only [s13, MachineState.getReg_setPC, getReg_setMem, hs12_gp]
    -- [13] SD rGp, rS0, 16
    refine RunsP.step_sd hcode (k := 13) rfl hs13_pc (by omega)
      (by rw [hs13_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
      (by decide) hbd_mem.2.1 ?_
    set s14 := (s13.setMem (BitVec.ofNat 64 0x2010) (s13.getReg rS0)).setPC (s13.pc + 4)
    have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
      simp only [s14, hs13_pc, pc_setPC, bv64_add_4_mul base 13 (by omega)]
    have hs14_gp : s14.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      simp only [s14, MachineState.getReg_setPC, getReg_setMem, hs13_gp]
    -- [14] SD rGp, rS1, 24
    refine RunsP.step_sd hcode (k := 14) rfl hs14_pc (by omega)
      (by rw [hs14_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
      (by decide) hbd_mem.2.2.1 ?_
    set s15 := (s14.setMem (BitVec.ofNat 64 0x2018) (s14.getReg rS1)).setPC (s14.pc + 4)
    have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
      simp only [s15, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
    have hs15_reg : ∀ r, r ≠ rT1 → s15.getReg r = s.getReg r := by
      intro r hr
      simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get hr.symm]
    have hs15_t0 : s15.getReg rT0 = 0#64 := by rw [hs15_reg rT0 (by decide), ht0]
    have hs15_a0 : s15.getReg rA0 = BitVec.ofNat 64 0x2000 := by rw [hs15_reg rA0 (by decide), ha0]
    have hs15_a1 : s15.getReg rA1 = BitVec.ofNat 64 64 := by rw [hs15_reg rA1 (by decide), ha1]
    have hs15_a2 : s15.getReg rA2 = BitVec.ofNat 64 0x2040 := by rw [hs15_reg rA2 (by decide), ha2]
    have hs15_val : hashArgumentsValid s15 = true :=
      hashArgumentsValid_of_nat s15 0x2000 64 0x2040 hs15_a0 hs15_a1 hs15_a2
        (by decide) (by decide) (by decide) (by dsimp [MEMORY_BYTES]; omega)
        (by decide) hbd_mem.2.2.2.1
    have hs15_m0 : s15.getMem 0x2000#64 = hdr0 9 layer leaf (chain * 256 + start) := by
      simp only [s15, s14, s13, MachineState.getMem_setPC,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_eq, hs12_t1]
    have hs15_m1 : s15.getMem 0x2008#64 = BitVec.ofNat 64 tree := by
      simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2000#64), hm1]
    have hs15_m2 : s15.getMem 0x2010#64 = nodeLo x := by
      simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rS0 by decide), hs0]
    have hs15_m3 : s15.getMem 0x2018#64 = nodeHi x := by
      simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rS1 by decide), hs1]
    have hs15_m47 : s15.getMem 0x2020#64 = 0#64 ∧ s15.getMem 0x2028#64 = 0#64 ∧
        s15.getMem 0x2030#64 = 0#64 ∧ s15.getMem 0x2038#64 = 0#64 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2000#64), hm4]
      · simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2000#64), hm5]
      · simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2000#64), hm6]
      · simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2000#64), hm7]
    have hs15_in : hashInput s15 = qWotsChain layer tree leaf chain start x := by
      rw [hashInput_qbuf1 s15 hs15_a0 hs15_a1]
      rw [hs15_m0, hs15_m1, hs15_m2, hs15_m3, hs15_m47.1, hs15_m47.2.1, hs15_m47.2.2.1, hs15_m47.2.2.2]
      rfl
    have hs15_agree : MemAgree OutsideScratch s s15 := by
      have h12 : MemAgree OutsideScratch s s12 := fun a _ => by
        simp only [s12, s11, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have h13 : MemAgree OutsideScratch s12 s13 :=
        (MemAgree.setMem (by decide : 0x2000 < 2 ^ 64) (not_outsideScratch_of_range _ (by decide) (by decide))).trans
          MemAgree.setPC
      have h14 : MemAgree OutsideScratch s13 s14 :=
        (MemAgree.setMem (by decide : 0x2010 < 2 ^ 64) (not_outsideScratch_of_range _ (by decide) (by decide))).trans
          MemAgree.setPC
      have h15 : MemAgree OutsideScratch s14 s15 :=
        (MemAgree.setMem (by decide : 0x2018 < 2 ^ 64) (not_outsideScratch_of_range _ (by decide) (by decide))).trans
          MemAgree.setPC
      exact h12.trans (h13.trans (h14.trans h15))
    -- [15] ECALL (HASH)
    have hspec_eq : wotsChain layer tree leaf chain start (k + 1) x =
        (queryH (qWotsChain layer tree leaf chain start x) >>= fun ans =>
          wotsChain layer tree leaf chain (start + 1) k (hashLoNode ans)) := by
      simp only [wotsChain, hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [hspec_eq]
    refine RunsP.hash_at hcode (k := 15) rfl hs15_pc (by omega) hs15_t0 hs15_val hs15_in fun ans => ?_
    set s16 := writeHash s15 ans
    have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
      rw [pc_writeHash, hs15_pc, bv64_add_4_mul base 15 (by omega)]
    have hs16_reg : ∀ r, r ≠ rT1 → s16.getReg r = s.getReg r := fun r hr => by
      rw [writeHash_getReg, hs15_reg r hr]
    have hs16_gp : s16.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs16_reg rGp (by decide), hgp]
    have hs16_h0 : s16.getMem 0x2040#64 = nodeLo (hashLoNode ans) := by
      rw [writeHash_getMem_0 s15 ans 0x2040 hs15_a2 hbd_mem.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans
    have hs16_h1 : s16.getMem 0x2048#64 = nodeHi (hashLoNode ans) := by
      rw [writeHash_getMem_1 s15 ans 0x2040 hs15_a2 hbd_mem.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans
    have hs16_agree : MemAgree OutsideScratch s s16 :=
      hs15_agree.trans (MemAgree.writeHash hs15_a2 hbd_mem.2.2.2.1
        (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide))
        (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide)))
    have hs16_m1 : s16.getMem 0x2008#64 = BitVec.ofNat 64 tree := by
      rw [MemAgree.writeHash (P := fun a => a < 0x2040) hs15_a2 hbd_mem.2.2.2.1
        (by omega) (by omega) (by omega) (by omega) 0x2008#64 (by decide), hs15_m1]
    have hs16_m47 : s16.getMem 0x2020#64 = 0#64 ∧ s16.getMem 0x2028#64 = 0#64 ∧
        s16.getMem 0x2030#64 = 0#64 ∧ s16.getMem 0x2038#64 = 0#64 := by
      have hm := MemAgree.writeHash (P := fun a => a < 0x2040) (ans := ans) hs15_a2 hbd_mem.2.2.2.1
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨by rw [hm 0x2020#64 (by decide), hs15_m47.1],
             by rw [hm 0x2028#64 (by decide), hs15_m47.2.1],
             by rw [hm 0x2030#64 (by decide), hs15_m47.2.2.1],
             by rw [hm 0x2038#64 (by decide), hs15_m47.2.2.2]⟩
    -- [16] LD rS0, rGp, 64
    refine RunsP.step_ld hcode (k := 16) rfl hs16_pc (by omega)
      (by rw [hs16_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd_mem.2.2.2.2.1 ?_
    set s17 := (s16.setReg rS0 (s16.getMem (BitVec.ofNat 64 0x2040))).setPC (s16.pc + 4)
    have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
      simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
    have hs17_gp : s17.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      simp only [s17, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide), hs16_gp]
    -- [17] LD rS1, rGp, 72
    refine RunsP.step_ld hcode (k := 17) rfl hs17_pc (by omega)
      (by rw [hs17_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
      (by decide) hbd_mem.2.2.2.2.2 ?_
    set s18 := (s17.setReg rS1 (s17.getMem (BitVec.ofNat 64 0x2048))).setPC (s17.pc + 4)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
      simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
    -- [18] ADDI rA5, rA5, 1
    refine RunsP.step_alu hcode (k := 18) rfl hs18_pc (by omega) trivial (by decide) rfl ?_
    set s19 := execInstrBr s18 (.ADDI rA5 rA5 (imm12 1))
    have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
      simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
    -- [19] ADDI rA6, rA6, -1
    refine RunsP.step_alu hcode (k := 19) rfl hs19_pc (by omega) trivial (by decide) rfl ?_
    set s20 := execInstrBr s19 (.ADDI rA6 rA6 (imm12 (-1)))
    have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
      simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
    have hs20_a5 : s20.getReg rA5 = BitVec.ofNat 64 (start + 1) := by
      simp only [s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA6 ≠ rA5 by decide), reg_eq_get (show rA5 ≠ .x0 by decide),
        reg_ne_get (show rS1 ≠ rA5 by decide), reg_ne_get (show rS0 ≠ rA5 by decide),
        hs16_reg rA5 (by decide), ha5, sext12_nat 1 (by decide),
        bv64_add_ofNat start 1 (by omega)]
    have hs20_a6 : s20.getReg rA6 = BitVec.ofNat 64 k := by
      have ha6_old : s19.getReg rA6 = BitVec.ofNat 64 (k + 1) := by
        simp only [s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA5 ≠ rA6 by decide), reg_ne_get (show rS1 ≠ rA6 by decide),
          reg_ne_get (show rS0 ≠ rA6 by decide), hs16_reg rA6 (by decide), ha6]
      simp only [s20, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA6 ≠ .x0 by decide),
        ha6_old]
      rw [bv64_add_sext12 (k + 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs20_s0 : s20.getReg rS0 = nodeLo (hashLoNode ans) := by
      simp only [s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA6 ≠ rS0 by decide), reg_ne_get (show rA5 ≠ rS0 by decide),
        reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide), hs16_h0]
    have hs20_s1 : s20.getReg rS1 = nodeHi (hashLoNode ans) := by
      simp only [s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA6 ≠ rS1 by decide), reg_ne_get (show rA5 ≠ rS1 by decide),
        reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC,
        MachineState.getMem_setReg, hs16_h1]
    have hs20_reg : ∀ r, r ≠ rT1 → r ≠ rS0 → r ≠ rS1 → r ≠ rA5 → r ≠ rA6 →
        s20.getReg r = s.getReg r := by
      intro r ht1 hs0' hs1' ha5' ha6'
      simp only [s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get ha6'.symm, reg_ne_get ha5'.symm, reg_ne_get hs1'.symm, reg_ne_get hs0'.symm]
      exact hs16_reg r ht1
    have hs20_mem : ∀ a, s20.getMem a = s16.getMem a := by
      intro a
      simp only [s20, s19, s18, s17, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- [20] BNE rA6, rZero, -40
    refine RunsP.step_alu hcode (k := 20) rfl hs20_pc (by omega) (by trivial) (by decide) rfl ?_
    set s21 := execInstrBr s20 (.BNE rA6 rZero (imm13 (-40)))
    cases k with
    | zero =>
      -- Branch NOT taken: pc = base + 4 * 21 -> JALR return!
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs20_pc, bv64_add_4_mul base 20 (by omega)]
      have hs21_ra : s21.getReg rRa = BitVec.ofNat 64 retPC := by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        rw [hs20_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide), hra]
      refine RunsP.step_alu hcode (k := 21) rfl hs21_pc (by omega) trivial (by decide) rfl ?_
      simp only [wotsChain]
      refine RunsP.ret ?_
      have hfin_pc : (execInstrBr s21 (.JALR rZero rRa (imm12 0))).pc = BitVec.ofNat 64 retPC := by
        simp only [execInstrBr, pc_setPC, hs21_ra, sext12_nat 0 (by decide),
          bv64_add_ofNat retPC 0 (by omega), Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
      have hs21_reg : ∀ r, s21.getReg r = s20.getReg r := fun r => by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs21_mem : ∀ a, s21.getMem a = s16.getMem a := fun a => by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs20_mem]
      refine ⟨hfin_pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs21_reg, hs20_s0]
      · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs21_reg, hs20_s1]
      · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs21_reg, hs20_a5]
      · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs21_reg, hs20_a6]
      · intro r _ ht1 _ _ _ ha5' ha6' hs0' hs1'
        simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs21_reg]
        exact hs20_reg r ht1 hs0' hs1' ha5' ha6'
      · intro a ha
        simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs21_mem]
        exact hs16_agree a ha
    | succ k' =>
      -- Branch TAKEN: pc = base + 4 * 10 -> apply IH!
      have hne0 : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
          bv64_bne_iff (k' + 1) 0 (by omega) (by decide)]
        simp
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 10) := by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, hne0, ↓reduceIte, pc_setPC, hs20_pc]
        rw [bv64_add_sext13 (base + 4 * 20) (-40) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs21_reg : ∀ r, s21.getReg r = s20.getReg r := fun r => by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, hne0, ↓reduceIte, MachineState.getReg_setPC]
      have hs21_mem : ∀ a, s21.getMem a = s16.getMem a := fun a => by
        simp only [s21, execInstrBr, hs20_a6, getReg_x0, hne0, ↓reduceIte, MachineState.getMem_setPC, hs20_mem]
      have hrec := ih (Nat.succ_pos k') (start + 1) (by omega) (hashLoNode ans) s21
        hs21_pc
        (by rw [hs21_reg, hs20_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
        (by rw [hs21_reg, hs20_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide), hra])
        (by rw [hs21_reg, hs20_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide), ht0])
        (by rw [hs21_reg, hs20_reg rA0 (by decide) (by decide) (by decide) (by decide) (by decide), ha0])
        (by rw [hs21_reg, hs20_reg rA1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1])
        (by rw [hs21_reg, hs20_reg rA2 (by decide) (by decide) (by decide) (by decide) (by decide), ha2])
        (by rw [hs21_reg, hs20_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
        (by rw [hs21_reg, hs20_a5])
        (by rw [hs21_reg, hs20_a6])
        (by rw [hs21_reg, hs20_s0])
        (by rw [hs21_reg, hs20_s1])
        (by rw [hs21_mem, hs16_m1])
        (by rw [hs21_mem, hs16_m47.1])
        (by rw [hs21_mem, hs16_m47.2.1])
        (by rw [hs21_mem, hs16_m47.2.2.1])
        (by rw [hs21_mem, hs16_m47.2.2.2])
      refine hrec.conseq_post fun res s' hs' => ?_
      rcases hs' with ⟨hpc', hs0', hs1', ha5', ha6', hregs', hmem'⟩
      refine ⟨hpc', hs0', hs1', by rw [ha5']; exact congrArg (BitVec.ofNat 64) (by omega), ha6', ?_, ?_⟩
      · intro r ht0' ht1' ha0' ha1' ha2' ha5'' ha6'' hs0'' hs1''
        rw [hregs' r ht0' ht1' ha0' ha1' ha2' ha5'' ha6'' hs0'' hs1'', hs21_reg,
          hs20_reg r ht1' hs0'' hs1'' ha5'' ha6'']
      · intro a ha
        rw [hmem' a ha, hs21_mem, hs16_agree a ha]

/-- Full specification of `subWotsChain` (handles both `steps = 0` and `steps > 0`). -/
theorem subWotsChain_runs {img : Image} {base retPC layer tree leaf chain start steps : Nat}
    {x : Node} {s : MachineState}
    (hcode : CodeAt img base subWotsChain) (hbase : base + 88 < 2 ^ 64)
    (hl : layer < 256) (hleaf : leaf < 65536) (hc : chain < 256) (htree : tree < 2 ^ 64)
    (hstart : start + steps ≤ 256)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (ha3 : s.getReg rA3 = hdr0 9 layer leaf (chain * 256))
    (ha4 : s.getReg rA4 = BitVec.ofNat 64 tree)
    (ha5 : s.getReg rA5 = BitVec.ofNat 64 start)
    (ha6 : s.getReg rA6 = BitVec.ofNat 64 steps)
    (hs0 : s.getReg rS0 = nodeLo x)
    (hs1 : s.getReg rS1 = nodeHi x) :
    RunsP img s (wotsChain layer tree leaf chain start steps x)
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rS0 = nodeLo res ∧
        s'.getReg rS1 = nodeHi res ∧
        s'.getReg rA5 = BitVec.ofNat 64 (start + steps) ∧
        s'.getReg rA6 = 0#64 ∧
        (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
              r ≠ rS0 → r ≠ rS1 → s'.getReg r = s.getReg r) ∧
        MemAgree OutsideScratch s s')
      (11 + 11 * steps) (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * steps) := by
  cases steps with
  | zero =>
    -- [0] BEQ taken -> [21] JALR (2 steps total ≤ 11)
    refine RunsP.conseq (s1 := 2) (c1 := 2) ?_ (fun _ _ h => h) (by omega) (by omega)
    refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) (by trivial) (by decide) rfl ?_
    set s1 := execInstrBr s (.BEQ rA6 rZero (imm13 84))
    have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 21) := by
      simp only [s1, execInstrBr, ha6, getReg_x0, show (BitVec.ofNat 64 0 == 0#64) = true by decide,
        ↓reduceIte, pc_setPC, hpc]
      rw [bv64_add_sext13 base 84 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs1_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by
      simp only [s1, execInstrBr, ha6, getReg_x0, show (BitVec.ofNat 64 0 == 0#64) = true by decide,
        ↓reduceIte, MachineState.getReg_setPC]
    have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
      simp only [s1, execInstrBr, ha6, getReg_x0, show (BitVec.ofNat 64 0 == 0#64) = true by decide,
        ↓reduceIte, MachineState.getMem_setPC]
    refine RunsP.step_alu hcode (k := 21) rfl hs1_pc (by omega) trivial (by decide) rfl ?_
    simp only [wotsChain]
    refine RunsP.ret ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [execInstrBr, pc_setPC, hs1_reg, hra, sext12_nat 0 (by decide),
        bv64_add_ofNat retPC 0 (by omega), Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
    · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs1_reg, hs0]
    · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs1_reg, hs1]
    · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs1_reg, ha5, Nat.add_zero]
    · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs1_reg, ha6]
    · intro r _ _ _ _ _ _ _ _ _
      simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs1_reg]
    · intro a _
      simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1_mem]
  | succ k =>
    -- [0] BEQ not taken, [1..9] setup (10 steps), then `subWotsChain_loop`
    have hbd_m : 0x2008 + 8 ≤ MEMORY_BYTES ∧ 0x2020 + 8 ≤ MEMORY_BYTES ∧
        0x2028 + 8 ≤ MEMORY_BYTES ∧ 0x2030 + 8 ≤ MEMORY_BYTES ∧
        0x2038 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
    rw [show 11 + 11 * (k + 1) =
          ((((((((((1 + 11 * (k + 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1) =
          ((((((((((1 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    have heq0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
        bv64_beq_iff (k + 1) 0 (by omega) (by decide)]
      simp
    -- [0] BEQ not taken
    refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) (by trivial) (by decide) rfl ?_
    set s1 := execInstrBr s (.BEQ rA6 rZero (imm13 84))
    have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
      simp only [s1, execInstrBr, ha6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte, pc_setPC, hpc,
        bv64_add_4 base (by omega)]
    have hs1_reg : ∀ r, s1.getReg r = s.getReg r := fun r => by
      simp only [s1, execInstrBr, ha6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
    have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
      simp only [s1, execInstrBr, ha6, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
    -- [1..5] SD QBUF1[1], QBUF1[4..7]
    refine RunsP.step_sd hcode (k := 1) rfl hs1_pc (by omega)
      (by rw [hs1_reg, hgp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
      (by decide) hbd_m.1 ?_
    set s2 := (s1.setMem (BitVec.ofNat 64 0x2008) (s1.getReg rA4)).setPC (s1.pc + 4)
    have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
      simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
    refine RunsP.step_sd hcode (k := 2) rfl hs2_pc (by omega)
      (by simp only [s2, MachineState.getReg_setPC, getReg_setMem, hs1_reg, hgp,
            sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
      (by decide) hbd_m.2.1 ?_
    set s3 := (s2.setMem (BitVec.ofNat 64 0x2020) (s2.getReg rZero)).setPC (s2.pc + 4)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
      simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
    refine RunsP.step_sd hcode (k := 3) rfl hs3_pc (by omega)
      (by simp only [s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_reg, hgp,
            sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
      (by decide) hbd_m.2.2.1 ?_
    set s4 := (s3.setMem (BitVec.ofNat 64 0x2028) (s3.getReg rZero)).setPC (s3.pc + 4)
    have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
      simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
    refine RunsP.step_sd hcode (k := 4) rfl hs4_pc (by omega)
      (by simp only [s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_reg, hgp,
            sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
      (by decide) hbd_m.2.2.2.1 ?_
    set s5 := (s4.setMem (BitVec.ofNat 64 0x2030) (s4.getReg rZero)).setPC (s4.pc + 4)
    have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
      simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
    refine RunsP.step_sd hcode (k := 5) rfl hs5_pc (by omega)
      (by simp only [s5, s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_reg, hgp,
            sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
      (by decide) hbd_m.2.2.2.2 ?_
    set s6 := (s5.setMem (BitVec.ofNat 64 0x2038) (s5.getReg rZero)).setPC (s5.pc + 4)
    have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
      simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
    -- [6..9] ADDI t0, a0, a1, a2
    refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) trivial (by decide) rfl ?_
    set s7 := execInstrBr s6 (.ADDI rT0 rZero (imm12 0))
    have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
      simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
    refine RunsP.step_alu hcode (k := 7) rfl hs7_pc (by omega) trivial (by decide) rfl ?_
    set s8 := execInstrBr s7 (.ADDI rA0 rGp (imm12 0))
    have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
      simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
    refine RunsP.step_alu hcode (k := 8) rfl hs8_pc (by omega) trivial (by decide) rfl ?_
    set s9 := execInstrBr s8 (.ADDI rA1 rZero (imm12 64))
    have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
      simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
    refine RunsP.step_alu hcode (k := 9) rfl hs9_pc (by omega) trivial (by decide) rfl ?_
    set s10 := execInstrBr s9 (.ADDI rA2 rGp (imm12 64))
    have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
      simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
    have hs6_reg : ∀ r, s6.getReg r = s.getReg r := fun r => by
      simp only [s6, s5, s4, s3, s2, MachineState.getReg_setPC, getReg_setMem, hs1_reg]
    have hs10_reg : ∀ r, r ≠ rT0 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s10.getReg r = s.getReg r := by
      intro r ht0 ha0 ha1 ha2
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get ha2.symm, reg_ne_get ha1.symm, reg_ne_get ha0.symm, reg_ne_get ht0.symm, hs6_reg]
    have hs10_t0 : s10.getReg rT0 = 0#64 := by
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
        reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
        getReg_x0, bv64_zero_imm12 0 (by decide)]
    have hs10_a0 : s10.getReg rA0 = BitVec.ofNat 64 0x2000 := by
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
        reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
        hs6_reg, hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]
    have hs10_a1 : s10.getReg rA1 = BitVec.ofNat 64 64 := by
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
        getReg_x0, bv64_zero_imm12 64 (by decide)]
    have hs10_a2 : s10.getReg rA2 = BitVec.ofNat 64 0x2040 := by
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
        reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
        hs6_reg, hgp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]
    have hs10_mem_eq : ∀ a, s10.getMem a = s6.getMem a := fun a => by
      simp only [s10, s9, s8, s7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs10_agree : MemAgree OutsideScratch s s10 := by
      intro a ha
      rw [hs10_mem_eq]
      have hne : ∀ k, ¬ OutsideScratch k → k < 2 ^ 64 → a ≠ BitVec.ofNat 64 k := by
        intro k hk hlt heq
        have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
        exact hk (hnat ▸ ha)
      simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
        MachineState.getMem_setMem_ne (hne 0x2038 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2030 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2028 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2020 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2008 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        hs1_mem]
    have hloop := subWotsChain_loop hcode hbase hl hleaf hc htree hret_al hret_bd
      (k + 1) (Nat.succ_pos k) start hstart x s10 hs10_pc
      (by rw [hs10_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
      (by rw [hs10_reg rRa (by decide) (by decide) (by decide) (by decide), hra])
      hs10_t0 hs10_a0 hs10_a1 hs10_a2
      (by rw [hs10_reg rA3 (by decide) (by decide) (by decide) (by decide), ha3])
      (by rw [hs10_reg rA5 (by decide) (by decide) (by decide) (by decide), ha5])
      (by rw [hs10_reg rA6 (by decide) (by decide) (by decide) (by decide), ha6])
      (by rw [hs10_reg rS0 (by decide) (by decide) (by decide) (by decide), hs0])
      (by rw [hs10_reg rS1 (by decide) (by decide) (by decide) (by decide), hs1])
      (by rw [hs10_mem_eq]; simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
            MachineState.getMem_setMem_eq, hs1_reg, ha4])
      (by rw [hs10_mem_eq]; simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_eq, getReg_x0])
      (by rw [hs10_mem_eq]; simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
            MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_eq, getReg_x0])
      (by rw [hs10_mem_eq]; simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
            MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_eq, getReg_x0])
      (by rw [hs10_mem_eq]; simp only [s6, s5, s4, s3, s2, MachineState.getMem_setPC,
            MachineState.getMem_setMem_eq, getReg_x0])
    refine hloop.conseq_post fun res s' hs' => ?_
    rcases hs' with ⟨hpc', hs0', hs1', ha5', ha6', hregs', hmem'⟩
    refine ⟨hpc', hs0', hs1', ha5', ha6', ?_, hs10_agree.trans hmem'⟩
    intro r ht0' ht1' ha0' ha1' ha2' ha5'' ha6'' hs0'' hs1''
    rw [hregs' r ht0' ht1' ha0' ha1' ha2' ha5'' ha6'' hs0'' hs1'',
      hs10_reg r ht0' ha0' ha1' ha2']

/-! ### 3. `subWotsSum` (23 instructions) -/

def subWotsSum : List Instr :=
  [ .ADDI rA0 rZero (imm12 0),       -- [0] sum = 0
    .ADDI rA1 rS0 (imm12 0),         -- [1] lo = d_lo
    .ADDI rA2 rS1 (imm12 0),         -- [2] hi = d_hi
    .ADDI rT0 rZero (imm12 0),       -- [3] j = 0
    .ADDI rT4 rZero (imm12 21),      -- [4] limit = 21
    -- ws_loop [5]:
    .SLTIU rT1 rT0 (imm12 2),        -- [5] t1 = (j < 2) ? 1 : 0
    .BNE rT1 rZero (imm13 32),       -- [6] if j < 2 goto ws_w7 [14]
    -- width 6 [7..13]:
    .ANDI rT2 rA1 (imm12 63),        -- [7]
    .ADD rA0 rA0 rT2,                -- [8]
    .SRLI rA1 rA1 6#6,               -- [9]
    .SLLI rT3 rA2 58#6,              -- [10]
    .OR rA1 rA1 rT3,                 -- [11]
    .SRLI rA2 rA2 6#6,               -- [12]
    .JAL rZero (imm21 28),           -- [13] goto ws_next [20]
    -- ws_w7 [14..19]:
    .ANDI rT2 rA1 (imm12 127),       -- [14]
    .ADD rA0 rA0 rT2,                -- [15]
    .SRLI rA1 rA1 7#6,               -- [16]
    .SLLI rT3 rA2 57#6,              -- [17]
    .OR rA1 rA1 rT3,                 -- [18]
    .SRLI rA2 rA2 7#6,               -- [19]
    -- ws_next [20..22]:
    .ADDI rT0 rT0 (imm12 1),         -- [20] j += 1
    .BNE rT0 rT4 (imm13 (-64)),      -- [21] if j != 21 goto ws_loop [5]
    .JALR rZero rRa (imm12 0) ]      -- [22] return

theorem subWotsSum_supported : ∀ i ∈ subWotsSum, Supported i := by
  intro i hi
  simp only [subWotsSum, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- Helper: partial sum of WOTS digits from `j` to `20`. -/
private def wotsRemSum (d : Node) (j : Nat) : Nat :=
  ∑ i ∈ Finset.Ico j WOTS_LEN, wotsDigit d i

private theorem wotsRemSum_zero (d : Node) : wotsRemSum d 0 = wotsDigitSum d := by
  unfold wotsRemSum wotsDigitSum
  rw [Nat.Ico_zero_eq_range]

private theorem wotsRemSum_step (d : Node) (j : Nat) (hj : j < WOTS_LEN) :
    wotsRemSum d j = wotsDigit d j + wotsRemSum d (j + 1) := by
  unfold wotsRemSum
  rw [Finset.sum_eq_sum_Ico_succ_bot hj]

private theorem wotsRemSum_21 (d : Node) : wotsRemSum d 21 = 0 := by
  simp [wotsRemSum, WOTS_LEN]

private theorem wotsDigit_le_127 (d : Node) (j : Nat) : wotsDigit d j ≤ 127 := by
  unfold wotsDigit wotsWidth
  split_ifs
  · have := Nat.mod_lt (d.toNat >>> wotsBitOffset j) (by decide : 0 < 2 ^ 7); omega
  · have := Nat.mod_lt (d.toNat >>> wotsBitOffset j) (by decide : 0 < 2 ^ 6); omega

private theorem wotsBitOffset_succ (j : Nat) :
    wotsBitOffset (j + 1) = wotsBitOffset j + wotsWidth j := by
  unfold wotsBitOffset wotsWidth
  split_ifs <;> omega

/-- Loop invariant for `subWotsSum` starting at `[5]` (`ws_loop`). -/
private theorem subWotsSum_loop {img : Image} {base retPC : Nat} {d : Node}
    (hcode : CodeAt img base subWotsSum) (hbase : base + 92 < 2 ^ 64)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64) :
    ∀ (rem : Nat) (hrem : 0 < rem) (hrem21 : rem ≤ 21) (acc : Nat) (hacc : acc ≤ 127 * (21 - rem))
      (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 5) →
      s.getReg rRa = BitVec.ofNat 64 retPC →
      s.getReg rA0 = BitVec.ofNat 64 acc →
      s.getReg rA1 = nodeLo (d >>> wotsBitOffset (21 - rem)) →
      s.getReg rA2 = nodeHi (d >>> wotsBitOffset (21 - rem)) →
      s.getReg rT0 = BitVec.ofNat 64 (21 - rem) →
      s.getReg rT4 = BitVec.ofNat 64 21 →
      RunsP img s (pure ())
        (fun _ s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rA0 = BitVec.ofNat 64 (acc + wotsRemSum d (21 - rem)) ∧
          (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s'.getReg r = s.getReg r) ∧
          (∀ a, s'.getMem a = s.getMem a))
        (1 + 11 * rem) (1 + 11 * rem) := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk21 acc hacc s hpc hra ha0 ha1 ha2 ht0 ht4
    set j := 21 - (k + 1)
    have hj_lt : j < WOTS_LEN := by dsimp [j, WOTS_LEN]; omega
    have hrem_eq : wotsRemSum d j = wotsDigit d j + wotsRemSum d (j + 1) := wotsRemSum_step d j hj_lt
    -- [5] SLTIU rT1, rT0, 2
    have hstep_split : ∀ (s_next : MachineState),
        s_next.pc = BitVec.ofNat 64 (base + 4 * 20) →
        s_next.getReg rA0 = BitVec.ofNat 64 (acc + wotsDigit d j) →
        s_next.getReg rA1 = nodeLo (d >>> wotsBitOffset (j + 1)) →
        s_next.getReg rA2 = nodeHi (d >>> wotsBitOffset (j + 1)) →
        (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
              s_next.getReg r = s.getReg r) →
        (∀ a, s_next.getMem a = s.getMem a) →
        RunsP img s_next (pure ())
          (fun _ s' =>
            s'.pc = BitVec.ofNat 64 retPC ∧
            s'.getReg rA0 = BitVec.ofNat 64 (acc + wotsRemSum d j) ∧
            (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
                  r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s'.getReg r = s.getReg r) ∧
            (∀ a, s'.getMem a = s.getMem a))
          (1 + 11 * k + 2) (1 + 11 * k + 2) := by
      intro s20 hs20_pc hs20_a0 hs20_a1 hs20_a2 hs20_reg hs20_mem
      -- [20] ADDI rT0, rT0, 1
      refine RunsP.step_alu hcode (k := 20) rfl hs20_pc (by omega) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.ADDI rT0 rT0 (imm12 1))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
      have hs21_t0 : s21.getReg rT0 = BitVec.ofNat 64 (j + 1) := by
        simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT0 ≠ .x0 by decide),
          hs20_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ht0, sext12_nat 1 (by decide), bv64_add_ofNat j 1 (by omega)]
      have hs21_t4 : s21.getReg rT4 = BitVec.ofNat 64 21 := by
        simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT0 ≠ rT4 by decide),
          hs20_reg rT4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht4]
      -- [21] BNE rT0, rT4, -64
      refine RunsP.step_alu hcode (k := 21) rfl hs21_pc (by omega) (by trivial) (by decide) rfl ?_
      set s22 := execInstrBr s21 (.BNE rT0 rT4 (imm13 (-64)))
      cases k with
      | zero =>
        have hj21 : j + 1 = 21 := by omega
        have hbne : (BitVec.ofNat 64 (j + 1) != BitVec.ofNat 64 21) = false := by
          rw [hj21]; decide
        have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 22) := by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs21_pc, bv64_add_4_mul base 21 (by omega)]
        have hs22_reg : ∀ r, s22.getReg r = s21.getReg r := fun r => by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getReg_setPC]
        have hs22_mem : ∀ a, s22.getMem a = s.getMem a := fun a => by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getMem_setPC]
          simp only [s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs20_mem]
        have hs22_ra : s22.getReg rRa = BitVec.ofNat 64 retPC := by
          rw [hs22_reg]; simp only [s21, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rT0 ≠ rRa by decide)]
          rw [hs20_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra]
        refine RunsP.step_alu hcode (k := 22) rfl hs22_pc (by omega) trivial (by decide) rfl ?_
        refine RunsP.ret ?_
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [execInstrBr, pc_setPC, hs22_ra, sext12_nat 0 (by decide),
            bv64_add_ofNat retPC 0 (by omega), Nat.add_zero, bv64_and_not1 retPC hret_al hret_bd]
        · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs22_reg]
          simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT0 ≠ rA0 by decide), hs20_a0]
          rw [hrem_eq, hj21, wotsRemSum_21, Nat.add_zero]
        · intro r ht0' ht1' ht2' ht3' ht4' ha0' ha1' ha2'
          simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs22_reg]
          simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get ht0'.symm]
          exact hs20_reg r ht1' ht2' ht3' ha0' ha1' ha2'
        · intro a
          simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs22_mem]
      | succ k' =>
        have hbne : (BitVec.ofNat 64 (j + 1) != BitVec.ofNat 64 21) = true := by
          rw [bv64_bne_iff (j + 1) 21 (by omega) (by decide)]; simp; omega
        have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 5) := by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, ↓reduceIte, pc_setPC, hs21_pc]
          rw [bv64_add_sext13 (base + 4 * 21) (-64) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hs22_reg : ∀ r, s22.getReg r = s21.getReg r := fun r => by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs22_mem : ∀ a, s22.getMem a = s.getMem a := fun a => by
          simp only [s22, execInstrBr, hs21_t0, hs21_t4, hbne, ↓reduceIte, MachineState.getMem_setPC]
          simp only [s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs20_mem]
        have hj_next : 21 - (k' + 1) = j + 1 := by omega
        have hwd := wotsDigit_le_127 d j
        have hrec := ih (Nat.succ_pos k') (by omega) (acc + wotsDigit d j) (by omega) s22
          hs22_pc
          (by rw [hs22_reg]; simp only [s21, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rT0 ≠ rRa by decide)]
              rw [hs20_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
          (by rw [hs22_reg]; simp only [s21, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rT0 ≠ rA0 by decide), hs20_a0])
          (by rw [hs22_reg]; simp only [s21, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rT0 ≠ rA1 by decide), hs20_a1, hj_next])
          (by rw [hs22_reg]; simp only [s21, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rT0 ≠ rA2 by decide), hs20_a2, hj_next])
          (by rw [hs22_reg, hs21_t0, hj_next])
          (by rw [hs22_reg, hs21_t4])
        refine hrec.conseq_post fun _ s' hs' => ?_
        rcases hs' with ⟨hpc', ha0', hregs', hmem'⟩
        refine ⟨hpc', ?_, ?_, fun a => by rw [hmem' a, hs22_mem a]⟩
        · rw [ha0', hrem_eq, hj_next]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro r ht0' ht1' ht2' ht3' ht4' ha0'' ha1'' ha2''
          rw [hregs' r ht0' ht1' ht2' ht3' ht4' ha0'' ha1'' ha2'', hs22_reg]
          simp only [s21, execInstrBr, MachineState.getReg_setPC, reg_ne_get ht0'.symm]
          exact hs20_reg r ht1' ht2' ht3' ha0'' ha1'' ha2''
    -- Now execute [5], [6], and either [7..13] (9 steps total to [20]) or [14..19] (8 steps total ≤ 9 to [20])!
    by_cases hj2 : j < 2
    · -- Branch taken to [14] (`ws_w7`): 8 steps to [20], weaken to 9!
      refine RunsP.conseq (s1 := 1 + 11 * k + 10) (c1 := 1 + 11 * k + 10) ?_
        (fun _ _ h => h) (by omega) (by omega)
      -- [5] SLTIU rT1, rT0, 2 -> 1
      refine RunsP.step_alu hcode (k := 5) rfl hpc (by omega) trivial (by decide) rfl ?_
      set s6 := execInstrBr s (.SLTIU rT1 rT0 (imm12 2))
      have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
        simp only [s6, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
      have hs6_t1 : s6.getReg rT1 = 1#64 := by
        simp only [s6, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          ht0, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by omega) (by decide), hj2, decide_true,
          ↓reduceIte]; rfl
      -- [6] BNE rT1, rZero, 32 -> taken -> [14]
      refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) (by trivial) (by decide) rfl ?_
      set s14 := execInstrBr s6 (.BNE rT1 rZero (imm13 32))
      have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
        simp only [s14, execInstrBr, hs6_t1, getReg_x0, show (1#64 != 0#64) = true by decide,
          ↓reduceIte, pc_setPC, hs6_pc]
        rw [bv64_add_sext13 (base + 4 * 6) 32 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      -- [14..19]: ANDI 127, ADD, SRLI 7, SLLI 57, OR, SRLI 7
      refine RunsP.step_alu hcode (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
      set s15 := execInstrBr s14 (.ANDI rT2 rA1 (imm12 127))
      have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
        simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
      refine RunsP.step_alu hcode (k := 15) rfl hs15_pc (by omega) trivial (by decide) rfl ?_
      set s16 := execInstrBr s15 (.ADD rA0 rA0 rT2)
      have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
        simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
      refine RunsP.step_alu hcode (k := 16) rfl hs16_pc (by omega) trivial (by decide) rfl ?_
      set s17 := execInstrBr s16 (.SRLI rA1 rA1 7#6)
      have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
        simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
      refine RunsP.step_alu hcode (k := 17) rfl hs17_pc (by omega) trivial (by decide) rfl ?_
      set s18 := execInstrBr s17 (.SLLI rT3 rA2 57#6)
      have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
        simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
      refine RunsP.step_alu hcode (k := 18) rfl hs18_pc (by omega) trivial (by decide) rfl ?_
      set s19 := execInstrBr s18 (.OR rA1 rA1 rT3)
      have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
        simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
      refine RunsP.step_alu hcode (k := 19) rfl hs19_pc (by omega) trivial (by decide) rfl ?_
      set s20 := execInstrBr s19 (.SRLI rA2 rA2 7#6)
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
      have hs14_reg : ∀ r, r ≠ rT1 → s14.getReg r = s.getReg r := fun r hr => by
        simp only [s14, execInstrBr, hs6_t1, getReg_x0, show (1#64 != 0#64) = true by decide,
          ↓reduceIte, MachineState.getReg_setPC]
        simp only [s6, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hmax : wotsMaxDigit j = 127 := by simp [wotsMaxDigit, hj2]
      have hdig := wotsDigit_from_shift d j hj_lt
      rw [hmax] at hdig
      have hsh := shift128_step (d >>> wotsBitOffset j) 7 (by decide) (by decide)
      have hoff_eq : wotsBitOffset (j + 1) = wotsBitOffset j + 7 := by
        rw [wotsBitOffset_succ]; simp [wotsWidth, hj2]
      have hd_sh : (d >>> wotsBitOffset j) >>> 7 = d >>> wotsBitOffset (j + 1) := by
        rw [hoff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (7 + i) = wotsBitOffset j + 7 + i by omega]
      refine hstep_split s20 hs20_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s20, s19, s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
          reg_ne_get (show rT3 ≠ rA0 by decide), reg_eq_get (show rA0 ≠ .x0 by decide),
          reg_ne_get (show rT2 ≠ rA0 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
          hs14_reg rA0 (by decide), hs14_reg rA1 (by decide), ha0, ha1,
          sext12_nat 127 (by decide), hdig,
          bv64_add_ofNat acc (wotsDigit d j) (by have := wotsDigit_le_127 d j; omega)]
      · simp only [s20, s19, s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
          reg_ne_get (show rT3 ≠ rA1 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          reg_ne_get (show rA1 ≠ rA2 by decide), reg_ne_get (show rA0 ≠ rA1 by decide),
          reg_ne_get (show rA0 ≠ rA2 by decide), reg_ne_get (show rT2 ≠ rA1 by decide),
          reg_ne_get (show rT2 ≠ rA2 by decide), hs14_reg rA1 (by decide),
          hs14_reg rA2 (by decide), ha1, ha2, show (7#6 : BitVec 6).toNat = 7 by decide,
          show (57#6 : BitVec 6).toNat = 57 by decide]
        rw [show (57 : Nat) = 64 - 7 by decide, hsh.1, hd_sh]
      · simp only [s20, s19, s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rA2 by decide),
          reg_ne_get (show rT3 ≠ rA2 by decide), reg_ne_get (show rA0 ≠ rA2 by decide),
          reg_ne_get (show rT2 ≠ rA2 by decide), hs14_reg rA2 (by decide), ha2,
          show (7#6 : BitVec 6).toNat = 7 by decide, hsh.2, hd_sh]
      · intro r ht1' ht2' ht3' ha0' ha1' ha2'
        simp only [s20, s19, s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get ha2'.symm, reg_ne_get ha1'.symm, reg_ne_get ht3'.symm,
          reg_ne_get ha0'.symm, reg_ne_get ht2'.symm]
        exact hs14_reg r ht1'
      · intro a
        simp only [s20, s19, s18, s17, s16, s15, s14, execInstrBr, hs6_t1, getReg_x0,
          show (1#64 != 0#64) = true by decide, ↓reduceIte,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · -- Branch NOT taken: [7..13] (width 6 + JAL to [20]): 9 steps to [20]
      rw [show 1 + 11 * (k + 1) = (((((((((1 + 11 * k + 2) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      -- [5] SLTIU rT1, rT0, 2 -> 0
      refine RunsP.step_alu hcode (k := 5) rfl hpc (by omega) trivial (by decide) rfl ?_
      set s6 := execInstrBr s (.SLTIU rT1 rT0 (imm12 2))
      have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
        simp only [s6, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
      have hs6_t1 : s6.getReg rT1 = 0#64 := by
        simp only [s6, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          ht0, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by omega) (by decide), hj2, decide_false,
          Bool.false_eq_true, ↓reduceIte]; rfl
      -- [6] BNE not taken -> [7]
      refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) (by trivial) (by decide) rfl ?_
      set s7 := execInstrBr s6 (.BNE rT1 rZero (imm13 32))
      have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
        simp only [s7, execInstrBr, hs6_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs6_pc, bv64_add_4_mul base 6 (by omega)]
      -- [7..13]: ANDI 63, ADD, SRLI 6, SLLI 58, OR, SRLI 6, JAL +28 -> [20]
      refine RunsP.step_alu hcode (k := 7) rfl hs7_pc (by omega) trivial (by decide) rfl ?_
      set s8 := execInstrBr s7 (.ANDI rT2 rA1 (imm12 63))
      have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
        simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
      refine RunsP.step_alu hcode (k := 8) rfl hs8_pc (by omega) trivial (by decide) rfl ?_
      set s9 := execInstrBr s8 (.ADD rA0 rA0 rT2)
      have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
        simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
      refine RunsP.step_alu hcode (k := 9) rfl hs9_pc (by omega) trivial (by decide) rfl ?_
      set s10 := execInstrBr s9 (.SRLI rA1 rA1 6#6)
      have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
        simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
      refine RunsP.step_alu hcode (k := 10) rfl hs10_pc (by omega) trivial (by decide) rfl ?_
      set s11 := execInstrBr s10 (.SLLI rT3 rA2 58#6)
      have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
        simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
      refine RunsP.step_alu hcode (k := 11) rfl hs11_pc (by omega) trivial (by decide) rfl ?_
      set s12 := execInstrBr s11 (.OR rA1 rA1 rT3)
      have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
        simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul base 11 (by omega)]
      refine RunsP.step_alu hcode (k := 12) rfl hs12_pc (by omega) trivial (by decide) rfl ?_
      set s13 := execInstrBr s12 (.SRLI rA2 rA2 6#6)
      have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
        simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
      refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) (by trivial) (by decide) rfl ?_
      set s20 := execInstrBr s13 (.JAL rZero (imm21 28))
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, pc_setPC, hs13_pc]
        rw [bv64_add_sext21 (base + 4 * 13) 28 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs7_reg : ∀ r, r ≠ rT1 → s7.getReg r = s.getReg r := fun r hr => by
        simp only [s7, execInstrBr, hs6_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s6, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hmax : wotsMaxDigit j = 63 := by simp [wotsMaxDigit, hj2]
      have hdig := wotsDigit_from_shift d j hj_lt
      rw [hmax] at hdig
      have hsh := shift128_step (d >>> wotsBitOffset j) 6 (by decide) (by decide)
      have hoff_eq : wotsBitOffset (j + 1) = wotsBitOffset j + 6 := by
        rw [wotsBitOffset_succ]; simp [wotsWidth, hj2]
      have hd_sh : (d >>> wotsBitOffset j) >>> 6 = d >>> wotsBitOffset (j + 1) := by
        rw [hoff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (6 + i) = wotsBitOffset j + 6 + i by omega]
      refine hstep_split s20 hs20_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s20, s13, s12, s11, s10, s9, s8, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
          reg_ne_get (show rT3 ≠ rA0 by decide), reg_eq_get (show rA0 ≠ .x0 by decide),
          reg_ne_get (show rT2 ≠ rA0 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
          hs7_reg rA0 (by decide), hs7_reg rA1 (by decide), ha0, ha1,
          sext12_nat 63 (by decide), hdig,
          bv64_add_ofNat acc (wotsDigit d j) (by have := wotsDigit_le_127 d j; omega)]
      · simp only [s20, s13, s12, s11, s10, s9, s8, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
          reg_ne_get (show rT3 ≠ rA1 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          reg_ne_get (show rA1 ≠ rA2 by decide), reg_ne_get (show rA0 ≠ rA1 by decide),
          reg_ne_get (show rA0 ≠ rA2 by decide), reg_ne_get (show rT2 ≠ rA1 by decide),
          reg_ne_get (show rT2 ≠ rA2 by decide), hs7_reg rA1 (by decide),
          hs7_reg rA2 (by decide), ha1, ha2, show (6#6 : BitVec 6).toNat = 6 by decide,
          show (58#6 : BitVec 6).toNat = 58 by decide]
        rw [show (58 : Nat) = 64 - 6 by decide, hsh.1, hd_sh]
      · simp only [s20, s13, s12, s11, s10, s9, s8, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rA2 by decide),
          reg_ne_get (show rT3 ≠ rA2 by decide), reg_ne_get (show rA0 ≠ rA2 by decide),
          reg_ne_get (show rT2 ≠ rA2 by decide), hs7_reg rA2 (by decide), ha2,
          show (6#6 : BitVec 6).toNat = 6 by decide, hsh.2, hd_sh]
      · intro r ht1' ht2' ht3' ha0' ha1' ha2'
        simp only [s20, s13, s12, s11, s10, s9, s8, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get ha2'.symm, reg_ne_get ha1'.symm, reg_ne_get ht3'.symm,
          reg_ne_get ha0'.symm, reg_ne_get ht2'.symm]
        exact hs7_reg r ht1'
      · intro a
        simp only [s20, s13, s12, s11, s10, s9, s8, s7, execInstrBr, hs6_t1, getReg_x0,
          show (0#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

/-- Full specification of `subWotsSum`: computes `wotsDigitSum d` in `a0` in ≤ 237 steps/cycles,
preserving `s0..s11, a3..a7, sp, gp, t5, t6` and ALL memory. -/
theorem subWotsSum_runs {img : Image} {base retPC : Nat} {d : Node} {s : MachineState}
    (hcode : CodeAt img base subWotsSum) (hbase : base + 92 < 2 ^ 64)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (hs0 : s.getReg rS0 = nodeLo d)
    (hs1 : s.getReg rS1 = nodeHi d) :
    RunsP img s (pure ())
      (fun _ s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rA0 = BitVec.ofNat 64 (wotsDigitSum d) ∧
        (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s'.getReg r = s.getReg r) ∧
        (∀ a, s'.getMem a = s.getMem a))
      237 237 := by
  rw [show (237 : Nat) = (((((1 + 11 * 21) + 1) + 1) + 1) + 1) + 1 by omega]
  -- [0..4] ADDI a0, a1, a2, t0, t4
  refine RunsP.step_alu hcode (k := 0) rfl (by simpa using hpc) (by omega) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rA0 rZero (imm12 0))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4 base (by omega)]
  refine RunsP.step_alu hcode (k := 1) rfl hs1_pc (by omega) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rA1 rS0 (imm12 0))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_alu hcode (k := 2) rfl hs2_pc (by omega) trivial (by decide) rfl ?_
  set s3 := execInstrBr s2 (.ADDI rA2 rS1 (imm12 0))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  refine RunsP.step_alu hcode (k := 3) rfl hs3_pc (by omega) trivial (by decide) rfl ?_
  set s4 := execInstrBr s3 (.ADDI rT0 rZero (imm12 0))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
  refine RunsP.step_alu hcode (k := 4) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
  set s5 := execInstrBr s4 (.ADDI rT4 rZero (imm12 21))
  have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
    simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
  have hs5_reg : ∀ r, r ≠ rT0 → r ≠ rT4 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s5.getReg r = s.getReg r := by
    intro r ht0 ht4 ha0 ha1 ha2
    simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get ht4.symm, reg_ne_get ht0.symm, reg_ne_get ha2.symm, reg_ne_get ha1.symm, reg_ne_get ha0.symm]
  have hs5_mem : ∀ a, s5.getMem a = s.getMem a := fun a => by
    simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hloop := subWotsSum_loop (d := d) hcode hbase hret_al hret_bd 21 (by decide) le_rfl 0 (by decide) s5
    hs5_pc
    (by rw [hs5_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide), hra])
    (by simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT4 ≠ rA0 by decide), reg_ne_get (show rT0 ≠ rA0 by decide),
          reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
          reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT4 ≠ rA1 by decide), reg_ne_get (show rT0 ≠ rA1 by decide),
          reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
          reg_ne_get (show rA0 ≠ rS0 by decide), hs0, sext12_nat 0 (by decide), BitVec.add_zero]
        simp [wotsBitOffset])
    (by simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT4 ≠ rA2 by decide), reg_ne_get (show rT0 ≠ rA2 by decide),
          reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rS1 by decide),
          reg_ne_get (show rA0 ≠ rS1 by decide), hs1, sext12_nat 0 (by decide), BitVec.add_zero]
        simp [wotsBitOffset])
    (by simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT4 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rT4 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 21 (by decide)])
  refine hloop.conseq_post fun _ s' hs' => ?_
  rcases hs' with ⟨hpc', ha0', hregs', hmem'⟩
  refine ⟨hpc', ?_, ?_, fun a => by rw [hmem' a, hs5_mem a]⟩
  · simpa [wotsRemSum_zero] using ha0'
  · intro r ht0' ht1' ht2' ht3' ht4' ha0'' ha1'' ha2''
    rw [hregs' r ht0' ht1' ht2' ht3' ht4' ha0'' ha1'' ha2'', hs5_reg r ht0' ht4' ha0'' ha1'' ha2'']

/-! ### 4. `subMerkleClimb` (35 instructions) -/

def subMerkleClimb : List Instr :=
  [ .SD rGp rA4 (imm12 8),           -- [0] QBUF1[1] = tree
    .SD rGp rZero (imm12 48),        -- [1] QBUF1[6] = 0
    .SD rGp rZero (imm12 56),        -- [2] QBUF1[7] = 0
    .ADDI rT3 rZero (imm12 1),       -- [3] level = 1
    .ADDI rT0 rZero (imm12 0),       -- [4]
    .ADDI rA0 rGp (imm12 0),         -- [5]
    .ADDI rA1 rZero (imm12 64),      -- [6]
    .ADDI rA2 rGp (imm12 64),        -- [7]
    -- mc_loop [8]:
    .LD rT4 rS2 (imm12 0),           -- [8] sib_lo
    .LD rT5 rS2 (imm12 8),           -- [9] sib_hi
    .ADDI rS2 rS2 (imm12 16),        -- [10] auth_ptr += 16
    .ANDI rT1 rA6 (imm12 1),         -- [11] parity = idx & 1
    .SRLI rA6 rA6 1#6,               -- [12] idx >>= 1
    .SLL rT2 rT3 rA7,                -- [13] level << h_shift
    .OR rT2 rA3 rT2,                 -- [14] base_hdr | (level << h_shift)
    .SLLI rT6 rA6 32#6,              -- [15] idx << 32
    .OR rT2 rT2 rT6,                 -- [16] hdr0
    .SD rGp rT2 (imm12 0),           -- [17] QBUF1[0]
    .BNE rT1 rZero (imm13 24),       -- [18] if parity != 0 goto mc_odd [24]
    -- even [19..23]:
    .SD rGp rS0 (imm12 16),          -- [19]
    .SD rGp rS1 (imm12 24),          -- [20]
    .SD rGp rT4 (imm12 32),          -- [21]
    .SD rGp rT5 (imm12 40),          -- [22]
    .JAL rZero (imm21 20),           -- [23] goto mc_hash [28]
    -- mc_odd [24..27]:
    .SD rGp rT4 (imm12 16),          -- [24]
    .SD rGp rT5 (imm12 24),          -- [25]
    .SD rGp rS0 (imm12 32),          -- [26]
    .SD rGp rS1 (imm12 40),          -- [27]
    -- mc_hash [28..34]:
    .ECALL,                          -- [28] HASH
    .LD rS0 rGp (imm12 64),          -- [29]
    .LD rS1 rGp (imm12 72),          -- [30]
    .ADDI rT3 rT3 (imm12 1),         -- [31] level += 1
    .ADDI rA5 rA5 (imm12 (-1)),      -- [32] rem -= 1
    .BNE rA5 rZero (imm13 (-100)),   -- [33] if rem != 0 goto mc_loop [8]
    .JALR rZero rRa (imm12 0) ]      -- [34] return

theorem subMerkleClimb_supported : ∀ i ∈ subMerkleClimb, Supported i := by
  intro i hi
  simp only [subMerkleClimb, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- Loop invariant for `subMerkleClimb` starting at `[8]` (`mc_loop`), for `H ≥ 1`. -/
private theorem subMerkleClimb_loop {img : Image}
    {base retPC tree hShift : Nat} {baseHdr : Word}
    {pairQuery : Nat → Nat → Node → Node → Query}
    (hcode : CodeAt img base subMerkleClimb) (hbase : base + 140 < 2 ^ 64)
    (htree : tree < 2 ^ 64) (hhsh : hShift < 64)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hpq : ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((baseHdr ||| (BitVec.ofNat 64 lvl <<< hShift)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      pairQuery lvl ix l r) :
    ∀ (H : Nat) (hH : 0 < H) (level : Nat) (hlim : level + H < 64)
      (node : Node) (idx : Nat) (hidx : idx < 2 ^ 32)
      (authPtr : Nat) (hptr_al : authPtr % 8 = 0)
      (hptr_out : ∀ k < H, OutsideScratch (authPtr + 16 * k) ∧ OutsideScratch (authPtr + 16 * k + 8))
      (hptr_bd : authPtr + 16 * H ≤ MEMORY_BYTES)
      (auth : Fin H → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 8) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rRa = BitVec.ofNat 64 retPC →
      s.getReg rT0 = 0#64 →
      s.getReg rA0 = BitVec.ofNat 64 0x2000 →
      s.getReg rA1 = BitVec.ofNat 64 64 →
      s.getReg rA2 = BitVec.ofNat 64 0x2040 →
      s.getReg rA3 = baseHdr →
      s.getReg rA5 = BitVec.ofNat 64 H →
      s.getReg rA6 = BitVec.ofNat 64 idx →
      s.getReg rA7 = BitVec.ofNat 64 hShift →
      s.getReg rT3 = BitVec.ofNat 64 (level + 1) →
      s.getReg rS0 = nodeLo node →
      s.getReg rS1 = nodeHi node →
      s.getReg rS2 = BitVec.ofNat 64 authPtr →
      s.getMem 0x2008#64 = BitVec.ofNat 64 tree →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (∀ i : Fin H, s.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val)) = nodeLo (auth i) ∧
                    s.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val + 8)) = nodeHi (auth i)) →
      RunsP img s (merkleClimb pairQuery H level node idx auth)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rS0 = nodeLo res ∧
          s'.getReg rS1 = nodeHi res ∧
          s'.getReg rS2 = BitVec.ofNat 64 (authPtr + 16 * H) ∧
          (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
                r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
          MemAgree OutsideScratch s s')
        (1 + 22 * H) (1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * H) := by
  intro H
  induction H with
  | zero => intro h; omega
  | succ k ih =>
    intro _ level hlim node idx hidx authPtr hptr_al hptr_out hptr_bd auth s
      hpc hgp hra ht0 ha0 ha1 ha2 ha3 ha5 ha6 ha7 ht3 hs0 hs1 hs2 hm1 hm6 hm7 hauth
    have hbd_m : authPtr + 8 ≤ MEMORY_BYTES ∧ authPtr + 8 + 8 ≤ MEMORY_BYTES ∧
        0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2010 + 8 ≤ MEMORY_BYTES ∧
        0x2018 + 8 ≤ MEMORY_BYTES ∧ 0x2020 + 8 ≤ MEMORY_BYTES ∧
        0x2028 + 8 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES] at hptr_bd ⊢; omega
    have hptr_lt : authPtr + 16 * (k + 1) < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hptr_bd; omega
    set sib := auth ⟨0, Nat.succ_pos k⟩
    set lr := if idx % 2 = 0 then (node, sib) else (sib, node)
    have hspec_eq : merkleClimb pairQuery (k + 1) level node idx auth =
        (queryH (pairQuery (level + 1) (idx >>> 1) lr.1 lr.2) >>= fun ans =>
          merkleClimb pairQuery k (level + 1) (hashLoNode ans) (idx >>> 1)
            (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      simp only [merkleClimb, hashNode, sib, lr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    -- Post-ECALL continuation from [28] (ECALL + 5 instrs + recursive call/JALR)
    have hfrom28 : ∀ (s28 : MachineState),
        s28.pc = BitVec.ofNat 64 (base + 4 * 28) →
        s28.getReg rGp = BitVec.ofNat 64 GP_BASE →
        s28.getReg rRa = BitVec.ofNat 64 retPC →
        s28.getReg rT0 = 0#64 →
        s28.getReg rA0 = BitVec.ofNat 64 0x2000 →
        s28.getReg rA1 = BitVec.ofNat 64 64 →
        s28.getReg rA2 = BitVec.ofNat 64 0x2040 →
        s28.getReg rA3 = baseHdr →
        s28.getReg rA5 = BitVec.ofNat 64 (k + 1) →
        s28.getReg rA6 = BitVec.ofNat 64 (idx >>> 1) →
        s28.getReg rA7 = BitVec.ofNat 64 hShift →
        s28.getReg rT3 = BitVec.ofNat 64 (level + 1) →
        s28.getReg rS2 = BitVec.ofNat 64 (authPtr + 16) →
        (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
              r ≠ rA6 → r ≠ rS2 → s28.getReg r = s.getReg r) →
        MemAgree OutsideScratch s s28 →
        s28.getMem 0x2000#64 = ((baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) |||
          (BitVec.ofNat 64 (idx >>> 1) <<< 32)) →
        s28.getMem 0x2008#64 = BitVec.ofNat 64 tree →
        s28.getMem 0x2010#64 = nodeLo lr.1 →
        s28.getMem 0x2018#64 = nodeHi lr.1 →
        s28.getMem 0x2020#64 = nodeLo lr.2 →
        s28.getMem 0x2028#64 = nodeHi lr.2 →
        s28.getMem 0x2030#64 = 0#64 →
        s28.getMem 0x2038#64 = 0#64 →
        RunsP img s28 (merkleClimb pairQuery (k + 1) level node idx auth)
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 retPC ∧
            s'.getReg rS0 = nodeLo res ∧
            s'.getReg rS1 = nodeHi res ∧
            s'.getReg rS2 = BitVec.ofNat 64 (authPtr + 16 * (k + 1)) ∧
            (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
                  r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
                  r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
            MemAgree OutsideScratch s s')
          (1 + 22 * k + 6) (1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * k + (5 + ORACLE_QUERY_RISCV_CYCLES)) := by
      intro s28 hs28_pc hs28_gp hs28_ra hs28_t0 hs28_a0 hs28_a1 hs28_a2 hs28_a3 hs28_a5
        hs28_a6 hs28_a7 hs28_t3 hs28_s2 hs28_reg hs28_agree
        hs28_m0 hs28_m1 hs28_m2 hs28_m3 hs28_m4 hs28_m5 hs28_m6 hs28_m7
      rw [hspec_eq]
      have hs28_val : hashArgumentsValid s28 = true :=
        hashArgumentsValid_of_nat s28 0x2000 64 0x2040 hs28_a0 hs28_a1 hs28_a2
          (by decide) (by decide) (by decide) (by dsimp [MEMORY_BYTES]; omega)
          (by decide) hbd_m.2.2.2.2.2.2.2.1
      have hidx_sh : idx >>> 1 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hs28_in : hashInput s28 = pairQuery (level + 1) (idx >>> 1) lr.1 lr.2 := by
        rw [hashInput_qbuf1 s28 hs28_a0 hs28_a1,
          hs28_m0, hs28_m1, hs28_m2, hs28_m3, hs28_m4, hs28_m5, hs28_m6, hs28_m7]
        exact hpq (level + 1) (idx >>> 1) lr.1 lr.2 (by omega) (by omega) hidx_sh
      have hbl1 : (pairQuery (level + 1) (idx >>> 1) lr.1 lr.2).blocks = 1 := by
        rw [← hpq (level + 1) (idx >>> 1) lr.1 lr.2 (by omega) (by omega) hidx_sh]; rfl
      refine RunsP.conseq (s1 := ((1 + 22 * k) + 5) + 1)
        (c1 := ((1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * k) + 5) +
          ORACLE_QUERY_RISCV_CYCLES * (pairQuery (level + 1) (idx >>> 1) lr.1 lr.2).blocks)
        ?_ (fun _ _ h => h) (by omega) (by rw [hbl1]; omega)
      refine RunsP.hash_at hcode (k := 28) rfl hs28_pc (by omega) hs28_t0 hs28_val hs28_in fun ans => ?_
      set s29 := writeHash s28 ans
      have hs29_pc : s29.pc = BitVec.ofNat 64 (base + 4 * 29) := by
        rw [pc_writeHash, hs28_pc, bv64_add_4_mul base 28 (by omega)]
      have hs29_agree : MemAgree OutsideScratch s s29 :=
        hs28_agree.trans (MemAgree.writeHash hs28_a2 hbd_m.2.2.2.2.2.2.2.1
          (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide))
          (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide)))
      have hs29_h0 : s29.getMem 0x2040#64 = nodeLo (hashLoNode ans) := by
        rw [writeHash_getMem_0 s28 ans 0x2040 hs28_a2 hbd_m.2.2.2.2.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans
      have hs29_h1 : s29.getMem 0x2048#64 = nodeHi (hashLoNode ans) := by
        rw [writeHash_getMem_1 s28 ans 0x2040 hs28_a2 hbd_m.2.2.2.2.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans
      have hs29_lo : MemAgree (fun a => a < 0x2040) s28 s29 :=
        MemAgree.writeHash hs28_a2 hbd_m.2.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
      -- [29] LD rS0, rGp, 64
      refine RunsP.step_ld hcode (k := 29) rfl hs29_pc (by omega)
        (by rw [writeHash_getReg, hs28_gp, sext12_nat 64 (by decide),
              bv64_add_ofNat GP_BASE 64 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.2.2.2.1 ?_
      set s30 := (s29.setReg rS0 (s29.getMem (BitVec.ofNat 64 0x2040))).setPC (s29.pc + 4)
      have hs30_pc : s30.pc = BitVec.ofNat 64 (base + 4 * 30) := by
        simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul base 29 (by omega)]
      -- [30] LD rS1, rGp, 72
      refine RunsP.step_ld hcode (k := 30) rfl hs30_pc (by omega)
        (by simp only [s30, s29, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
              writeHash_getReg, hs28_gp, sext12_nat 72 (by decide),
              bv64_add_ofNat GP_BASE 72 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.2.2.2.2 ?_
      set s31 := (s30.setReg rS1 (s30.getMem (BitVec.ofNat 64 0x2048))).setPC (s30.pc + 4)
      have hs31_pc : s31.pc = BitVec.ofNat 64 (base + 4 * 31) := by
        simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul base 30 (by omega)]
      -- [31] ADDI rT3, rT3, 1
      refine RunsP.step_alu hcode (k := 31) rfl hs31_pc (by omega) trivial (by decide) rfl ?_
      set s32 := execInstrBr s31 (.ADDI rT3 rT3 (imm12 1))
      have hs32_pc : s32.pc = BitVec.ofNat 64 (base + 4 * 32) := by
        simp only [s32, execInstrBr, hs31_pc, pc_setPC, bv64_add_4_mul base 31 (by omega)]
      -- [32] ADDI rA5, rA5, -1
      refine RunsP.step_alu hcode (k := 32) rfl hs32_pc (by omega) trivial (by decide) rfl ?_
      set s33 := execInstrBr s32 (.ADDI rA5 rA5 (imm12 (-1)))
      have hs33_pc : s33.pc = BitVec.ofNat 64 (base + 4 * 33) := by
        simp only [s33, execInstrBr, hs32_pc, pc_setPC, bv64_add_4_mul base 32 (by omega)]
      have hs33_a5 : s33.getReg rA5 = BitVec.ofNat 64 k := by
        have hold : s32.getReg rA5 = BitVec.ofNat 64 (k + 1) := by
          simp only [s32, s31, s30, s29, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rT3 ≠ rA5 by decide), reg_ne_get (show rS1 ≠ rA5 by decide),
            reg_ne_get (show rS0 ≠ rA5 by decide), writeHash_getReg, hs28_a5]
        simp only [s33, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA5 ≠ .x0 by decide), hold]
        rw [bv64_add_sext12 (k + 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs33_t3 : s33.getReg rT3 = BitVec.ofNat 64 (level + 1 + 1) := by
        simp only [s33, s32, s31, s30, s29, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA5 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          reg_ne_get (show rS1 ≠ rT3 by decide), reg_ne_get (show rS0 ≠ rT3 by decide),
          writeHash_getReg, hs28_t3, sext12_nat 1 (by decide), bv64_add_ofNat (level + 1) 1 (by omega)]
      have hs33_s0 : s33.getReg rS0 = nodeLo (hashLoNode ans) := by
        simp only [s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA5 ≠ rS0 by decide), reg_ne_get (show rT3 ≠ rS0 by decide),
          reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide), hs29_h0]
      have hs33_s1 : s33.getReg rS1 = nodeHi (hashLoNode ans) := by
        simp only [s33, s32, s31, s30, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA5 ≠ rS1 by decide), reg_ne_get (show rT3 ≠ rS1 by decide),
          reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC,
          MachineState.getMem_setReg, hs29_h1]
      have hs33_reg : ∀ r, r ≠ rS0 → r ≠ rS1 → r ≠ rT3 → r ≠ rA5 → s33.getReg r = s28.getReg r := by
        intro r hs0' hs1' ht3' ha5'
        simp only [s33, s32, s31, s30, s29, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get ha5'.symm, reg_ne_get ht3'.symm, reg_ne_get hs1'.symm, reg_ne_get hs0'.symm,
          writeHash_getReg]
      have hs33_mem : ∀ a, s33.getMem a = s29.getMem a := fun a => by
        simp only [s33, s32, s31, s30, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      -- [33] BNE rA5, rZero, -100
      refine RunsP.step_alu hcode (k := 33) rfl hs33_pc (by omega) (by trivial) (by decide) rfl ?_
      set s34 := execInstrBr s33 (.BNE rA5 rZero (imm13 (-100)))
      cases k with
      | zero =>
        have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte, pc_setPC, hs33_pc, bv64_add_4_mul base 33 (by omega)]
        have hs34_reg : ∀ r, s34.getReg r = s33.getReg r := fun r => by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        have hs34_mem : ∀ a, s34.getMem a = s29.getMem a := fun a => by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs33_mem]
        refine RunsP.step_alu hcode (k := 34) rfl hs34_pc (by omega) trivial (by decide) rfl ?_
        simp only [merkleClimb]
        refine RunsP.ret ?_
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [execInstrBr, pc_setPC, hs34_reg,
            hs33_reg rRa (by decide) (by decide) (by decide) (by decide), hs28_ra,
            sext12_nat 0 (by decide), bv64_add_ofNat retPC 0 (by omega), Nat.add_zero,
            bv64_and_not1 retPC hret_al hret_bd]
        · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs34_reg, hs33_s0]
        · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs34_reg, hs33_s1]
        · simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs34_reg,
            hs33_reg rS2 (by decide) (by decide) (by decide) (by decide), hs28_s2]
        · intro r _ ht1' ht2' ht3' ht4' ht5' ht6' _ _ _ ha5' ha6' hs0' hs1' hs2'
          simp only [execInstrBr, setReg_x0, MachineState.getReg_setPC, hs34_reg,
            hs33_reg r hs0' hs1' ht3' ha5']
          exact hs28_reg r ht1' ht2' ht4' ht5' ht6' ha6' hs2'
        · intro a ha
          simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs34_mem]
          exact hs29_agree a ha
      | succ k' =>
        have hne0 : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
          rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_iff (k' + 1) 0 (by omega) (by decide)]
          simp
        have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 8) := by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, hne0, ↓reduceIte, pc_setPC, hs33_pc]
          rw [bv64_add_sext13 (base + 4 * 33) (-100) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hs34_reg : ∀ r, s34.getReg r = s33.getReg r := fun r => by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, hne0, ↓reduceIte, MachineState.getReg_setPC]
        have hs34_mem : ∀ a, s34.getMem a = s29.getMem a := fun a => by
          simp only [s34, execInstrBr, hs33_a5, getReg_x0, hne0, ↓reduceIte, MachineState.getMem_setPC, hs33_mem]
        have hrec := ih (Nat.succ_pos k') (level + 1) (by omega) (hashLoNode ans) (idx >>> 1) hidx_sh
          (authPtr + 16) (by omega)
          (fun j hj => by
            have := hptr_out (j + 1) (by omega)
            simpa [show authPtr + 16 + 16 * j = authPtr + 16 * (j + 1) by omega] using this)
          (by omega) (fun i => auth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) s34
          hs34_pc
          (by rw [hs34_reg, hs33_reg rGp (by decide) (by decide) (by decide) (by decide), hs28_gp])
          (by rw [hs34_reg, hs33_reg rRa (by decide) (by decide) (by decide) (by decide), hs28_ra])
          (by rw [hs34_reg, hs33_reg rT0 (by decide) (by decide) (by decide) (by decide), hs28_t0])
          (by rw [hs34_reg, hs33_reg rA0 (by decide) (by decide) (by decide) (by decide), hs28_a0])
          (by rw [hs34_reg, hs33_reg rA1 (by decide) (by decide) (by decide) (by decide), hs28_a1])
          (by rw [hs34_reg, hs33_reg rA2 (by decide) (by decide) (by decide) (by decide), hs28_a2])
          (by rw [hs34_reg, hs33_reg rA3 (by decide) (by decide) (by decide) (by decide), hs28_a3])
          (by rw [hs34_reg, hs33_a5])
          (by rw [hs34_reg, hs33_reg rA6 (by decide) (by decide) (by decide) (by decide), hs28_a6])
          (by rw [hs34_reg, hs33_reg rA7 (by decide) (by decide) (by decide) (by decide), hs28_a7])
          (by rw [hs34_reg, hs33_t3])
          (by rw [hs34_reg, hs33_s0])
          (by rw [hs34_reg, hs33_s1])
          (by rw [hs34_reg, hs33_reg rS2 (by decide) (by decide) (by decide) (by decide), hs28_s2])
          (by rw [hs34_mem, hs29_lo 0x2008#64 (by decide), hs28_m1])
          (by rw [hs34_mem, hs29_lo 0x2030#64 (by decide), hs28_m6])
          (by rw [hs34_mem, hs29_lo 0x2038#64 (by decide), hs28_m7])
          (fun i => by
            have hout_i := hptr_out (i.val + 1) (by omega)
            have hi_eq : authPtr + 16 + 16 * i.val = authPtr + 16 * (i.val + 1) := by omega
            have hlt_i : authPtr + 16 * (i.val + 1) + 8 < 2 ^ 64 := by omega
            have ha_i := hauth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            rw [hs34_mem, hs34_mem, hi_eq]
            rw [hs29_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_i.1),
                hs29_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_i.2)]
            exact ha_i)
        refine hrec.conseq_post fun res s' hs' => ?_
        rcases hs' with ⟨hpc', hs0', hs1', hs2', hregs', hmem'⟩
        have hs2_eq : authPtr + 16 + 16 * (k' + 1) = authPtr + 16 * (k' + 1 + 1) := by omega
        refine ⟨hpc', hs0', hs1', by rw [hs2', hs2_eq], ?_,
          fun a ha => by rw [hmem' a ha, hs34_mem a, hs29_agree a ha]⟩
        intro r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2''
        rw [hregs' r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2'',
          hs34_reg, hs33_reg r hs0'' hs1'' ht3' ha5', hs28_reg r ht1' ht2' ht4' ht5' ht6' ha6' hs2'']
    -- Now step [8..18] (11 instrs) and then either [19..23] (5 instrs) or [24..27] (4 instrs ≤ 5) to [28]!
    refine RunsP.conseq (s1 := 1 + 22 * (k + 1)) (c1 := 1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1))
      ?_ (fun _ _ h => h) le_rfl le_rfl
    rw [show 1 + 22 * (k + 1) =
          (((((((((((1 + 22 * k + 6 + 5) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1) =
          (((((((((((1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * k + (5 + ORACLE_QUERY_RISCV_CYCLES) + 5) +
            1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by ring_nf]
    -- [8] LD rT4, rS2, 0
    refine RunsP.step_ld hcode (k := 8) rfl hpc (by omega)
      (by rw [hs2, sext12_nat 0 (by decide), bv64_add_ofNat authPtr 0 (by omega), Nat.add_zero])
      hptr_al hbd_m.1 ?_
    set s9 := (s.setReg rT4 (s.getMem (BitVec.ofNat 64 authPtr))).setPC (s.pc + 4)
    have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
      simp only [s9, hpc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
    -- [9] LD rT5, rS2, 8
    refine RunsP.step_ld hcode (k := 9) rfl hs9_pc (by omega)
      (by simp only [s9, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rS2 by decide),
            hs2, sext12_nat 8 (by decide), bv64_add_ofNat authPtr 8 (by omega)])
      (by omega) hbd_m.2.1 ?_
    set s10 := (s9.setReg rT5 (s9.getMem (BitVec.ofNat 64 (authPtr + 8)))).setPC (s9.pc + 4)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
      simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
    -- [10] ADDI rS2, rS2, 16
    refine RunsP.step_alu hcode (k := 10) rfl hs10_pc (by omega) trivial (by decide) rfl ?_
    set s11 := execInstrBr s10 (.ADDI rS2 rS2 (imm12 16))
    have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
      simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
    -- [11] ANDI rT1, rA6, 1
    refine RunsP.step_alu hcode (k := 11) rfl hs11_pc (by omega) trivial (by decide) rfl ?_
    set s12 := execInstrBr s11 (.ANDI rT1 rA6 (imm12 1))
    have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
      simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul base 11 (by omega)]
    -- [12] SRLI rA6, rA6, 1
    refine RunsP.step_alu hcode (k := 12) rfl hs12_pc (by omega) trivial (by decide) rfl ?_
    set s13 := execInstrBr s12 (.SRLI rA6 rA6 1#6)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
      simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
    -- [13] SLL rT2, rT3, rA7
    refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) trivial (by decide) rfl ?_
    set s14 := execInstrBr s13 (.SLL rT2 rT3 rA7)
    have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
      simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul base 13 (by omega)]
    -- [14] OR rT2, rA3, rT2
    refine RunsP.step_alu hcode (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
    set s15 := execInstrBr s14 (.OR rT2 rA3 rT2)
    have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
      simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
    -- [15] SLLI rT6, rA6, 32
    refine RunsP.step_alu hcode (k := 15) rfl hs15_pc (by omega) trivial (by decide) rfl ?_
    set s16 := execInstrBr s15 (.SLLI rT6 rA6 32#6)
    have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
      simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
    -- [16] OR rT2, rT2, rT6
    refine RunsP.step_alu hcode (k := 16) rfl hs16_pc (by omega) trivial (by decide) rfl ?_
    set s17 := execInstrBr s16 (.OR rT2 rT2 rT6)
    have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
      simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
    have hs17_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
        r ≠ rA6 → r ≠ rS2 → s17.getReg r = s.getReg r := by
      intro r ht1' ht2' ht4' ht5' ht6' ha6' hs2'
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get ht2'.symm, reg_ne_get ht6'.symm, reg_ne_get ha6'.symm, reg_ne_get ht1'.symm,
        reg_ne_get hs2'.symm, reg_ne_get ht5'.symm, reg_ne_get ht4'.symm]
    have hs17_gp : s17.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs17_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
    have hs17_t4 : s17.getReg rT4 = nodeLo sib := by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT2 ≠ rT4 by decide), reg_ne_get (show rT6 ≠ rT4 by decide),
        reg_ne_get (show rA6 ≠ rT4 by decide), reg_ne_get (show rT1 ≠ rT4 by decide),
        reg_ne_get (show rS2 ≠ rT4 by decide), reg_ne_get (show rT5 ≠ rT4 by decide),
        reg_eq_get (show rT4 ≠ .x0 by decide)]
      have h0 := (hauth ⟨0, Nat.succ_pos k⟩).1
      simpa only [Nat.mul_zero, Nat.add_zero] using h0
    have hs17_t5 : s17.getReg rT5 = nodeHi sib := by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT2 ≠ rT5 by decide), reg_ne_get (show rT6 ≠ rT5 by decide),
        reg_ne_get (show rA6 ≠ rT5 by decide), reg_ne_get (show rT1 ≠ rT5 by decide),
        reg_ne_get (show rS2 ≠ rT5 by decide), reg_eq_get (show rT5 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg]
      have h0 := (hauth ⟨0, Nat.succ_pos k⟩).2
      simpa only [Nat.mul_zero, Nat.add_zero] using h0
    have hs17_s2 : s17.getReg rS2 = BitVec.ofNat 64 (authPtr + 16) := by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT2 ≠ rS2 by decide), reg_ne_get (show rT6 ≠ rS2 by decide),
        reg_ne_get (show rA6 ≠ rS2 by decide), reg_ne_get (show rT1 ≠ rS2 by decide),
        reg_eq_get (show rS2 ≠ .x0 by decide), reg_ne_get (show rT5 ≠ rS2 by decide),
        reg_ne_get (show rT4 ≠ rS2 by decide), hs2, sext12_nat 16 (by decide),
        bv64_add_ofNat authPtr 16 (by omega)]
    have hs17_a6 : s17.getReg rA6 = BitVec.ofNat 64 (idx >>> 1) := by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT2 ≠ rA6 by decide), reg_ne_get (show rT6 ≠ rA6 by decide),
        reg_eq_get (show rA6 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rA6 by decide),
        reg_ne_get (show rS2 ≠ rA6 by decide), reg_ne_get (show rT5 ≠ rA6 by decide),
        reg_ne_get (show rT4 ≠ rA6 by decide), ha6, show (1#6 : BitVec 6).toNat = 1 by decide,
        bv64_shr_ofNat idx 1 (by omega), Nat.shiftRight_eq_div_pow]
    have hs17_t1 : s17.getReg rT1 = BitVec.ofNat 64 (idx % 2) := by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT2 ≠ rT1 by decide), reg_ne_get (show rT6 ≠ rT1 by decide),
        reg_ne_get (show rA6 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
        reg_ne_get (show rS2 ≠ rA6 by decide), reg_ne_get (show rT5 ≠ rA6 by decide),
        reg_ne_get (show rT4 ≠ rA6 by decide), ha6, sext12_nat 1 (by decide)]
      have h1 := bv64_and_pow2_sub_one idx 1 (by omega) (by decide)
      simpa using h1
    have hs17_t2 : s17.getReg rT2 =
        ((baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) ||| (BitVec.ofNat 64 (idx >>> 1) <<< 32)) := by
      have ha7_mod : (BitVec.ofNat 64 hShift).toNat % 64 = hShift := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show hShift < 2 ^ 64 by omega), Nat.mod_eq_of_lt hhsh]
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT2 ≠ .x0 by decide), reg_eq_get (show rT6 ≠ .x0 by decide),
        reg_ne_get (show rT6 ≠ rT2 by decide), reg_ne_get (show rT2 ≠ rA6 by decide),
        reg_eq_get (show rA6 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rA6 by decide),
        reg_ne_get (show rS2 ≠ rA6 by decide), reg_ne_get (show rT5 ≠ rA6 by decide),
        reg_ne_get (show rT4 ≠ rA6 by decide), reg_ne_get (show rT2 ≠ rA3 by decide),
        reg_ne_get (show rA6 ≠ rA3 by decide), reg_ne_get (show rT1 ≠ rA3 by decide),
        reg_ne_get (show rS2 ≠ rA3 by decide), reg_ne_get (show rT5 ≠ rA3 by decide),
        reg_ne_get (show rT4 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rT3 by decide),
        reg_ne_get (show rT1 ≠ rT3 by decide), reg_ne_get (show rS2 ≠ rT3 by decide),
        reg_ne_get (show rT5 ≠ rT3 by decide), reg_ne_get (show rT4 ≠ rT3 by decide),
        reg_ne_get (show rA6 ≠ rA7 by decide), reg_ne_get (show rT1 ≠ rA7 by decide),
        reg_ne_get (show rS2 ≠ rA7 by decide), reg_ne_get (show rT5 ≠ rA7 by decide),
        reg_ne_get (show rT4 ≠ rA7 by decide),
        ha3, ha6, ha7, ht3, ha7_mod, show (1#6 : BitVec 6).toNat = 1 by decide,
        show (32#6 : BitVec 6).toNat = 32 by decide, bv64_shr_ofNat idx 1 (by omega),
        Nat.shiftRight_eq_div_pow]
    have hs17_mem : ∀ a, s17.getMem a = s.getMem a := fun a => by
      simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- [17] SD rGp, rT2, 0
    refine RunsP.step_sd hcode (k := 17) rfl hs17_pc (by omega)
      (by rw [hs17_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd_m.2.2.1 ?_
    set s18 := (s17.setMem (BitVec.ofNat 64 0x2000) (s17.getReg rT2)).setPC (s17.pc + 4)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
      simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
    have hs18_reg : ∀ r, s18.getReg r = s17.getReg r := fun r => by
      simp only [s18, MachineState.getReg_setPC, getReg_setMem]
    -- [18] BNE rT1, rZero, 24
    refine RunsP.step_alu hcode (k := 18) rfl hs18_pc (by omega) (by trivial) (by decide) rfl ?_
    set s19 := execInstrBr s18 (.BNE rT1 rZero (imm13 24))
    by_cases hpar : idx % 2 = 0
    · -- Even: branch NOT taken -> [19..23] (5 steps to [28])
      have hbne : (BitVec.ofNat 64 (idx % 2) != 0#64) = false := by rw [hpar]; decide
      have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, Bool.false_eq_true,
          ↓reduceIte, pc_setPC, hs18_pc, bv64_add_4_mul base 18 (by omega)]
      have hs19_reg : ∀ r, s19.getReg r = s17.getReg r := fun r => by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, Bool.false_eq_true,
          ↓reduceIte, MachineState.getReg_setPC]
      have hs19_mem : ∀ a, s19.getMem a = s18.getMem a := fun a => by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, Bool.false_eq_true,
          ↓reduceIte, MachineState.getMem_setPC]
      -- [19] SD gp, s0, 16; [20] SD gp, s1, 24; [21] SD gp, t4, 32; [22] SD gp, t5, 40; [23] JAL +20 -> [28]
      refine RunsP.step_sd hcode (k := 19) rfl hs19_pc (by omega)
        (by rw [hs19_reg, hs17_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
        (by decide) hbd_m.2.2.2.1 ?_
      set s20 := (s19.setMem (BitVec.ofNat 64 0x2010) (s19.getReg rS0)).setPC (s19.pc + 4)
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
      refine RunsP.step_sd hcode (k := 20) rfl hs20_pc (by omega)
        (by simp only [s20, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
        (by decide) hbd_m.2.2.2.2.1 ?_
      set s21 := (s20.setMem (BitVec.ofNat 64 0x2018) (s20.getReg rS1)).setPC (s20.pc + 4)
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
      refine RunsP.step_sd hcode (k := 21) rfl hs21_pc (by omega)
        (by simp only [s21, s20, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.1 ?_
      set s22 := (s21.setMem (BitVec.ofNat 64 0x2020) (s21.getReg rT4)).setPC (s21.pc + 4)
      have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 22) := by
        simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul base 21 (by omega)]
      refine RunsP.step_sd hcode (k := 22) rfl hs22_pc (by omega)
        (by simp only [s22, s21, s20, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.2.1 ?_
      set s23 := (s22.setMem (BitVec.ofNat 64 0x2028) (s22.getReg rT5)).setPC (s22.pc + 4)
      have hs23_pc : s23.pc = BitVec.ofNat 64 (base + 4 * 23) := by
        simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul base 22 (by omega)]
      refine RunsP.step_alu hcode (k := 23) rfl hs23_pc (by omega) (by trivial) (by decide) rfl ?_
      set s28 := execInstrBr s23 (.JAL rZero (imm21 20))
      have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
        simp only [s28, execInstrBr, pc_setPC, hs23_pc]
        rw [bv64_add_sext21 (base + 4 * 23) 20 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs28_reg_all : ∀ r, s28.getReg r = s17.getReg r := fun r => by
        simp only [s28, s23, s22, s21, s20, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          getReg_setMem, hs19_reg]
      have hlr : lr.1 = node ∧ lr.2 = sib := by simp [lr, hpar]
      refine hfrom28 s28 hs28_pc
        (by rw [hs28_reg_all, hs17_gp])
        (by rw [hs28_reg_all, hs17_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
        (by rw [hs28_reg_all, hs17_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht0])
        (by rw [hs28_reg_all, hs17_reg rA0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha0])
        (by rw [hs28_reg_all, hs17_reg rA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha1])
        (by rw [hs28_reg_all, hs17_reg rA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha2])
        (by rw [hs28_reg_all, hs17_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
        (by rw [hs28_reg_all, hs17_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha5])
        (by rw [hs28_reg_all, hs17_a6])
        (by rw [hs28_reg_all, hs17_reg rA7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha7])
        (by rw [hs28_reg_all, hs17_reg rT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht3])
        (by rw [hs28_reg_all, hs17_s2])
        (fun r h1 h2 h3 h4 h5 h6 h7 => by rw [hs28_reg_all]; exact hs17_reg r h1 h2 h3 h4 h5 h6 h7)
        (by intro a ha
            have hne : ∀ k, ¬ OutsideScratch k → k < 2 ^ 64 → a ≠ BitVec.ofNat 64 k := by
              intro k hk hlt heq
              have hnat := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat; exact hk (hnat ▸ ha)
            simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (hne 0x2028 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2020 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2018 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2010 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (hne 0x2000 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              hs17_mem])
        (by simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
              hs19_mem, s18, MachineState.getMem_setMem_eq, hs17_t2])
        (by simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2000#64),
              hs17_mem, hm1])
        (by rw [hlr.1]; simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_eq, hs19_reg,
              hs17_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0])
        (by rw [hlr.1]; simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs19_reg,
              hs17_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1])
        (by rw [hlr.2]; simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_t4])
        (by rw [hlr.2]; simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
              getReg_setMem, hs19_reg, hs17_t5])
        (by simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2000#64),
              hs17_mem, hm6])
        (by simp only [s28, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2000#64),
              hs17_mem, hm7])
    · -- Odd: branch TAKEN -> [24..27] (4 steps ≤ 5 to [28])
      have hpar1 : idx % 2 = 1 := by omega
      have hbne : (BitVec.ofNat 64 (idx % 2) != 0#64) = true := by rw [hpar1]; decide
      refine RunsP.conseq (s1 := 1 + 22 * k + 6 + 4)
        (c1 := 1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * k + (5 + ORACLE_QUERY_RISCV_CYCLES) + 4)
        ?_ (fun _ _ h => h) (by omega) (by omega)
      have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 24) := by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, ↓reduceIte, pc_setPC, hs18_pc]
        rw [bv64_add_sext13 (base + 4 * 18) 24 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs19_reg : ∀ r, s19.getReg r = s17.getReg r := fun r => by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs19_mem : ∀ a, s19.getMem a = s18.getMem a := fun a => by
        simp only [s19, execInstrBr, hs18_reg, hs17_t1, getReg_x0, hbne, ↓reduceIte, MachineState.getMem_setPC]
      -- [24] SD gp, t4, 16; [25] SD gp, t5, 24; [26] SD gp, s0, 32; [27] SD gp, s1, 40 -> [28]
      refine RunsP.step_sd hcode (k := 24) rfl hs19_pc (by omega)
        (by rw [hs19_reg, hs17_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
        (by decide) hbd_m.2.2.2.1 ?_
      set s25 := (s19.setMem (BitVec.ofNat 64 0x2010) (s19.getReg rT4)).setPC (s19.pc + 4)
      have hs25_pc : s25.pc = BitVec.ofNat 64 (base + 4 * 25) := by
        simp only [s25, hs19_pc, pc_setPC, bv64_add_4_mul base 24 (by omega)]
      refine RunsP.step_sd hcode (k := 25) rfl hs25_pc (by omega)
        (by simp only [s25, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
        (by decide) hbd_m.2.2.2.2.1 ?_
      set s26 := (s25.setMem (BitVec.ofNat 64 0x2018) (s25.getReg rT5)).setPC (s25.pc + 4)
      have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
        simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
      refine RunsP.step_sd hcode (k := 26) rfl hs26_pc (by omega)
        (by simp only [s26, s25, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.1 ?_
      set s27 := (s26.setMem (BitVec.ofNat 64 0x2020) (s26.getReg rS0)).setPC (s26.pc + 4)
      have hs27_pc : s27.pc = BitVec.ofNat 64 (base + 4 * 27) := by
        simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul base 26 (by omega)]
      refine RunsP.step_sd hcode (k := 27) rfl hs27_pc (by omega)
        (by simp only [s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_gp,
              sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
        (by decide) hbd_m.2.2.2.2.2.2.1 ?_
      set s28 := (s27.setMem (BitVec.ofNat 64 0x2028) (s27.getReg rS1)).setPC (s27.pc + 4)
      have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
        simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul base 27 (by omega)]
      have hs28_reg_all : ∀ r, s28.getReg r = s17.getReg r := fun r => by
        simp only [s28, s27, s26, s25, MachineState.getReg_setPC, getReg_setMem, hs19_reg]
      have hlr : lr.1 = sib ∧ lr.2 = node := by simp [lr, hpar]
      refine hfrom28 s28 hs28_pc
        (by rw [hs28_reg_all, hs17_gp])
        (by rw [hs28_reg_all, hs17_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
        (by rw [hs28_reg_all, hs17_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht0])
        (by rw [hs28_reg_all, hs17_reg rA0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha0])
        (by rw [hs28_reg_all, hs17_reg rA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha1])
        (by rw [hs28_reg_all, hs17_reg rA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha2])
        (by rw [hs28_reg_all, hs17_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
        (by rw [hs28_reg_all, hs17_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha5])
        (by rw [hs28_reg_all, hs17_a6])
        (by rw [hs28_reg_all, hs17_reg rA7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha7])
        (by rw [hs28_reg_all, hs17_reg rT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht3])
        (by rw [hs28_reg_all, hs17_s2])
        (fun r h1 h2 h3 h4 h5 h6 h7 => by rw [hs28_reg_all]; exact hs17_reg r h1 h2 h3 h4 h5 h6 h7)
        (by intro a ha
            have hne : ∀ k, ¬ OutsideScratch k → k < 2 ^ 64 → a ≠ BitVec.ofNat 64 k := by
              intro k hk hlt heq
              have hnat := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat; exact hk (hnat ▸ ha)
            simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (hne 0x2028 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2020 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2018 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              MachineState.getMem_setMem_ne (hne 0x2010 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (hne 0x2000 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
              hs17_mem])
        (by simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
              hs19_mem, s18, MachineState.getMem_setMem_eq, hs17_t2])
        (by simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2000#64),
              hs17_mem, hm1])
        (by rw [hlr.1]; simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_eq, hs19_reg, hs17_t4])
        (by rw [hlr.1]; simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs19_reg, hs17_t5])
        (by rw [hlr.2]; simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs19_reg,
              hs17_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0])
        (by rw [hlr.2]; simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs19_reg,
              hs17_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs1])
        (by simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2000#64),
              hs17_mem, hm6])
        (by simp only [s28, s27, s26, s25, MachineState.getMem_setPC,
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2028#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2020#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2018#64),
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2010#64),
              hs19_mem, s18,
              MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2000#64),
              hs17_mem, hm7])

/-- Full specification of `subMerkleClimb` for `0 < H < 64`. -/
theorem subMerkleClimb_runs {img : Image}
    {base retPC tree H idx hShift authPtr : Nat} {baseHdr : Word} {node : Node}
    {auth : Fin H → Node} {pairQuery : Nat → Nat → Node → Node → Query} {s : MachineState}
    (hcode : CodeAt img base subMerkleClimb) (hbase : base + 140 < 2 ^ 64)
    (hH : 0 < H) (hH64 : H < 64) (htree : tree < 2 ^ 64) (hidx : idx < 2 ^ 32)
    (hhsh : hShift < 64) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hptr_al : authPtr % 8 = 0)
    (hptr_out : ∀ k < H, OutsideScratch (authPtr + 16 * k) ∧ OutsideScratch (authPtr + 16 * k + 8))
    (hptr_bd : authPtr + 16 * H ≤ MEMORY_BYTES)
    (hpq : ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((baseHdr ||| (BitVec.ofNat 64 lvl <<< hShift)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      pairQuery lvl ix l r)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (ha3 : s.getReg rA3 = baseHdr)
    (ha4 : s.getReg rA4 = BitVec.ofNat 64 tree)
    (ha5 : s.getReg rA5 = BitVec.ofNat 64 H)
    (ha6 : s.getReg rA6 = BitVec.ofNat 64 idx)
    (ha7 : s.getReg rA7 = BitVec.ofNat 64 hShift)
    (hs0 : s.getReg rS0 = nodeLo node)
    (hs1 : s.getReg rS1 = nodeHi node)
    (hs2 : s.getReg rS2 = BitVec.ofNat 64 authPtr)
    (hauth : ∀ i : Fin H, s.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val)) = nodeLo (auth i) ∧
                          s.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val + 8)) = nodeHi (auth i)) :
    RunsP img s (merkleClimb pairQuery H 0 node idx auth)
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rS0 = nodeLo res ∧
        s'.getReg rS1 = nodeHi res ∧
        s'.getReg rS2 = BitVec.ofNat 64 (authPtr + 16 * H) ∧
        (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
              r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
        MemAgree OutsideScratch s s')
      (9 + 22 * H) (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * H) := by
  have hbd_m : 0x2008 + 8 ≤ MEMORY_BYTES ∧ 0x2030 + 8 ≤ MEMORY_BYTES ∧
      0x2038 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show 9 + 22 * H = ((((((((1 + 22 * H) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      show 9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * H =
        ((((((((1 + (21 + ORACLE_QUERY_RISCV_CYCLES) * H) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
  -- [0..2] SD QBUF1[1], QBUF1[6], QBUF1[7]
  refine RunsP.step_sd hcode (k := 0) rfl (by simpa using hpc) (by omega)
    (by rw [hgp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
    (by decide) hbd_m.1 ?_
  set s1 := (s.setMem (BitVec.ofNat 64 0x2008) (s.getReg rA4)).setPC (s.pc + 4)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, hpc, pc_setPC, bv64_add_4 base (by omega)]
  refine RunsP.step_sd hcode (k := 1) rfl hs1_pc (by omega)
    (by simp only [s1, MachineState.getReg_setPC, getReg_setMem, hgp,
          sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
    (by decide) hbd_m.2.1 ?_
  set s2 := (s1.setMem (BitVec.ofNat 64 0x2030) (s1.getReg rZero)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_sd hcode (k := 2) rfl hs2_pc (by omega)
    (by simp only [s2, s1, MachineState.getReg_setPC, getReg_setMem, hgp,
          sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
    (by decide) hbd_m.2.2 ?_
  set s3 := (s2.setMem (BitVec.ofNat 64 0x2038) (s2.getReg rZero)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  -- [3..7] ADDI t3, t0, a0, a1, a2
  refine RunsP.step_alu hcode (k := 3) rfl hs3_pc (by omega) trivial (by decide) rfl ?_
  set s4 := execInstrBr s3 (.ADDI rT3 rZero (imm12 1))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
  refine RunsP.step_alu hcode (k := 4) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
  set s5 := execInstrBr s4 (.ADDI rT0 rZero (imm12 0))
  have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
    simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
  refine RunsP.step_alu hcode (k := 5) rfl hs5_pc (by omega) trivial (by decide) rfl ?_
  set s6 := execInstrBr s5 (.ADDI rA0 rGp (imm12 0))
  have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
    simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
  refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) trivial (by decide) rfl ?_
  set s7 := execInstrBr s6 (.ADDI rA1 rZero (imm12 64))
  have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
    simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
  refine RunsP.step_alu hcode (k := 7) rfl hs7_pc (by omega) trivial (by decide) rfl ?_
  set s8 := execInstrBr s7 (.ADDI rA2 rGp (imm12 64))
  have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
    simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
  have hs3_reg : ∀ r, s3.getReg r = s.getReg r := fun r => by
    simp only [s3, s2, s1, MachineState.getReg_setPC, getReg_setMem]
  have hs8_reg : ∀ r, r ≠ rT3 → r ≠ rT0 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s8.getReg r = s.getReg r := by
    intro r ht3 ht0 ha0 ha1 ha2
    simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get ha2.symm, reg_ne_get ha1.symm, reg_ne_get ha0.symm,
      reg_ne_get ht0.symm, reg_ne_get ht3.symm, hs3_reg]
  have hs8_mem : ∀ a, s8.getMem a = s3.getMem a := fun a => by
    simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs8_agree : MemAgree OutsideScratch s s8 := by
    intro a ha
    rw [hs8_mem]
    have hne : ∀ k, ¬ OutsideScratch k → k < 2 ^ 64 → a ≠ BitVec.ofNat 64 k := by
      intro k hk hlt heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat; exact hk (hnat ▸ ha)
    simp only [s3, s2, s1, MachineState.getMem_setPC,
      MachineState.getMem_setMem_ne (hne 0x2038 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2008 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide))]
  have hloop := subMerkleClimb_loop hcode hbase htree hhsh hret_al hret_bd hpq
    H hH 0 (by omega) node idx hidx authPtr hptr_al hptr_out hptr_bd auth s8 hs8_pc
    (by rw [hs8_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
    (by rw [hs8_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide), hra])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
          reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
          reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
          reg_ne_get (show rT3 ≠ rGp by decide), hs3_reg, hgp, sext12_nat 0 (by decide),
          bv64_add_ofNat GP_BASE 0 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 64 (by decide)])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
          reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
          reg_ne_get (show rT3 ≠ rGp by decide), hs3_reg, hgp, sext12_nat 64 (by decide),
          bv64_add_ofNat GP_BASE 64 (by decide)])
    (by rw [hs8_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
    (by rw [hs8_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide), ha5])
    (by rw [hs8_reg rA6 (by decide) (by decide) (by decide) (by decide) (by decide), ha6])
    (by rw [hs8_reg rA7 (by decide) (by decide) (by decide) (by decide) (by decide), ha7])
    (by simp only [s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA2 ≠ rT3 by decide), reg_ne_get (show rA1 ≠ rT3 by decide),
          reg_ne_get (show rA0 ≠ rT3 by decide), reg_ne_get (show rT0 ≠ rT3 by decide),
          reg_eq_get (show rT3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)])
    (by rw [hs8_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide), hs0])
    (by rw [hs8_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1])
    (by rw [hs8_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide), hs2])
    (by rw [hs8_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, ha4])
    (by rw [hs8_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_eq, getReg_x0])
    (by rw [hs8_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, getReg_x0])
    (fun i => by
      have hout_i := hptr_out i.val i.isLt
      have hlt_i : authPtr + 16 * i.val + 8 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hptr_bd; omega
      rw [hs8_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_i.1),
          hs8_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_i.2)]
      exact hauth i)
  refine hloop.conseq_post fun res s' hs' => ?_
  rcases hs' with ⟨hpc', hs0', hs1', hs2', hregs', hmem'⟩
  refine ⟨hpc', hs0', hs1', hs2', ?_, hs8_agree.trans hmem'⟩
  intro r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2''
  rw [hregs' r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2'',
    hs8_reg r ht3' ht0' ha0' ha1' ha2']

/-! ### 5. `subMerkleReduce` (53 instructions) -/

def subMerkleReduce : List Instr :=
  [ .SD rGp rA4 (imm12 8),           -- [0] QBUF1[1] = tree
    .SD rGp rZero (imm12 48),        -- [1] QBUF1[6] = 0
    .SD rGp rZero (imm12 56),        -- [2] QBUF1[7] = 0
    .ADDI rT0 rZero (imm12 0),       -- [3]
    .ADDI rA0 rGp (imm12 0),         -- [4]
    .ADDI rA1 rZero (imm12 64),      -- [5]
    .ADDI rA2 rGp (imm12 64),        -- [6]
    .ADDI rT1 rZero (imm12 1),       -- [7]
    .SLL rS0 rT1 rA5,                -- [8] count = 1 << H
    .ADDI rT3 rZero (imm12 1),       -- [9] level = 1
    .LUI rS1 (imm20 16),             -- [10] s1 = 0x10000 (MERKLE_BUF)
    -- mr_outer [11]:
    .BEQ rS2 rZero (imm13 36),       -- [11] if s2 == 0 goto mr_nosib [20]
    .XORI rT1 rA6 (imm12 1),         -- [12] sib_idx = target ^ 1
    .SLLI rT1 rT1 4#6,               -- [13] sib_idx * 16
    .ADD rT1 rS1 rT1,                -- [14] MERKLE_BUF + 16 * sib_idx
    .LD rT4 rT1 (imm12 0),           -- [15]
    .LD rT5 rT1 (imm12 8),           -- [16]
    .SD rS2 rT4 (imm12 0),           -- [17]
    .SD rS2 rT5 (imm12 8),           -- [18]
    .ADDI rS2 rS2 (imm12 16),        -- [19]
    -- mr_nosib [20]:
    .SRLI rS0 rS0 1#6,               -- [20] half = count >> 1
    .SRLI rA6 rA6 1#6,               -- [21] target >>= 1
    .SLL rT4 rT3 rA7,                -- [22] level << h_shift
    .OR rT4 rA3 rT4,                 -- [23] hdr_level
    .ADDI rT5 rZero (imm12 0),       -- [24] idx = 0
    .ADDI rT1 rS1 (imm12 0),         -- [25] dst = MERKLE_BUF
    .ADDI rT2 rS1 (imm12 0),         -- [26] src = MERKLE_BUF
    -- mr_inner [27]:
    .SLLI rT6 rT5 32#6,              -- [27]
    .OR rT6 rT4 rT6,                 -- [28]
    .SD rGp rT6 (imm12 0),           -- [29]
    .LD rT6 rT2 (imm12 0),           -- [30]
    .SD rGp rT6 (imm12 16),          -- [31]
    .LD rT6 rT2 (imm12 8),           -- [32]
    .SD rGp rT6 (imm12 24),          -- [33]
    .LD rT6 rT2 (imm12 16),          -- [34]
    .SD rGp rT6 (imm12 32),          -- [35]
    .LD rT6 rT2 (imm12 24),          -- [36]
    .SD rGp rT6 (imm12 40),          -- [37]
    .ECALL,                          -- [38] HASH
    .LD rT6 rGp (imm12 64),          -- [39]
    .SD rT1 rT6 (imm12 0),           -- [40]
    .LD rT6 rGp (imm12 72),          -- [41]
    .SD rT1 rT6 (imm12 8),           -- [42]
    .ADDI rT1 rT1 (imm12 16),        -- [43] dst += 16
    .ADDI rT2 rT2 (imm12 32),        -- [44] src += 32
    .ADDI rT5 rT5 (imm12 1),         -- [45] idx += 1
    .BNE rT5 rS0 (imm13 (-76)),      -- [46] if idx != half goto mr_inner [27]
    .ADDI rT3 rT3 (imm12 1),         -- [47] level += 1
    .ADDI rA5 rA5 (imm12 (-1)),      -- [48] rem -= 1
    .BNE rA5 rZero (imm13 (-152)),   -- [49] if rem != 0 goto mr_outer [11]
    .LD rS0 rS1 (imm12 0),           -- [50] root_lo
    .LD rS1 rS1 (imm12 8),           -- [51] root_hi
    .JALR rZero rRa (imm12 0) ]      -- [52] return

theorem subMerkleReduce_supported : ∀ i ∈ subMerkleReduce, Supported i := by
  intro i hi
  simp only [subMerkleReduce, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- Predicate for addresses outside `[0x2000, 0x2060)` AND outside `MERKLE_BUF` `[0x10000, 0x30000)`. -/
abbrev OutsideScratchMerkle : Nat → Prop := fun a => OutsideScratch a ∧ Outside MERKLE_BUF_BASE 0x30000 a

/-- Inner row-reduction loop of `subMerkleReduce` (`[27]..[46]`), matching `Spec.merkleReduceRow`! -/
private theorem subMerkleReduce_inner {img : Image}
    {base tree hShift H level : Nat} {baseHdr : Word}
    {pairQuery : Nat → Nat → Node → Node → Query}
    (hcode : CodeAt img base subMerkleReduce) (hbase : base + 212 < 2 ^ 64)
    (htree : tree < 2 ^ 64) (hH : H ≤ 12) (hlevel : level + 1 < 64)
    (hpq : ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((baseHdr ||| (BitVec.ofNat 64 lvl <<< hShift)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      pairQuery lvl ix l r)
    (nodes : Fin (2 ^ (H + 1)) → Node) :
    ∀ (rem idx : Nat) (hrem : 0 < rem) (hsum : idx + rem = 2 ^ H)
      (acc : Fin (2 ^ H) → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 27) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rT0 = 0#64 →
      s.getReg rA0 = BitVec.ofNat 64 0x2000 →
      s.getReg rA1 = BitVec.ofNat 64 64 →
      s.getReg rA2 = BitVec.ofNat 64 0x2040 →
      s.getReg rS0 = BitVec.ofNat 64 (2 ^ H) →
      s.getReg rT4 = (baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) →
      s.getReg rT5 = BitVec.ofNat 64 idx →
      s.getReg rT1 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
      s.getReg rT2 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx) →
      s.getMem 0x2008#64 = BitVec.ofNat 64 tree →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (∀ i : Fin (2 ^ H), i.val < idx →
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (acc i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (acc i)) →
      (∀ j : Fin (2 ^ (H + 1)), 2 * idx ≤ j.val →
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * j.val)) = nodeLo (nodes j) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * j.val + 8)) = nodeHi (nodes j)) →
      RunsP img s (merkleReduceRow pairQuery H level nodes rem idx acc)
        (fun parents s' =>
          s'.pc = BitVec.ofNat 64 (base + 4 * 47) ∧
          (∀ i : Fin (2 ^ H),
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (parents i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (parents i)) ∧
          s'.getMem 0x2008#64 = BitVec.ofNat 64 tree ∧
          s'.getMem 0x2030#64 = 0#64 ∧
          s'.getMem 0x2038#64 = 0#64 ∧
          (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT5 → r ≠ rT6 → s'.getReg r = s.getReg r) ∧
          MemAgree OutsideScratchMerkle s s')
        (20 * rem) ((19 + ORACLE_QUERY_RISCV_CYCLES) * rem) := by
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ k ih =>
    intro idx _ hsum acc s hpc hgp ht0 ha0 ha1 ha2 hs0 ht4 ht5 ht1 ht2 hm1 hm6 hm7 hacc hnodes
    have h2H : 2 ^ H ≤ 4096 := Nat.pow_le_pow_right (by decide) hH
    have hi : idx < 2 ^ H := by omega
    have hl : 2 * idx < 2 ^ (H + 1) := by rw [Nat.pow_succ]; omega
    have hr : 2 * idx + 1 < 2 ^ (H + 1) := by rw [Nat.pow_succ]; omega
    have hbd_mb : MERKLE_BUF_BASE + 32 * idx + 24 + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 16 * idx + 8 + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 16 * idx + 8 < 0x30000 := by
      dsimp [MERKLE_BUF_BASE, MEMORY_BYTES]; omega
    have hbd_q : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2010 + 8 ≤ MEMORY_BYTES ∧
        0x2018 + 8 ≤ MEMORY_BYTES ∧ 0x2020 + 8 ≤ MEMORY_BYTES ∧
        0x2028 + 8 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES]; omega
    set nL := nodes ⟨2 * idx, hl⟩
    set nR := nodes ⟨2 * idx + 1, hr⟩
    have hspec_eq : merkleReduceRow pairQuery H level nodes (k + 1) idx acc =
        (queryH (pairQuery (level + 1) idx nL nR) >>= fun ans =>
          merkleReduceRow pairQuery H level nodes k (idx + 1) (Function.update acc ⟨idx, hi⟩ (hashLoNode ans))) := by
      simp only [merkleReduceRow, hi, ↓reduceDIte, hashNode, nL, nR,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [hspec_eq]
    have hbl1 : (pairQuery (level + 1) idx nL nR).blocks = 1 := by
      rw [← hpq (level + 1) idx nL nR (by omega) hlevel (by omega)]; rfl
    refine RunsP.conseq
      (s1 := (((((((((((((20 * k + 8) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1))
      (c1 := ((((((((((((((19 + ORACLE_QUERY_RISCV_CYCLES) * k + 8) +
        ORACLE_QUERY_RISCV_CYCLES * (pairQuery (level + 1) idx nL nR).blocks) + 1) + 1) + 1) +
        1) + 1) + 1) + 1) + 1) + 1) + 1) + 1))
      ?_ (fun _ _ h => h) (by omega) (by rw [hbl1]; ring_nf; omega)
    -- [27] SLLI rT6, rT5, 32
    refine RunsP.step_alu hcode (k := 27) rfl hpc (by omega) trivial (by decide) rfl ?_
    set s28 := execInstrBr s (.SLLI rT6 rT5 32#6)
    have hs28_pc : s28.pc = BitVec.ofNat 64 (base + 4 * 28) := by
      simp only [s28, execInstrBr, hpc, pc_setPC, bv64_add_4_mul base 27 (by omega)]
    -- [28] OR rT6, rT4, rT6
    refine RunsP.step_alu hcode (k := 28) rfl hs28_pc (by omega) trivial (by decide) rfl ?_
    set s29 := execInstrBr s28 (.OR rT6 rT4 rT6)
    have hs29_pc : s29.pc = BitVec.ofNat 64 (base + 4 * 29) := by
      simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul base 28 (by omega)]
    have hs29_reg : ∀ r, r ≠ rT6 → s29.getReg r = s.getReg r := fun r hr' => by
      simp only [s29, s28, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr'.symm]
    have hs29_t6 : s29.getReg rT6 =
        ((baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) ||| (BitVec.ofNat 64 idx <<< 32)) := by
      simp only [s29, s28, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT6 ≠ .x0 by decide), reg_ne_get (show rT6 ≠ rT4 by decide),
        ht4, ht5, show (32#6 : BitVec 6).toNat = 32 by decide]
    have hs29_mem : ∀ a, s29.getMem a = s.getMem a := fun a => by
      simp only [s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- [29] SD rGp, rT6, 0
    refine RunsP.step_sd hcode (k := 29) rfl hs29_pc (by omega)
      (by rw [hs29_reg rGp (by decide), hgp, sext12_nat 0 (by decide),
            bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd_q.1 ?_
    set s30 := (s29.setMem (BitVec.ofNat 64 0x2000) (s29.getReg rT6)).setPC (s29.pc + 4)
    have hs30_pc : s30.pc = BitVec.ofNat 64 (base + 4 * 30) := by
      simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul base 29 (by omega)]
    -- [30..37] Load 4 words from t2 + {0,8,16,24} into QBUF1[2..5] (gp + {16,24,32,40})
    have hs30_reg : ∀ r, r ≠ rT6 → s30.getReg r = s.getReg r := fun r hr' => by
      simp only [s30, MachineState.getReg_setPC, getReg_setMem, hs29_reg r hr']
    have hmb_ne_q : ∀ (o : Nat), o < 32 →
        BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + o) ≠ 0x2000#64 ∧
        BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + o) ≠ 0x2010#64 ∧
        BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + o) ≠ 0x2018#64 ∧
        BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + o) ≠ 0x2020#64 ∧
        BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + o) ≠ 0x2028#64 := by
      intro o ho
      refine ⟨bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by decide),
              bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by decide),
              bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by decide),
              bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by decide),
              bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by decide)⟩
    have hnL := hnodes ⟨2 * idx, hl⟩ (le_refl _)
    have hnR := hnodes ⟨2 * idx + 1, hr⟩ (Nat.le_succ _)
    -- [30] LD rT6, rT2, 0
    refine RunsP.step_ld hcode (k := 30) (addr := MERKLE_BUF_BASE + 32 * idx) rfl hs30_pc (by omega)
      (by rw [hs30_reg rT2 (by decide), ht2, sext12_nat 0 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 32 * idx) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s31 := (s30.setReg rT6 (s30.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx)))).setPC (s30.pc + 4)
    have hs31_pc : s31.pc = BitVec.ofNat 64 (base + 4 * 31) := by
      simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul base 30 (by omega)]
    -- [31] SD rGp, rT6, 16
    refine RunsP.step_sd hcode (k := 31) rfl hs31_pc (by omega)
      (by simp only [s31, MachineState.getReg_setPC, reg_ne_get (show rT6 ≠ rGp by decide),
            hs30_reg rGp (by decide), hgp, sext12_nat 16 (by decide),
            bv64_add_ofNat GP_BASE 16 (by decide)])
      (by decide) hbd_q.2.1 ?_
    set s32 := (s31.setMem (BitVec.ofNat 64 0x2010) (s31.getReg rT6)).setPC (s31.pc + 4)
    have hs32_pc : s32.pc = BitVec.ofNat 64 (base + 4 * 32) := by
      simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul base 31 (by omega)]
    -- [32] LD rT6, rT2, 8
    refine RunsP.step_ld hcode (k := 32) (addr := MERKLE_BUF_BASE + 32 * idx + 8) rfl hs32_pc (by omega)
      (by simp only [s32, s31, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT6 ≠ rT2 by decide),
            hs30_reg rT2 (by decide), ht2, sext12_nat 8 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 32 * idx) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s33 := (s32.setReg rT6 (s32.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + 8)))).setPC (s32.pc + 4)
    have hs33_pc : s33.pc = BitVec.ofNat 64 (base + 4 * 33) := by
      simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul base 32 (by omega)]
    -- [33] SD rGp, rT6, 24
    refine RunsP.step_sd hcode (k := 33) rfl hs33_pc (by omega)
      (by simp only [s33, s32, s31, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT6 ≠ rGp by decide),
            hs30_reg rGp (by decide), hgp, sext12_nat 24 (by decide),
            bv64_add_ofNat GP_BASE 24 (by decide)])
      (by decide) hbd_q.2.2.1 ?_
    set s34 := (s33.setMem (BitVec.ofNat 64 0x2018) (s33.getReg rT6)).setPC (s33.pc + 4)
    have hs34_pc : s34.pc = BitVec.ofNat 64 (base + 4 * 34) := by
      simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul base 33 (by omega)]
    -- [34] LD rT6, rT2, 16
    refine RunsP.step_ld hcode (k := 34) (addr := MERKLE_BUF_BASE + 32 * idx + 16) rfl hs34_pc (by omega)
      (by simp only [s34, s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rT2 by decide), hs30_reg rT2 (by decide), ht2,
            sext12_nat 16 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 32 * idx) 16 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s35 := (s34.setReg rT6 (s34.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + 16)))).setPC (s34.pc + 4)
    have hs35_pc : s35.pc = BitVec.ofNat 64 (base + 4 * 35) := by
      simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul base 34 (by omega)]
    -- [35] SD rGp, rT6, 32
    refine RunsP.step_sd hcode (k := 35) rfl hs35_pc (by omega)
      (by simp only [s35, s34, s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rGp by decide), hs30_reg rGp (by decide), hgp,
            sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
      (by decide) hbd_q.2.2.2.1 ?_
    set s36 := (s35.setMem (BitVec.ofNat 64 0x2020) (s35.getReg rT6)).setPC (s35.pc + 4)
    have hs36_pc : s36.pc = BitVec.ofNat 64 (base + 4 * 36) := by
      simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul base 35 (by omega)]
    -- [36] LD rT6, rT2, 24
    refine RunsP.step_ld hcode (k := 36) (addr := MERKLE_BUF_BASE + 32 * idx + 24) rfl hs36_pc (by omega)
      (by simp only [s36, s35, s34, s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rT2 by decide), hs30_reg rT2 (by decide), ht2,
            sext12_nat 24 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 32 * idx) 24 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s37 := (s36.setReg rT6 (s36.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * idx + 24)))).setPC (s36.pc + 4)
    have hs37_pc : s37.pc = BitVec.ofNat 64 (base + 4 * 37) := by
      simp only [s37, hs36_pc, pc_setPC, bv64_add_4_mul base 36 (by omega)]
    -- [37] SD rGp, rT6, 40
    refine RunsP.step_sd hcode (k := 37) rfl hs37_pc (by omega)
      (by simp only [s37, s36, s35, s34, s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rGp by decide), hs30_reg rGp (by decide), hgp,
            sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
      (by decide) hbd_q.2.2.2.2.1 ?_
    set s38 := (s37.setMem (BitVec.ofNat 64 0x2028) (s37.getReg rT6)).setPC (s37.pc + 4)
    have hs38_pc : s38.pc = BitVec.ofNat 64 (base + 4 * 38) := by
      simp only [s38, hs37_pc, pc_setPC, bv64_add_4_mul base 37 (by omega)]
    have hs38_reg : ∀ r, r ≠ rT6 → s38.getReg r = s.getReg r := fun r hr' => by
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get hr'.symm, hs30_reg r hr']
    have hs38_a0 : s38.getReg rA0 = BitVec.ofNat 64 0x2000 := by rw [hs38_reg rA0 (by decide), ha0]
    have hs38_a1 : s38.getReg rA1 = BitVec.ofNat 64 64 := by rw [hs38_reg rA1 (by decide), ha1]
    have hs38_a2 : s38.getReg rA2 = BitVec.ofNat 64 0x2040 := by rw [hs38_reg rA2 (by decide), ha2]
    have hs38_t0 : s38.getReg rT0 = 0#64 := by rw [hs38_reg rT0 (by decide), ht0]
    have hs38_val : hashArgumentsValid s38 = true :=
      hashArgumentsValid_of_nat s38 0x2000 64 0x2040 hs38_a0 hs38_a1 hs38_a2
        (by decide) (by decide) (by decide) (by dsimp [MEMORY_BYTES]; omega)
        (by decide) hbd_q.2.2.2.2.2.1
    have hs38_agree : MemAgree OutsideScratch s s38 := by
      intro a ha
      have hne : ∀ m, ¬ OutsideScratch m → m < 2 ^ 64 → a ≠ BitVec.ofNat 64 m := by
        intro m hm hlt heq
        have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat; exact hm (hnat ▸ ha)
      simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
        MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 0x2028 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2020 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2018 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2010 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2000 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
        hs29_mem]
    have hs38_in : hashInput s38 = pairQuery (level + 1) idx nL nR := by
      rw [hashInput_qbuf1 s38 hs38_a0 hs38_a1]
      have hm0 : s38.getMem 0x2000#64 =
          ((baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) ||| (BitVec.ofNat 64 idx <<< 32)) := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_eq, hs29_t6]
      have hm1' : s38.getMem 0x2008#64 = BitVec.ofNat 64 tree := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2000#64), hs29_mem, hm1]
      have hm2' : s38.getMem 0x2010#64 = nodeLo nL := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by simpa using (hmb_ne_q 0 (by decide)).1), hs29_mem]
        simpa [show 16 * (2 * idx) = 32 * idx by omega] using hnL.1
      have hm3' : s38.getMem 0x2018#64 = nodeHi nL := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (hmb_ne_q 8 (by decide)).2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 8 (by decide)).1, hs29_mem]
        simpa [show 16 * (2 * idx) = 32 * idx by omega] using hnL.2
      have hm4' : s38.getMem 0x2020#64 = nodeLo nR := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (hmb_ne_q 16 (by decide)).2.2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 16 (by decide)).2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 16 (by decide)).1, hs29_mem]
        simpa [show MERKLE_BUF_BASE + 16 * (2 * idx + 1) = MERKLE_BUF_BASE + 32 * idx + 16 by omega] using hnR.1
      have hm5' : s38.getMem 0x2028#64 = nodeHi nR := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (hmb_ne_q 24 (by decide)).2.2.2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 24 (by decide)).2.2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 24 (by decide)).2.1,
          MachineState.getMem_setMem_ne (hmb_ne_q 24 (by decide)).1, hs29_mem]
        simpa [show MERKLE_BUF_BASE + 16 * (2 * idx + 1) + 8 = MERKLE_BUF_BASE + 32 * idx + 24 by omega] using hnR.2
      have hm6' : s38.getMem 0x2030#64 = 0#64 := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2000#64), hs29_mem, hm6]
      have hm7' : s38.getMem 0x2038#64 = 0#64 := by
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC,
          MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2000#64), hs29_mem, hm7]
      rw [hm0, hm1', hm2', hm3', hm4', hm5', hm6', hm7']
      exact hpq (level + 1) idx nL nR (by omega) hlevel (by omega)
    -- [38] ECALL (HASH)
    refine RunsP.hash_at hcode (k := 38) rfl hs38_pc (by omega) hs38_t0 hs38_val hs38_in fun ans => ?_
    set s39 := writeHash s38 ans
    have hs39_pc : s39.pc = BitVec.ofNat 64 (base + 4 * 39) := by
      rw [pc_writeHash, hs38_pc, bv64_add_4_mul base 38 (by omega)]
    have hs39_reg : ∀ r, r ≠ rT6 → s39.getReg r = s.getReg r := fun r hr' => by
      rw [writeHash_getReg, hs38_reg r hr']
    have hs39_h0 : s39.getMem 0x2040#64 = nodeLo (hashLoNode ans) := by
      rw [writeHash_getMem_0 s38 ans 0x2040 hs38_a2 hbd_q.2.2.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans
    have hs39_h1 : s39.getMem 0x2048#64 = nodeHi (hashLoNode ans) := by
      rw [writeHash_getMem_1 s38 ans 0x2040 hs38_a2 hbd_q.2.2.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans
    have hs39_agree : MemAgree OutsideScratch s s39 :=
      hs38_agree.trans (MemAgree.writeHash hs38_a2 hbd_q.2.2.2.2.2.1
        (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide))
        (not_outsideScratch_of_range _ (by decide) (by decide)) (not_outsideScratch_of_range _ (by decide) (by decide)))
    have hs39_lo : MemAgree (fun a => a < 0x2040) s38 s39 :=
      MemAgree.writeHash hs38_a2 hbd_q.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega)
    have hs39_q : s39.getMem 0x2008#64 = BitVec.ofNat 64 tree ∧
        s39.getMem 0x2030#64 = 0#64 ∧ s39.getMem 0x2038#64 = 0#64 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hs39_lo 0x2008#64 (by decide)]
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2000#64), hs29_mem, hm1]
      · rw [hs39_lo 0x2030#64 (by decide)]
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2000#64), hs29_mem, hm6]
      · rw [hs39_lo 0x2038#64 (by decide)]
        simp only [s38, s37, s36, s35, s34, s33, s32, s31, s30, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2038#64 ≠ 0x2000#64), hs29_mem, hm7]
    -- [39] LD rT6, rGp, 64; [40] SD rT1, rT6, 0; [41] LD rT6, rGp, 72; [42] SD rT1, rT6, 8
    refine RunsP.step_ld hcode (k := 39) rfl hs39_pc (by omega)
      (by rw [hs39_reg rGp (by decide), hgp, sext12_nat 64 (by decide),
            bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.1 ?_
    set s40 := (s39.setReg rT6 (s39.getMem (BitVec.ofNat 64 0x2040))).setPC (s39.pc + 4)
    have hs40_pc : s40.pc = BitVec.ofNat 64 (base + 4 * 40) := by
      simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul base 39 (by omega)]
    refine RunsP.step_sd hcode (k := 40) (addr := MERKLE_BUF_BASE + 16 * idx) rfl hs40_pc (by omega)
      (by simp only [s40, MachineState.getReg_setPC, reg_ne_get (show rT6 ≠ rT1 by decide),
            hs39_reg rT1 (by decide), ht1, sext12_nat 0 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s41 := (s40.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) (s40.getReg rT6)).setPC (s40.pc + 4)
    have hs41_pc : s41.pc = BitVec.ofNat 64 (base + 4 * 41) := by
      simp only [s41, hs40_pc, pc_setPC, bv64_add_4_mul base 40 (by omega)]
    refine RunsP.step_ld hcode (k := 41) rfl hs41_pc (by omega)
      (by simp only [s41, s40, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rGp by decide), hs39_reg rGp (by decide), hgp,
            sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
      (by decide) hbd_q.2.2.2.2.2.2.2 ?_
    set s42 := (s41.setReg rT6 (s41.getMem (BitVec.ofNat 64 0x2048))).setPC (s41.pc + 4)
    have hs42_pc : s42.pc = BitVec.ofNat 64 (base + 4 * 42) := by
      simp only [s42, hs41_pc, pc_setPC, bv64_add_4_mul base 41 (by omega)]
    refine RunsP.step_sd hcode (k := 42) (addr := MERKLE_BUF_BASE + 16 * idx + 8) rfl hs42_pc (by omega)
      (by simp only [s42, s41, s40, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT6 ≠ rT1 by decide), hs39_reg rT1 (by decide), ht1,
            sext12_nat 8 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
    set s43 := (s42.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) (s42.getReg rT6)).setPC (s42.pc + 4)
    have hs43_pc : s43.pc = BitVec.ofNat 64 (base + 4 * 43) := by
      simp only [s43, hs42_pc, pc_setPC, bv64_add_4_mul base 42 (by omega)]
    -- [43] ADDI rT1, rT1, 16; [44] ADDI rT2, rT2, 32; [45] ADDI rT5, rT5, 1
    refine RunsP.step_alu hcode (k := 43) rfl hs43_pc (by omega) trivial (by decide) rfl ?_
    set s44 := execInstrBr s43 (.ADDI rT1 rT1 (imm12 16))
    have hs44_pc : s44.pc = BitVec.ofNat 64 (base + 4 * 44) := by
      simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul base 43 (by omega)]
    refine RunsP.step_alu hcode (k := 44) rfl hs44_pc (by omega) trivial (by decide) rfl ?_
    set s45 := execInstrBr s44 (.ADDI rT2 rT2 (imm12 32))
    have hs45_pc : s45.pc = BitVec.ofNat 64 (base + 4 * 45) := by
      simp only [s45, execInstrBr, hs44_pc, pc_setPC, bv64_add_4_mul base 44 (by omega)]
    refine RunsP.step_alu hcode (k := 45) rfl hs45_pc (by omega) trivial (by decide) rfl ?_
    set s46 := execInstrBr s45 (.ADDI rT5 rT5 (imm12 1))
    have hs46_pc : s46.pc = BitVec.ofNat 64 (base + 4 * 46) := by
      simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul base 45 (by omega)]
    have hs43_reg : ∀ r, r ≠ rT6 → s43.getReg r = s.getReg r := fun r hr' => by
      simp only [s43, s42, s41, s40, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get hr'.symm, hs39_reg r hr']
    have hs46_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT5 → r ≠ rT6 → s46.getReg r = s.getReg r := by
      intro r ht1' ht2' ht5' ht6'
      simp only [s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get ht5'.symm, reg_ne_get ht2'.symm, reg_ne_get ht1'.symm, hs43_reg r ht6']
    have hs46_t1 : s46.getReg rT1 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * (idx + 1)) := by
      simp only [s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT5 ≠ rT1 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hs43_reg rT1 (by decide), ht1,
        sext12_nat 16 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 16 (by dsimp [MERKLE_BUF_BASE]; omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs46_t2 : s46.getReg rT2 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * (idx + 1)) := by
      simp only [s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT5 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
        reg_ne_get (show rT1 ≠ rT2 by decide), hs43_reg rT2 (by decide), ht2,
        sext12_nat 32 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 32 * idx) 32 (by dsimp [MERKLE_BUF_BASE]; omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs46_t5 : s46.getReg rT5 = BitVec.ofNat 64 (idx + 1) := by
      simp only [s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT5 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT5 by decide),
        reg_ne_get (show rT1 ≠ rT5 by decide), hs43_reg rT5 (by decide), ht5,
        sext12_nat 1 (by decide), bv64_add_ofNat idx 1 (by omega)]
    have hs46_s0 : s46.getReg rS0 = BitVec.ofNat 64 (2 ^ H) := by
      rw [hs46_reg rS0 (by decide) (by decide) (by decide) (by decide), hs0]
    have hs46_mem_ne : ∀ a : Word,
        a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
        a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) →
        s46.getMem a = s39.getMem a := by
      intro a hne0 hne1
      simp only [s46, s45, s44, s43, s42, s41, s40, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0]
    have hs46_w0 : s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) = nodeLo (hashLoNode ans) := by
      have hne_w : BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) ≠
          BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
        bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
      simp only [s46, s45, s44, s43, s42, s41, s40, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne_w,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide), hs39_h0]
    have hs46_w1 : s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) = nodeHi (hashLoNode ans) := by
      have hne48 : (0x2048#64 : Word) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) :=
        bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)
      simp only [s46, s45, s44, s43, s42, s41, s40, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne hne48, hs39_h1]
    have hs46_agree : MemAgree OutsideScratchMerkle s s46 := by
      intro a ha
      have hne0 : a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) := by
        intro heq; have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at hnat
        have := ha.2; dsimp [Outside, MERKLE_BUF_BASE] at this hnat; omega
      have hne1 : a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) := by
        intro heq; have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at hnat
        have := ha.2; dsimp [Outside, MERKLE_BUF_BASE] at this hnat; omega
      rw [hs46_mem_ne a hne0 hne1, hs39_agree a ha.1]
    have hs46_acc : ∀ i : Fin (2 ^ H), i.val < idx + 1 →
        s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) =
          nodeLo (Function.update acc ⟨idx, hi⟩ (hashLoNode ans) i) ∧
        s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) =
          nodeHi (Function.update acc ⟨idx, hi⟩ (hashLoNode ans) i) := by
      intro i hilt
      by_cases heq : i.val = idx
      · have hfin : i = ⟨idx, hi⟩ := Fin.ext heq
        subst hfin; simp only [Function.update_self]; exact ⟨hs46_w0, hs46_w1⟩
      · have hne : i ≠ ⟨idx, hi⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hilt' : i.val < idx := by omega
        have hout0 : OutsideScratch (MERKLE_BUF_BASE + 16 * i.val) := by
          dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE, QBUF1_BASE]; omega
        have hout1 : OutsideScratch (MERKLE_BUF_BASE + 16 * i.val + 8) := by
          dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE, QBUF1_BASE]; omega
        have hlt_i : MERKLE_BUF_BASE + 16 * i.val + 8 < 2 ^ 64 := by dsimp [MERKLE_BUF_BASE]; omega
        have h1 : s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) =
            s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) := by
          rw [hs46_mem_ne _
            (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
            (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))]
          exact hs39_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout0)
        have h2 : s46.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) =
            s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) := by
          rw [hs46_mem_ne _
            (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
            (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))]
          exact hs39_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout1)
        rw [h1, h2]; exact hacc i hilt'
    -- [46] BNE rT5, rS0, -76
    refine RunsP.step_alu hcode (k := 46) rfl hs46_pc (by omega) (by trivial) (by decide) rfl ?_
    set s47 := execInstrBr s46 (.BNE rT5 rS0 (imm13 (-76)))
    cases k with
    | zero =>
      have hdone : idx + 1 = 2 ^ H := by omega
      have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 (2 ^ H)) = false := by
        rw [hdone]; simp
      have hs47_pc : s47.pc = BitVec.ofNat 64 (base + 4 * 47) := by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs46_pc, bv64_add_4_mul base 46 (by omega)]
      have hs47_reg : ∀ r, s47.getReg r = s46.getReg r := fun r => by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, Bool.false_eq_true, ↓reduceIte,
          MachineState.getReg_setPC]
      have hs47_mem : ∀ a, s47.getMem a = s46.getMem a := fun a => by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, Bool.false_eq_true, ↓reduceIte,
          MachineState.getMem_setPC]
      simp only [merkleReduceRow]
      refine RunsP.ret ?_
      refine ⟨hs47_pc, fun i => by rw [hs47_mem, hs47_mem]; exact hs46_acc i (by omega),
        ?_, ?_, ?_, fun r h1 h2 h3 h4 => by rw [hs47_reg]; exact hs46_reg r h1 h2 h3 h4,
        fun a ha => by rw [hs47_mem]; exact hs46_agree a ha⟩
      · rw [hs47_mem, hs46_mem_ne _
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
          hs39_q.1]
      · rw [hs47_mem, hs46_mem_ne _
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
          hs39_q.2.1]
      · rw [hs47_mem, hs46_mem_ne _
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
          (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
          hs39_q.2.2]
    | succ k' =>
      have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 (2 ^ H)) = true := by
        rw [bv64_bne_iff (idx + 1) (2 ^ H) (by omega) (by omega)]; simp; omega
      have hs47_pc : s47.pc = BitVec.ofNat 64 (base + 4 * 27) := by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, ↓reduceIte, pc_setPC, hs46_pc]
        rw [bv64_add_sext13 (base + 4 * 46) (-76) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs47_reg : ∀ r, s47.getReg r = s46.getReg r := fun r => by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs47_mem : ∀ a, s47.getMem a = s46.getMem a := fun a => by
        simp only [s47, execInstrBr, hs46_t5, hs46_s0, hbne, ↓reduceIte, MachineState.getMem_setPC]
      have hrec := ih (idx + 1) (Nat.succ_pos k') (by omega)
        (Function.update acc ⟨idx, hi⟩ (hashLoNode ans)) s47 hs47_pc
        (by rw [hs47_reg, hs46_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
        (by rw [hs47_reg, hs46_reg rT0 (by decide) (by decide) (by decide) (by decide), ht0])
        (by rw [hs47_reg, hs46_reg rA0 (by decide) (by decide) (by decide) (by decide), ha0])
        (by rw [hs47_reg, hs46_reg rA1 (by decide) (by decide) (by decide) (by decide), ha1])
        (by rw [hs47_reg, hs46_reg rA2 (by decide) (by decide) (by decide) (by decide), ha2])
        (by rw [hs47_reg, hs46_s0])
        (by rw [hs47_reg, hs46_reg rT4 (by decide) (by decide) (by decide) (by decide), ht4])
        (by rw [hs47_reg, hs46_t5])
        (by rw [hs47_reg, hs46_t1])
        (by rw [hs47_reg, hs46_t2])
        (by rw [hs47_mem, hs46_mem_ne _
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hs39_q.1])
        (by rw [hs47_mem, hs46_mem_ne _
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hs39_q.2.1])
        (by rw [hs47_mem, hs46_mem_ne _
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hs39_q.2.2])
        (fun i hilt => by rw [hs47_mem, hs47_mem]; exact hs46_acc i hilt)
        (fun j hjge => by
          have hj_gt : idx < j.val := by omega
          have hlt_j : MERKLE_BUF_BASE + 16 * j.val + 8 < 2 ^ 64 := by
            have hj_lt : j.val < 2 * 2 ^ H := by
              have h1 := j.isLt; have h2 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [Nat.pow_succ]; omega
              omega
            dsimp [MERKLE_BUF_BASE]; omega
          have hout0 : OutsideScratch (MERKLE_BUF_BASE + 16 * j.val) := by
            dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE, QBUF1_BASE]; omega
          have hout1 : OutsideScratch (MERKLE_BUF_BASE + 16 * j.val + 8) := by
            dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE, QBUF1_BASE]; omega
          rw [hs47_mem, hs47_mem,
            hs46_mem_ne _
              (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs46_mem_ne _
              (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs39_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout0),
            hs39_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout1)]
          exact hnodes j (by omega))
      refine hrec.conseq_post fun parents s' hs' => ?_
      rcases hs' with ⟨hpc', hpar', hm1'', hm6'', hm7'', hregs', hmem'⟩
      refine ⟨hpc', hpar', hm1'', hm6'', hm7'', ?_, hs46_agree.trans (fun a ha => by rw [hmem' a ha, hs47_mem])⟩
      intro r ht1' ht2' ht5' ht6'
      rw [hregs' r ht1' ht2' ht5' ht6', hs47_reg, hs46_reg r ht1' ht2' ht5' ht6']

/-- Outer loop of `subMerkleReduce` (`[11]..[52]`), for `1 ≤ H ≤ 13`, matching `Spec.merkleReduce`! -/
private theorem subMerkleReduce_outer {img : Image}
    {base retPC tree hShift : Nat} {baseHdr : Word}
    {pairQuery : Nat → Nat → Node → Node → Query}
    (hcode : CodeAt img base subMerkleReduce) (hbase : base + 212 < 2 ^ 64)
    (htree : tree < 2 ^ 64) (hhsh : hShift < 64)
    (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hpq : ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((baseHdr ||| (BitVec.ofNat 64 lvl <<< hShift)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      pairQuery lvl ix l r) :
    ∀ (H : Nat) (hH : 0 < H) (hH13 : H ≤ 13) (level : Nat) (hlim : level + H < 64)
      (nodes : Fin (2 ^ H) → Node) (target : Nat) (htarget : target < 2 ^ H)
      (authPtr : Nat) (hptr_al : authPtr % 8 = 0)
      (hptr_out : authPtr = 0 ∨ (∀ k < H,
        OutsideScratchMerkle (authPtr + 16 * k) ∧ OutsideScratchMerkle (authPtr + 16 * k + 8) ∧
        authPtr + 16 * H ≤ MEMORY_BYTES))
      (s : MachineState),
      s.pc = BitVec.ofNat 64 (base + 4 * 11) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rRa = BitVec.ofNat 64 retPC →
      s.getReg rT0 = 0#64 →
      s.getReg rA0 = BitVec.ofNat 64 0x2000 →
      s.getReg rA1 = BitVec.ofNat 64 64 →
      s.getReg rA2 = BitVec.ofNat 64 0x2040 →
      s.getReg rA3 = baseHdr →
      s.getReg rA5 = BitVec.ofNat 64 H →
      s.getReg rA6 = BitVec.ofNat 64 target →
      s.getReg rA7 = BitVec.ofNat 64 hShift →
      s.getReg rT3 = BitVec.ofNat 64 (level + 1) →
      s.getReg rS0 = BitVec.ofNat 64 (2 ^ H) →
      s.getReg rS1 = BitVec.ofNat 64 MERKLE_BUF_BASE →
      s.getReg rS2 = BitVec.ofNat 64 authPtr →
      s.getMem 0x2008#64 = BitVec.ofNat 64 tree →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (∀ i : Fin (2 ^ H),
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (nodes i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (nodes i)) →
      RunsP img s (merkleReduce pairQuery H level nodes target)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 retPC ∧
          s'.getReg rS0 = nodeLo res.1 ∧
          s'.getReg rS1 = nodeHi res.1 ∧
          s'.getReg rS2 = BitVec.ofNat 64 (if authPtr = 0 then 0 else authPtr + 16 * H) ∧
          (authPtr ≠ 0 → ∀ i : Fin H,
            s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val)) = nodeLo (res.2 i) ∧
            s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val + 8)) = nodeHi (res.2 i)) ∧
          (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
                r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
                r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
          MemAgree (fun a => OutsideScratchMerkle a ∧ (authPtr = 0 ∨ Outside authPtr (authPtr + 16 * H) a)) s s')
        (3 + 19 * H + 20 * (2 ^ H - 1))
        (3 + 19 * H + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ H - 1)) := by
  intro H
  induction H with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk13 level hlim nodes target htarget authPtr hptr_al hptr_out s
      hpc hgp hra ht0 ha0 ha1 ha2 ha3 ha5 ha6 ha7 ht3 hs0 hs1 hs2 hm1 hm6 hm7 hnodes
    have h2k : 2 ^ k ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 12 by omega)
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hxor_lt : target ^^^ 1 < 2 ^ (k + 1) := by
      have h1 := Nat.xor_lt_two_pow htarget (show 1 < 2 ^ (k + 1) by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega)
      exact h1
    have hsib_mod : (target ^^^ 1) % 2 ^ (k + 1) = target ^^^ 1 := Nat.mod_eq_of_lt hxor_lt
    set sib := nodes ⟨(target ^^^ 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hsib_eq : sib = nodes ⟨target ^^^ 1, hxor_lt⟩ := by
      dsimp [sib]; congr 1; exact Fin.ext hsib_mod
    -- Helper: continuation from [20] (`mr_nosib`) after optional sibling capture!
    set nextPtr : Nat := if authPtr = 0 then 0 else authPtr + 16
    have hfrom20 : ∀ (s20 : MachineState),
        s20.pc = BitVec.ofNat 64 (base + 4 * 20) →
        s20.getReg rGp = BitVec.ofNat 64 GP_BASE →
        s20.getReg rRa = BitVec.ofNat 64 retPC →
        s20.getReg rT0 = 0#64 →
        s20.getReg rA0 = BitVec.ofNat 64 0x2000 →
        s20.getReg rA1 = BitVec.ofNat 64 64 →
        s20.getReg rA2 = BitVec.ofNat 64 0x2040 →
        s20.getReg rA3 = baseHdr →
        s20.getReg rA5 = BitVec.ofNat 64 (k + 1) →
        s20.getReg rA6 = BitVec.ofNat 64 target →
        s20.getReg rA7 = BitVec.ofNat 64 hShift →
        s20.getReg rT3 = BitVec.ofNat 64 (level + 1) →
        s20.getReg rS0 = BitVec.ofNat 64 (2 ^ (k + 1)) →
        s20.getReg rS1 = BitVec.ofNat 64 MERKLE_BUF_BASE →
        s20.getReg rS2 = BitVec.ofNat 64 nextPtr →
        (∀ r, r ≠ rT1 → r ≠ rT4 → r ≠ rT5 → r ≠ rS2 → s20.getReg r = s.getReg r) →
        s20.getMem 0x2008#64 = BitVec.ofNat 64 tree →
        s20.getMem 0x2030#64 = 0#64 →
        s20.getMem 0x2038#64 = 0#64 →
        (∀ i : Fin (2 ^ (k + 1)),
          s20.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (nodes i) ∧
          s20.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (nodes i)) →
        (authPtr ≠ 0 →
          s20.getMem (BitVec.ofNat 64 authPtr) = nodeLo sib ∧
          s20.getMem (BitVec.ofNat 64 (authPtr + 8)) = nodeHi sib) →
        MemAgree (fun a => OutsideScratchMerkle a ∧ (authPtr = 0 ∨ Outside authPtr (authPtr + 16) a)) s s20 →
        RunsP img s20 (merkleReduce pairQuery (k + 1) level nodes target)
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 retPC ∧
            s'.getReg rS0 = nodeLo res.1 ∧
            s'.getReg rS1 = nodeHi res.1 ∧
            s'.getReg rS2 = BitVec.ofNat 64 (if authPtr = 0 then 0 else authPtr + 16 * (k + 1)) ∧
            (authPtr ≠ 0 → ∀ i : Fin (k + 1),
              s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val)) = nodeLo (res.2 i) ∧
              s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val + 8)) = nodeHi (res.2 i)) ∧
            (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
                  r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
                  r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
            MemAgree (fun a => OutsideScratchMerkle a ∧ (authPtr = 0 ∨ Outside authPtr (authPtr + 16 * (k + 1)) a)) s s')
          (3 + 19 * k + 10 + 20 * (2 ^ (k + 1) - 1))
          (3 + 19 * k + 10 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (k + 1) - 1)) := by
      intro s20 hs20_pc hs20_gp hs20_ra hs20_t0 hs20_a0 hs20_a1 hs20_a2 hs20_a3 hs20_a5 hs20_a6
        hs20_a7 hs20_t3 hs20_s0 hs20_s1 hs20_s2 hs20_reg hs20_m1 hs20_m6 hs20_m7 hs20_nodes
        hs20_sib hs20_agree
      -- [20..26]: 7 ALU setup steps before `subMerkleReduce_inner`!
      have hpow_sub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      refine RunsP.conseq
        (s1 := (((((((20 * 2 ^ k + (3 + 19 * k + 3 + 20 * (2 ^ k - 1))) + 1) + 1) + 1) + 1) + 1) + 1) + 1)
        (c1 := (((((((((19 + ORACLE_QUERY_RISCV_CYCLES) * 2 ^ k) +
          (3 + 19 * k + 3 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ k - 1))) + 1) + 1) + 1) + 1) + 1) + 1) + 1)
        ?_ (fun _ _ h => h) (by rw [hpow_sub]; ring_nf; omega) (by rw [hpow_sub]; ring_nf; omega)
      -- [20] SRLI rS0, rS0, 1
      refine RunsP.step_alu hcode (k := 20) rfl hs20_pc (by omega) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.SRLI rS0 rS0 1#6)
      have hs21_pc : s21.pc = BitVec.ofNat 64 (base + 4 * 21) := by
        simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul base 20 (by omega)]
      -- [21] SRLI rA6, rA6, 1
      refine RunsP.step_alu hcode (k := 21) rfl hs21_pc (by omega) trivial (by decide) rfl ?_
      set s22 := execInstrBr s21 (.SRLI rA6 rA6 1#6)
      have hs22_pc : s22.pc = BitVec.ofNat 64 (base + 4 * 22) := by
        simp only [s22, execInstrBr, hs21_pc, pc_setPC, bv64_add_4_mul base 21 (by omega)]
      -- [22] SLL rT4, rT3, rA7
      refine RunsP.step_alu hcode (k := 22) rfl hs22_pc (by omega) trivial (by decide) rfl ?_
      set s23 := execInstrBr s22 (.SLL rT4 rT3 rA7)
      have hs23_pc : s23.pc = BitVec.ofNat 64 (base + 4 * 23) := by
        simp only [s23, execInstrBr, hs22_pc, pc_setPC, bv64_add_4_mul base 22 (by omega)]
      -- [23] OR rT4, rA3, rT4
      refine RunsP.step_alu hcode (k := 23) rfl hs23_pc (by omega) (by trivial) (by decide) rfl ?_
      set s24 := execInstrBr s23 (.OR rT4 rA3 rT4)
      have hs24_pc : s24.pc = BitVec.ofNat 64 (base + 4 * 24) := by
        simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul base 23 (by omega)]
      -- [24] ADDI rT5, rZero, 0
      refine RunsP.step_alu hcode (k := 24) rfl hs24_pc (by omega) trivial (by decide) rfl ?_
      set s25 := execInstrBr s24 (.ADDI rT5 rZero (imm12 0))
      have hs25_pc : s25.pc = BitVec.ofNat 64 (base + 4 * 25) := by
        simp only [s25, execInstrBr, hs24_pc, pc_setPC, bv64_add_4_mul base 24 (by omega)]
      -- [25] ADDI rT1, rS1, 0
      refine RunsP.step_alu hcode (k := 25) rfl hs25_pc (by omega) trivial (by decide) rfl ?_
      set s26 := execInstrBr s25 (.ADDI rT1 rS1 (imm12 0))
      have hs26_pc : s26.pc = BitVec.ofNat 64 (base + 4 * 26) := by
        simp only [s26, execInstrBr, hs25_pc, pc_setPC, bv64_add_4_mul base 25 (by omega)]
      -- [26] ADDI rT2, rS1, 0
      refine RunsP.step_alu hcode (k := 26) rfl hs26_pc (by omega) trivial (by decide) rfl ?_
      set s27 := execInstrBr s26 (.ADDI rT2 rS1 (imm12 0))
      have hs27_pc : s27.pc = BitVec.ofNat 64 (base + 4 * 27) := by
        simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul base 26 (by omega)]
      have hs27_reg : ∀ r, r ≠ rS0 → r ≠ rA6 → r ≠ rT4 → r ≠ rT5 → r ≠ rT1 → r ≠ rT2 →
          s27.getReg r = s20.getReg r := by
        intro r hs0' ha6' ht4' ht5' ht1' ht2'
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get ht2'.symm, reg_ne_get ht1'.symm, reg_ne_get ht5'.symm,
          reg_ne_get ht4'.symm, reg_ne_get ha6'.symm, reg_ne_get hs0'.symm]
      have hs27_mem : ∀ a, s27.getMem a = s20.getMem a := fun a => by
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs27_s0 : s27.getReg rS0 = BitVec.ofNat 64 (2 ^ k) := by
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT2 ≠ rS0 by decide), reg_ne_get (show rT1 ≠ rS0 by decide),
          reg_ne_get (show rT5 ≠ rS0 by decide), reg_ne_get (show rT4 ≠ rS0 by decide),
          reg_ne_get (show rA6 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide),
          hs20_s0, show (1#6 : BitVec 6).toNat = 1 by decide,
          bv64_shr_ofNat (2 ^ (k + 1)) 1 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs27_a6 : s27.getReg rA6 = BitVec.ofNat 64 (target >>> 1) := by
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT2 ≠ rA6 by decide), reg_ne_get (show rT1 ≠ rA6 by decide),
          reg_ne_get (show rT5 ≠ rA6 by decide), reg_ne_get (show rT4 ≠ rA6 by decide),
          reg_eq_get (show rA6 ≠ .x0 by decide), reg_ne_get (show rS0 ≠ rA6 by decide),
          hs20_a6, show (1#6 : BitVec 6).toNat = 1 by decide,
          bv64_shr_ofNat target 1 (by omega), Nat.shiftRight_eq_div_pow]
      have hs27_t4 : s27.getReg rT4 = (baseHdr ||| (BitVec.ofNat 64 (level + 1) <<< hShift)) := by
        have ha7_mod : (BitVec.ofNat 64 hShift).toNat % 64 = hShift := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show hShift < 2 ^ 64 by omega), Nat.mod_eq_of_lt hhsh]
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT2 ≠ rT4 by decide), reg_ne_get (show rT1 ≠ rT4 by decide),
          reg_ne_get (show rT5 ≠ rT4 by decide), reg_eq_get (show rT4 ≠ .x0 by decide),
          reg_ne_get (show rT4 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
          reg_ne_get (show rS0 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rT3 by decide),
          reg_ne_get (show rS0 ≠ rT3 by decide), reg_ne_get (show rA6 ≠ rA7 by decide),
          reg_ne_get (show rS0 ≠ rA7 by decide), hs20_a3, hs20_t3, hs20_a7, ha7_mod]
      have hs27_t5 : s27.getReg rT5 = BitVec.ofNat 64 0 := by
        simp only [s27, s26, s25, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT2 ≠ rT5 by decide), reg_ne_get (show rT1 ≠ rT5 by decide),
          reg_eq_get (show rT5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)]
      have hs27_t1 : s27.getReg rT1 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * 0) := by
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rT2 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
          reg_ne_get (show rT5 ≠ rS1 by decide), reg_ne_get (show rT4 ≠ rS1 by decide),
          reg_ne_get (show rA6 ≠ rS1 by decide), reg_ne_get (show rS0 ≠ rS1 by decide),
          hs20_s1, sext12_nat 0 (by decide), BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
      have hs27_t2 : s27.getReg rT2 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * 0) := by
        simp only [s27, s26, s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rT2 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS1 by decide),
          reg_ne_get (show rT5 ≠ rS1 by decide), reg_ne_get (show rT4 ≠ rS1 by decide),
          reg_ne_get (show rA6 ≠ rS1 by decide), reg_ne_get (show rS0 ≠ rS1 by decide),
          hs20_s1, sext12_nat 0 (by decide), BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
      -- Run `subMerkleReduce_inner` via `RunsP.bind`!
      have hspec_unfold : merkleReduce pairQuery (k + 1) level nodes target =
          (merkleReduceRow pairQuery k level nodes (2 ^ k) 0 (fun _ => 0) >>= fun parents =>
            merkleReduce pairQuery k (level + 1) parents (target >>> 1) >>= fun sub =>
              pure (sub.1, fun i : Fin (k + 1) =>
                if hi0 : i.val = 0 then sib else sub.2 ⟨i.val - 1, by omega⟩)) := by
        simp only [merkleReduce, sib]
      rw [hspec_unfold]
      refine RunsP.bind
        (subMerkleReduce_inner hcode hbase htree (by omega) (by omega) hpq nodes (2 ^ k) 0
          (Nat.pow_pos (by decide)) (by omega) (fun _ => 0) s27 hs27_pc
          (by rw [hs27_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_gp])
          (by rw [hs27_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_t0])
          (by rw [hs27_reg rA0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a0])
          (by rw [hs27_reg rA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a1])
          (by rw [hs27_reg rA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a2])
          hs27_s0 hs27_t4 hs27_t5 hs27_t1 hs27_t2
          (by rw [hs27_mem, hs20_m1]) (by rw [hs27_mem, hs20_m6]) (by rw [hs27_mem, hs20_m7])
          (fun _ h => by omega)
          (fun j _ => by rw [hs27_mem, hs27_mem]; exact hs20_nodes j)) ?_
      intro parents s47 hs47
      rcases hs47 with ⟨hs47_pc, hs47_par, hs47_m1, hs47_m6, hs47_m7, hs47_reg, hs47_agree⟩
      -- [47] ADDI rT3, rT3, 1; [48] ADDI rA5, rA5, -1; [49] BNE rA5, rZero, -152
      rw [show 3 + 19 * k + 3 + 20 * (2 ^ k - 1) =
            (((3 + 19 * k + 20 * (2 ^ k - 1)) + 1) + 1) + 1 by omega,
          show 3 + 19 * k + 3 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ k - 1) =
            (((3 + 19 * k + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ k - 1)) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu hcode (k := 47) rfl hs47_pc (by omega) trivial (by decide) rfl ?_
      set s48 := execInstrBr s47 (.ADDI rT3 rT3 (imm12 1))
      have hs48_pc : s48.pc = BitVec.ofNat 64 (base + 4 * 48) := by
        simp only [s48, execInstrBr, hs47_pc, pc_setPC, bv64_add_4_mul base 47 (by omega)]
      refine RunsP.step_alu hcode (k := 48) rfl hs48_pc (by omega) trivial (by decide) rfl ?_
      set s49 := execInstrBr s48 (.ADDI rA5 rA5 (imm12 (-1)))
      have hs49_pc : s49.pc = BitVec.ofNat 64 (base + 4 * 49) := by
        simp only [s49, execInstrBr, hs48_pc, pc_setPC, bv64_add_4_mul base 48 (by omega)]
      have hs49_t3 : s49.getReg rT3 = BitVec.ofNat 64 (level + 1 + 1) := by
        simp only [s49, s48, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rA5 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          hs47_reg rT3 (by decide) (by decide) (by decide) (by decide),
          hs27_reg rT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs20_t3, sext12_nat 1 (by decide), bv64_add_ofNat (level + 1) 1 (by omega)]
      have hs49_a5 : s49.getReg rA5 = BitVec.ofNat 64 k := by
        have hold : s48.getReg rA5 = BitVec.ofNat 64 (k + 1) := by
          simp only [s48, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rA5 by decide),
            hs47_reg rA5 (by decide) (by decide) (by decide) (by decide),
            hs27_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a5]
        simp only [s49, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA5 ≠ .x0 by decide), hold]
        rw [bv64_add_sext12 (k + 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs49_reg : ∀ r, r ≠ rT3 → r ≠ rA5 → s49.getReg r = s47.getReg r := fun r ht3' ha5' => by
        simp only [s49, s48, execInstrBr, MachineState.getReg_setPC, reg_ne_get ha5'.symm, reg_ne_get ht3'.symm]
      have hs49_mem : ∀ a, s49.getMem a = s47.getMem a := fun a => by
        simp only [s49, s48, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      -- [49] BNE rA5, rZero, -152
      refine RunsP.step_alu hcode (k := 49) rfl hs49_pc (by omega) (by trivial) (by decide) rfl ?_
      set s50 := execInstrBr s49 (.BNE rA5 rZero (imm13 (-152)))
      cases k with
      | zero =>
        -- Branch NOT taken -> [50] LD s0, s1, 0; [51] LD s1, s1, 8; [52] JALR return!
        have hbne : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        have hs50_pc : s50.pc = BitVec.ofNat 64 (base + 4 * 50) := by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs49_pc, bv64_add_4_mul base 49 (by omega)]
        have hs50_reg : ∀ r, s50.getReg r = s49.getReg r := fun r => by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getReg_setPC]
        have hs50_mem : ∀ a, s50.getMem a = s47.getMem a := fun a => by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, Bool.false_eq_true, ↓reduceIte,
            MachineState.getMem_setPC, hs49_mem]
        have hs50_s1 : s50.getReg rS1 = BitVec.ofNat 64 MERKLE_BUF_BASE := by
          rw [hs50_reg, hs49_reg rS1 (by decide) (by decide),
            hs47_reg rS1 (by decide) (by decide) (by decide) (by decide),
            hs27_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_s1]
        have hmb_bd : MERKLE_BUF_BASE + 8 ≤ MEMORY_BYTES ∧ MERKLE_BUF_BASE + 8 + 8 ≤ MEMORY_BYTES := by
          dsimp [MERKLE_BUF_BASE, MEMORY_BYTES]; omega
        -- [50] LD rS0, rS1, 0
        refine RunsP.step_ld hcode (k := 50) rfl hs50_pc (by omega)
          (by rw [hs50_s1, sext12_nat 0 (by decide),
                bv64_add_ofNat MERKLE_BUF_BASE 0 (by decide), Nat.add_zero])
          (by decide) hmb_bd.1 ?_
        set s51 := (s50.setReg rS0 (s50.getMem (BitVec.ofNat 64 MERKLE_BUF_BASE))).setPC (s50.pc + 4)
        have hs51_pc : s51.pc = BitVec.ofNat 64 (base + 4 * 51) := by
          simp only [s51, hs50_pc, pc_setPC, bv64_add_4_mul base 50 (by omega)]
        -- [51] LD rS1, rS1, 8
        refine RunsP.step_ld hcode (k := 51) rfl hs51_pc (by omega)
          (by simp only [s51, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rS1 by decide),
                hs50_s1, sext12_nat 8 (by decide), bv64_add_ofNat MERKLE_BUF_BASE 8 (by decide)])
          (by decide) hmb_bd.2 ?_
        set s52 := (s51.setReg rS1 (s51.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8)))).setPC (s51.pc + 4)
        have hs52_pc : s52.pc = BitVec.ofNat 64 (base + 4 * 52) := by
          simp only [s52, hs51_pc, pc_setPC, bv64_add_4_mul base 51 (by omega)]
        -- [52] JALR rZero, rRa, 0
        refine RunsP.step_alu hcode (k := 52) rfl hs52_pc (by omega) trivial (by decide) rfl ?_
        simp only [merkleReduce, pure_bind]
        refine RunsP.ret ?_
        have hp0 := hs47_par ⟨0, by decide⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [execInstrBr, pc_setPC, s52, s51, MachineState.getReg_setPC,
            reg_ne_get (show rS1 ≠ rRa by decide), reg_ne_get (show rS0 ≠ rRa by decide),
            hs50_reg, hs49_reg rRa (by decide) (by decide),
            hs47_reg rRa (by decide) (by decide) (by decide) (by decide),
            hs27_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs20_ra, sext12_nat 0 (by decide), bv64_add_ofNat retPC 0 (by omega), Nat.add_zero,
            bv64_and_not1 retPC hret_al hret_bd]
        · simp only [execInstrBr, setReg_x0, s52, s51, MachineState.getReg_setPC,
            reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide),
            hs50_mem]; simpa using hp0.1
        · simp only [execInstrBr, setReg_x0, s52, s51, MachineState.getReg_setPC,
            reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC,
            MachineState.getMem_setReg, hs50_mem]; simpa using hp0.2
        · simp only [execInstrBr, setReg_x0, s52, s51, MachineState.getReg_setPC,
            reg_ne_get (show rS1 ≠ rS2 by decide), reg_ne_get (show rS0 ≠ rS2 by decide),
            hs50_reg, hs49_reg rS2 (by decide) (by decide),
            hs47_reg rS2 (by decide) (by decide) (by decide) (by decide),
            hs27_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs20_s2, nextPtr]
        · intro hne0 i
          have hi0 : i.val = 0 := by have := i.isLt; omega
          simp only [hi0, ↓reduceDIte, Nat.mul_zero, Nat.add_zero, execInstrBr, s52, s51,
            MachineState.getMem_setPC, MachineState.getMem_setReg, hs50_mem]
          rcases hptr_out with rfl | hpo
          · exact absurd rfl hne0
          · have h0 := hpo 0 (by decide)
            have hlt0 : authPtr + 8 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at h0; omega
            rw [hs47_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.1),
                hs47_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.2.1),
                hs27_mem, hs27_mem]
            exact hs20_sib hne0
        · intro r _ ht1' ht2' ht3' ht4' ht5' ht6' _ _ _ ha5' ha6' hs0' hs1' hs2'
          simp only [execInstrBr, setReg_x0, s52, s51, MachineState.getReg_setPC,
            reg_ne_get hs1'.symm, reg_ne_get hs0'.symm, hs50_reg, hs49_reg r ht3' ha5',
            hs47_reg r ht1' ht2' ht5' ht6', hs27_reg r hs0' ha6' ht4' ht5' ht1' ht2',
            hs20_reg r ht1' ht4' ht5' hs2']
        · intro a ha
          simp only [execInstrBr, s52, s51, MachineState.getMem_setPC, MachineState.getMem_setReg, hs50_mem]
          rw [hs47_agree a ha.1, hs27_mem, hs20_agree a ⟨ha.1, by
            rcases ha.2 with rfl | ho; · left; rfl
            · right; simpa using ho⟩]
      | succ k' =>
        -- Branch TAKEN -> [11] (`mr_outer`) -> apply IH!
        have hbne : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
          rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_iff (k' + 1) 0 (by omega) (by decide)]
          simp
        have hs50_pc : s50.pc = BitVec.ofNat 64 (base + 4 * 11) := by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, ↓reduceIte, pc_setPC, hs49_pc]
          rw [bv64_add_sext13 (base + 4 * 49) (-152) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have hs50_reg : ∀ r, s50.getReg r = s49.getReg r := fun r => by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs50_mem : ∀ a, s50.getMem a = s47.getMem a := fun a => by
          simp only [s50, execInstrBr, hs49_a5, getReg_x0, hbne, ↓reduceIte,
            MachineState.getMem_setPC, hs49_mem]
        have hnp_al : nextPtr % 8 = 0 := by dsimp [nextPtr]; split_ifs <;> omega
        have hnp_out : nextPtr = 0 ∨ (∀ j < k' + 1,
            OutsideScratchMerkle (nextPtr + 16 * j) ∧ OutsideScratchMerkle (nextPtr + 16 * j + 8) ∧
            nextPtr + 16 * (k' + 1) ≤ MEMORY_BYTES) := by
          rcases hptr_out with rfl | hpo
          · left; simp [nextPtr]
          · by_cases ha0' : authPtr = 0
            · left; simp [nextPtr, ha0']
            · right; intro j hj
              have h1 := hpo (j + 1) (by omega)
              dsimp [nextPtr]; rw [if_neg ha0']
              have heq1 : authPtr + 16 + 16 * j = authPtr + 16 * (j + 1) := by omega
              rw [heq1]
              exact ⟨h1.1, h1.2.1, by omega⟩
        have hrec := ih (Nat.succ_pos k') (by omega) (level + 1) (by omega) parents (target >>> 1)
          (by rw [Nat.shiftRight_eq_div_pow]; omega) nextPtr hnp_al hnp_out s50 hs50_pc
          (by rw [hs50_reg, hs49_reg rGp (by decide) (by decide),
                hs47_reg rGp (by decide) (by decide) (by decide) (by decide),
                hs27_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_gp])
          (by rw [hs50_reg, hs49_reg rRa (by decide) (by decide),
                hs47_reg rRa (by decide) (by decide) (by decide) (by decide),
                hs27_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_ra])
          (by rw [hs50_reg, hs49_reg rT0 (by decide) (by decide),
                hs47_reg rT0 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rT0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_t0])
          (by rw [hs50_reg, hs49_reg rA0 (by decide) (by decide),
                hs47_reg rA0 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rA0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a0])
          (by rw [hs50_reg, hs49_reg rA1 (by decide) (by decide),
                hs47_reg rA1 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a1])
          (by rw [hs50_reg, hs49_reg rA2 (by decide) (by decide),
                hs47_reg rA2 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rA2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a2])
          (by rw [hs50_reg, hs49_reg rA3 (by decide) (by decide),
                hs47_reg rA3 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a3])
          (by rw [hs50_reg, hs49_a5])
          (by rw [hs50_reg, hs49_reg rA6 (by decide) (by decide),
                hs47_reg rA6 (by decide) (by decide) (by decide) (by decide), hs27_a6])
          (by rw [hs50_reg, hs49_reg rA7 (by decide) (by decide),
                hs47_reg rA7 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rA7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_a7])
          (by rw [hs50_reg, hs49_t3])
          (by rw [hs50_reg, hs49_reg rS0 (by decide) (by decide),
                hs47_reg rS0 (by decide) (by decide) (by decide) (by decide), hs27_s0])
          (by rw [hs50_reg, hs49_reg rS1 (by decide) (by decide),
                hs47_reg rS1 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_s1])
          (by rw [hs50_reg, hs49_reg rS2 (by decide) (by decide),
                hs47_reg rS2 (by decide) (by decide) (by decide) (by decide),
                hs27_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs20_s2])
          (by rw [hs50_mem, hs47_m1])
          (by rw [hs50_mem, hs47_m6])
          (by rw [hs50_mem, hs47_m7])
          (fun i => by rw [hs50_mem, hs50_mem]; exact hs47_par i)
        have hmap := hrec.map (fun sub => (sub.1, fun i : Fin (k' + 2) =>
          if hi0 : i.val = 0 then sib else sub.2 ⟨i.val - 1, by omega⟩))
        rw [map_eq_bind_pure_comp] at hmap
        refine hmap.conseq_post fun res s' hres => ?_
        rcases hres with ⟨sub, rfl, hpc', hs0', hs1', hs2', hauth', hregs', hmem'⟩
        refine ⟨hpc', hs0', hs1', ?_, ?_, ?_, ?_⟩
        · rw [hs2']; apply congrArg (BitVec.ofNat 64)
          by_cases ha0' : authPtr = 0
          · simp [nextPtr, ha0']
          · simp only [nextPtr, if_neg ha0', if_neg (show authPtr + 16 ≠ 0 by omega)]; omega
        · intro hne0 i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte, Nat.mul_zero, Nat.add_zero]
            rcases hptr_out with rfl | hpo
            · exact absurd rfl hne0
            · have h0 := hpo 0 (by omega)
              have hlt0 : authPtr + 8 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at h0; omega
              have hnp_ne : nextPtr ≠ 0 := by dsimp [nextPtr]; rw [if_neg hne0]; omega
              have hout_np0 : Outside nextPtr (nextPtr + 16 * (k' + 1)) authPtr := by
                dsimp [Outside, nextPtr]; rw [if_neg hne0]; omega
              have hout_np1 : Outside nextPtr (nextPtr + 16 * (k' + 1)) (authPtr + 8) := by
                dsimp [Outside, nextPtr]; rw [if_neg hne0]; omega
              rw [hmem' _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.1,
                    Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_np0)⟩,
                  hmem' _ ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.2.1,
                    Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout_np1)⟩,
                  hs50_mem, hs50_mem,
                  hs47_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.1),
                  hs47_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simpa using h0.2.1),
                  hs27_mem, hs27_mem]
              exact hs20_sib hne0
          · simp only [hi0, ↓reduceDIte]
            have hnp_ne : nextPtr ≠ 0 := by dsimp [nextPtr]; rw [if_neg hne0]; omega
            have hsub_i := hauth' hnp_ne ⟨i.val - 1, by omega⟩
            dsimp [nextPtr] at hsub_i; rw [if_neg hne0] at hsub_i
            simpa [show authPtr + 16 + 16 * (i.val - 1) = authPtr + 16 * i.val by omega] using hsub_i
        · intro r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2''
          rw [hregs' r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2'',
            hs50_reg, hs49_reg r ht3' ha5', hs47_reg r ht1' ht2' ht5' ht6',
            hs27_reg r hs0'' ha6' ht4' ht5' ht1' ht2', hs20_reg r ht1' ht4' ht5' hs2'']
        · intro a ha
          have ha_np : OutsideScratchMerkle a.toNat ∧
              (nextPtr = 0 ∨ Outside nextPtr (nextPtr + 16 * (k' + 1)) a.toNat) := by
            refine ⟨ha.1, ?_⟩
            rcases ha.2 with rfl | ho
            · left; simp [nextPtr]
            · by_cases ha0' : authPtr = 0
              · left; simp [nextPtr, ha0']
              · right; dsimp [Outside, nextPtr] at ho ⊢; rw [if_neg ha0']; omega
          have ha_0 : OutsideScratchMerkle a.toNat ∧
              (authPtr = 0 ∨ Outside authPtr (authPtr + 16) a.toNat) := by
            refine ⟨ha.1, ?_⟩
            rcases ha.2 with rfl | ho
            · left; rfl
            · right; dsimp [Outside] at ho ⊢; omega
          rw [hmem' a ha_np, hs50_mem, hs47_agree a ha.1, hs27_mem, hs20_agree a ha_0]
    -- Now handle [11] (`BEQ rS2, rZero, 36`): either skip [12..19] (1 step ≤ 9) or copy sib (9 steps)!
    by_cases ha0' : authPtr = 0
    · -- Branch TAKEN -> [20] in 1 step (weaken from 1 to 9!)
      refine RunsP.conseq (s1 := (3 + 19 * k + 10 + 20 * (2 ^ (k + 1) - 1)) + 1)
        (c1 := (3 + 19 * k + 10 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (k + 1) - 1)) + 1)
        ?_ (fun _ _ h => h) (by omega) (by omega)
      refine RunsP.step_alu hcode (k := 11) rfl hpc (by omega) (by trivial) (by decide) rfl ?_
      set s20 := execInstrBr s (.BEQ rS2 rZero (imm13 36))
      have heq0 : (BitVec.ofNat 64 authPtr == 0#64) = true := by rw [ha0']; decide
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, hs2, getReg_x0, heq0, ↓reduceIte, pc_setPC, hpc]
        rw [bv64_add_sext13 (base + 4 * 11) 36 (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs20_reg : ∀ r, s20.getReg r = s.getReg r := fun r => by
        simp only [s20, execInstrBr, hs2, getReg_x0, heq0, ↓reduceIte, MachineState.getReg_setPC]
      have hs20_mem : ∀ a, s20.getMem a = s.getMem a := fun a => by
        simp only [s20, execInstrBr, hs2, getReg_x0, heq0, ↓reduceIte, MachineState.getMem_setPC]
      exact hfrom20 s20 hs20_pc (by rw [hs20_reg, hgp]) (by rw [hs20_reg, hra])
        (by rw [hs20_reg, ht0]) (by rw [hs20_reg, ha0]) (by rw [hs20_reg, ha1])
        (by rw [hs20_reg, ha2]) (by rw [hs20_reg, ha3]) (by rw [hs20_reg, ha5])
        (by rw [hs20_reg, ha6]) (by rw [hs20_reg, ha7]) (by rw [hs20_reg, ht3])
        (by rw [hs20_reg, hs0]) (by rw [hs20_reg, hs1])
        (by rw [hs20_reg, hs2]; simp [nextPtr, ha0'])
        (fun r _ _ _ _ => hs20_reg r) (by rw [hs20_mem, hm1]) (by rw [hs20_mem, hm6])
        (by rw [hs20_mem, hm7]) (fun i => by rw [hs20_mem, hs20_mem]; exact hnodes i)
        (fun h => absurd ha0' h) (fun a _ => hs20_mem a)
    · -- Branch NOT taken -> [12..19] (9 steps total to [20])
      rcases hptr_out with hzero | hpo
      · exact absurd hzero ha0'
      have h0 := hpo 0 (by omega)
      have hptr_bd0 : authPtr + 8 ≤ MEMORY_BYTES ∧ authPtr + 8 + 8 ≤ MEMORY_BYTES ∧
          MERKLE_BUF_BASE + 16 * (target ^^^ 1) + 8 + 8 ≤ MEMORY_BYTES := by
        dsimp [MERKLE_BUF_BASE, MEMORY_BYTES] at h0 ⊢; omega
      have hptr_lt0 : authPtr + 16 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at h0; omega
      have heq0 : (BitVec.ofNat 64 authPtr == 0#64) = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
          bv64_beq_iff authPtr 0 (by omega) (by decide)]
        simp [ha0']
      rw [show 3 + 19 * (k + 1) + 20 * (2 ^ (k + 1) - 1) =
            ((((((((((3 + 19 * k + 10 + 20 * (2 ^ (k + 1) - 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega,
          show 3 + 19 * (k + 1) + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (k + 1) - 1) =
            ((((((((((3 + 19 * k + 10 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (k + 1) - 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega]
      -- [11] BEQ not taken -> [12]
      refine RunsP.step_alu hcode (k := 11) rfl hpc (by omega) (by trivial) (by decide) rfl ?_
      set s12 := execInstrBr s (.BEQ rS2 rZero (imm13 36))
      have hs12_pc : s12.pc = BitVec.ofNat 64 (base + 4 * 12) := by
        simp only [s12, execInstrBr, hs2, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hpc, bv64_add_4_mul base 11 (by omega)]
      have hs12_reg : ∀ r, s12.getReg r = s.getReg r := fun r => by
        simp only [s12, execInstrBr, hs2, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs12_mem : ∀ a, s12.getMem a = s.getMem a := fun a => by
        simp only [s12, execInstrBr, hs2, getReg_x0, heq0, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      -- [12] XORI rT1, rA6, 1; [13] SLLI rT1, rT1, 4; [14] ADD rT1, rS1, rT1
      refine RunsP.step_alu hcode (k := 12) rfl hs12_pc (by omega) trivial (by decide) rfl ?_
      set s13 := execInstrBr s12 (.XORI rT1 rA6 (imm12 1))
      have hs13_pc : s13.pc = BitVec.ofNat 64 (base + 4 * 13) := by
        simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul base 12 (by omega)]
      refine RunsP.step_alu hcode (k := 13) rfl hs13_pc (by omega) (by trivial) (by decide) rfl ?_
      set s14 := execInstrBr s13 (.SLLI rT1 rT1 4#6)
      have hs14_pc : s14.pc = BitVec.ofNat 64 (base + 4 * 14) := by
        simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul base 13 (by omega)]
      refine RunsP.step_alu hcode (k := 14) rfl hs14_pc (by omega) trivial (by decide) rfl ?_
      set s15 := execInstrBr s14 (.ADD rT1 rS1 rT1)
      have hs15_pc : s15.pc = BitVec.ofNat 64 (base + 4 * 15) := by
        simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul base 14 (by omega)]
      have hs15_t1 : s15.getReg rT1 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * (target ^^^ 1)) := by
        simp only [s15, s14, s13, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS1 by decide),
          hs12_reg, hs1, ha6, sext12_nat 1 (by decide), bv64_xor_1 target (by omega),
          show (4#6 : BitVec 6).toNat = 4 by decide,
          bv64_shl_ofNat (target ^^^ 1) 4 (by omega),
          bv64_add_ofNat MERKLE_BUF_BASE ((target ^^^ 1) * 2 ^ 4) (by dsimp [MERKLE_BUF_BASE]; omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs15_reg : ∀ r, r ≠ rT1 → s15.getReg r = s.getReg r := fun r hr' => by
        simp only [s15, s14, s13, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr'.symm, hs12_reg]
      have hs15_mem : ∀ a, s15.getMem a = s.getMem a := fun a => by
        simp only [s15, s14, s13, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs12_mem]
      -- [15] LD rT4, rT1, 0; [16] LD rT5, rT1, 8
      refine RunsP.step_ld hcode (k := 15) (addr := MERKLE_BUF_BASE + 16 * (target ^^^ 1)) rfl hs15_pc (by omega)
        (by rw [hs15_t1, sext12_nat 0 (by decide),
              bv64_add_ofNat (MERKLE_BUF_BASE + 16 * (target ^^^ 1)) 0 (by dsimp [MERKLE_BUF_BASE]; omega),
              Nat.add_zero])
        (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
      set s16 := (s15.setReg rT4 (s15.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * (target ^^^ 1))))).setPC (s15.pc + 4)
      have hs16_pc : s16.pc = BitVec.ofNat 64 (base + 4 * 16) := by
        simp only [s16, hs15_pc, pc_setPC, bv64_add_4_mul base 15 (by omega)]
      refine RunsP.step_ld hcode (k := 16) (addr := MERKLE_BUF_BASE + 16 * (target ^^^ 1) + 8) rfl hs16_pc (by omega)
        (by simp only [s16, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rT1 by decide),
              hs15_t1, sext12_nat 8 (by decide),
              bv64_add_ofNat (MERKLE_BUF_BASE + 16 * (target ^^^ 1)) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
        (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) ?_
      set s17 := (s16.setReg rT5 (s16.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * (target ^^^ 1) + 8)))).setPC (s16.pc + 4)
      have hs17_pc : s17.pc = BitVec.ofNat 64 (base + 4 * 17) := by
        simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul base 16 (by omega)]
      -- [17] SD rS2, rT4, 0; [18] SD rS2, rT5, 8; [19] ADDI rS2, rS2, 16
      refine RunsP.step_sd hcode (k := 17) (addr := authPtr) rfl hs17_pc (by omega)
        (by simp only [s17, s16, MachineState.getReg_setPC, reg_ne_get (show rT5 ≠ rS2 by decide),
              reg_ne_get (show rT4 ≠ rS2 by decide), hs15_reg rS2 (by decide), hs2,
              sext12_nat 0 (by decide), bv64_add_ofNat authPtr 0 (by omega), Nat.add_zero])
        hptr_al hptr_bd0.1 ?_
      set s18 := (s17.setMem (BitVec.ofNat 64 authPtr) (s17.getReg rT4)).setPC (s17.pc + 4)
      have hs18_pc : s18.pc = BitVec.ofNat 64 (base + 4 * 18) := by
        simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul base 17 (by omega)]
      refine RunsP.step_sd hcode (k := 18) (addr := authPtr + 8) rfl hs18_pc (by omega)
        (by simp only [s18, s17, s16, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rT5 ≠ rS2 by decide), reg_ne_get (show rT4 ≠ rS2 by decide),
              hs15_reg rS2 (by decide), hs2, sext12_nat 8 (by decide),
              bv64_add_ofNat authPtr 8 (by omega)])
        (by omega) hptr_bd0.2.1 ?_
      set s19 := (s18.setMem (BitVec.ofNat 64 (authPtr + 8)) (s18.getReg rT5)).setPC (s18.pc + 4)
      have hs19_pc : s19.pc = BitVec.ofNat 64 (base + 4 * 19) := by
        simp only [s19, hs18_pc, pc_setPC, bv64_add_4_mul base 18 (by omega)]
      refine RunsP.step_alu hcode (k := 19) rfl hs19_pc (by omega) trivial (by decide) rfl ?_
      set s20 := execInstrBr s19 (.ADDI rS2 rS2 (imm12 16))
      have hs20_pc : s20.pc = BitVec.ofNat 64 (base + 4 * 20) := by
        simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul base 19 (by omega)]
      have hs20_reg : ∀ r, r ≠ rT1 → r ≠ rT4 → r ≠ rT5 → r ≠ rS2 → s20.getReg r = s.getReg r := by
        intro r ht1' ht4' ht5' hs2'
        simp only [s20, s19, s18, s17, s16, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get hs2'.symm, reg_ne_get ht5'.symm, reg_ne_get ht4'.symm, hs15_reg r ht1']
      have hs20_s2 : s20.getReg rS2 = BitVec.ofNat 64 nextPtr := by
        simp only [s20, s19, s18, s17, s16, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_eq_get (show rS2 ≠ .x0 by decide), reg_ne_get (show rT5 ≠ rS2 by decide),
          reg_ne_get (show rT4 ≠ rS2 by decide), hs15_reg rS2 (by decide), hs2,
          sext12_nat 16 (by decide), bv64_add_ofNat authPtr 16 (by omega)]
        simp [nextPtr, ha0']
      have hs20_mem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 authPtr → a ≠ BitVec.ofNat 64 (authPtr + 8) →
          s20.getMem a = s.getMem a := fun a hne0 hne1 => by
        simp only [s20, s19, s18, s17, s16, execInstrBr, MachineState.getMem_setPC,
          MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1,
          MachineState.getMem_setMem_ne hne0, hs15_mem]
      have h0' := h0
      simp only [Nat.mul_zero, Nat.add_zero] at h0'
      have hne_addr : ∀ m : Nat, m < 2 ^ 64 → ¬ OutsideScratchMerkle m →
          BitVec.ofNat 64 m ≠ BitVec.ofNat 64 authPtr ∧
          BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (authPtr + 8) := by
        intro m hmlt hnot
        exact ⟨bv64_ne_ofNat (fun he => hnot (he ▸ h0'.1)) hmlt (by omega),
               bv64_ne_ofNat (fun he => hnot (he ▸ h0'.2.1)) hmlt (by omega)⟩
      refine hfrom20 s20 hs20_pc
        (by rw [hs20_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
        (by rw [hs20_reg rRa (by decide) (by decide) (by decide) (by decide), hra])
        (by rw [hs20_reg rT0 (by decide) (by decide) (by decide) (by decide), ht0])
        (by rw [hs20_reg rA0 (by decide) (by decide) (by decide) (by decide), ha0])
        (by rw [hs20_reg rA1 (by decide) (by decide) (by decide) (by decide), ha1])
        (by rw [hs20_reg rA2 (by decide) (by decide) (by decide) (by decide), ha2])
        (by rw [hs20_reg rA3 (by decide) (by decide) (by decide) (by decide), ha3])
        (by rw [hs20_reg rA5 (by decide) (by decide) (by decide) (by decide), ha5])
        (by rw [hs20_reg rA6 (by decide) (by decide) (by decide) (by decide), ha6])
        (by rw [hs20_reg rA7 (by decide) (by decide) (by decide) (by decide), ha7])
        (by rw [hs20_reg rT3 (by decide) (by decide) (by decide) (by decide), ht3])
        (by rw [hs20_reg rS0 (by decide) (by decide) (by decide) (by decide), hs0])
        (by rw [hs20_reg rS1 (by decide) (by decide) (by decide) (by decide), hs1])
        hs20_s2 hs20_reg
        (by have h := hne_addr 0x2008 (by decide) (by unfold OutsideScratchMerkle OutsideScratch Outside QBUF1_BASE MERKLE_BUF_BASE; omega);
            rw [hs20_mem_ne _ h.1 h.2, hm1])
        (by have h := hne_addr 0x2030 (by decide) (by unfold OutsideScratchMerkle OutsideScratch Outside QBUF1_BASE MERKLE_BUF_BASE; omega);
            rw [hs20_mem_ne _ h.1 h.2, hm6])
        (by have h := hne_addr 0x2038 (by decide) (by unfold OutsideScratchMerkle OutsideScratch Outside QBUF1_BASE MERKLE_BUF_BASE; omega);
            rw [hs20_mem_ne _ h.1 h.2, hm7])
        (fun i => by
          have hi_lt : MERKLE_BUF_BASE + 16 * i.val + 8 < 0x30000 := by
            have := i.isLt; dsimp [MERKLE_BUF_BASE]; omega
          have h_a := hne_addr (MERKLE_BUF_BASE + 16 * i.val) (by omega)
            (by intro h; have := h.2; dsimp [Outside, MERKLE_BUF_BASE] at this; omega)
          have h_b := hne_addr (MERKLE_BUF_BASE + 16 * i.val + 8) (by omega)
            (by intro h; have := h.2; dsimp [Outside, MERKLE_BUF_BASE] at this; omega)
          rw [hs20_mem_ne _ h_a.1 h_a.2, hs20_mem_ne _ h_b.1 h_b.2]; exact hnodes i)
        (fun _ => by
          have hnd := hnodes ⟨target ^^^ 1, hxor_lt⟩
          rw [hsib_eq]
          constructor
          · have hne_ap : BitVec.ofNat 64 authPtr ≠ BitVec.ofNat 64 (authPtr + 8) :=
              bv64_ne_ofNat (by omega) (by omega) (by omega)
            simp only [s20, s19, s18, s17, s16, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne hne_ap,
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
              reg_ne_get (show rT5 ≠ rT4 by decide), reg_eq_get (show rT4 ≠ .x0 by decide),
              hs15_mem]; exact hnd.1
          · simp only [s20, s19, s18, s17, s16, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
              getReg_setMem, reg_eq_get (show rT5 ≠ .x0 by decide), hs15_mem]; exact hnd.2)
        (fun a ha => by
          rcases ha.2 with hzero | ho
          · exact absurd hzero ha0'
          · apply hs20_mem_ne
            · intro heq; have hnat := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
              dsimp [Outside] at ho; omega
            · intro heq; have hnat := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
              dsimp [Outside] at ho; omega)

/-- Full specification of `subMerkleReduce` for `1 ≤ H ≤ 13`. -/
theorem subMerkleReduce_runs {img : Image}
    {base retPC tree H target hShift authPtr : Nat} {baseHdr : Word}
    {nodes : Fin (2 ^ H) → Node} {pairQuery : Nat → Nat → Node → Node → Query} {s : MachineState}
    (hcode : CodeAt img base subMerkleReduce) (hbase : base + 212 < 2 ^ 64)
    (hH : 0 < H) (hH13 : H ≤ 13) (htree : tree < 2 ^ 64) (htarget : target < 2 ^ H)
    (hhsh : hShift < 64) (hret_al : retPC % 2 = 0) (hret_bd : retPC < 2 ^ 64)
    (hptr_al : authPtr % 8 = 0)
    (hptr_out : authPtr = 0 ∨ (∀ k < H,
      OutsideScratchMerkle (authPtr + 16 * k) ∧ OutsideScratchMerkle (authPtr + 16 * k + 8) ∧
      authPtr + 16 * H ≤ MEMORY_BYTES))
    (hpq : ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((baseHdr ||| (BitVec.ofNat 64 lvl <<< hShift)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      pairQuery lvl ix l r)
    (hpc : s.pc = BitVec.ofNat 64 base)
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hra : s.getReg rRa = BitVec.ofNat 64 retPC)
    (ha3 : s.getReg rA3 = baseHdr)
    (ha4 : s.getReg rA4 = BitVec.ofNat 64 tree)
    (ha5 : s.getReg rA5 = BitVec.ofNat 64 H)
    (ha6 : s.getReg rA6 = BitVec.ofNat 64 target)
    (ha7 : s.getReg rA7 = BitVec.ofNat 64 hShift)
    (hs2 : s.getReg rS2 = BitVec.ofNat 64 authPtr)
    (hnodes : ∀ i : Fin (2 ^ H),
      s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (nodes i) ∧
      s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (nodes i)) :
    RunsP img s (merkleReduce pairQuery H 0 nodes target)
      (fun res s' =>
        s'.pc = BitVec.ofNat 64 retPC ∧
        s'.getReg rS0 = nodeLo res.1 ∧
        s'.getReg rS1 = nodeHi res.1 ∧
        s'.getReg rS2 = BitVec.ofNat 64 (if authPtr = 0 then 0 else authPtr + 16 * H) ∧
        (authPtr ≠ 0 → ∀ i : Fin H,
          s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val)) = nodeLo (res.2 i) ∧
          s'.getMem (BitVec.ofNat 64 (authPtr + 16 * i.val + 8)) = nodeHi (res.2 i)) ∧
        (∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 → r ≠ rT6 →
              r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rA5 → r ≠ rA6 →
              r ≠ rS0 → r ≠ rS1 → r ≠ rS2 → s'.getReg r = s.getReg r) ∧
        MemAgree (fun a => OutsideScratchMerkle a ∧ (authPtr = 0 ∨ Outside authPtr (authPtr + 16 * H) a)) s s')
      (14 + 19 * H + 20 * (2 ^ H - 1))
      (14 + 19 * H + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ H - 1)) := by
  have hbd_m : 0x2008 + 8 ≤ MEMORY_BYTES ∧ 0x2030 + 8 ≤ MEMORY_BYTES ∧
      0x2038 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show 14 + 19 * H + 20 * (2 ^ H - 1) =
        (((((((((((3 + 19 * H + 20 * (2 ^ H - 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      show 14 + 19 * H + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ H - 1) =
        (((((((((((3 + 19 * H + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ H - 1)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
  -- [0..2] SD QBUF1[1], QBUF1[6], QBUF1[7]
  refine RunsP.step_sd hcode (k := 0) rfl (by simpa using hpc) (by omega)
    (by rw [hgp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
    (by decide) hbd_m.1 ?_
  set s1 := (s.setMem (BitVec.ofNat 64 0x2008) (s.getReg rA4)).setPC (s.pc + 4)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (base + 4 * 1) := by
    simp only [s1, hpc, pc_setPC, bv64_add_4 base (by omega)]
  refine RunsP.step_sd hcode (k := 1) rfl hs1_pc (by omega)
    (by simp only [s1, MachineState.getReg_setPC, getReg_setMem, hgp,
          sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
    (by decide) hbd_m.2.1 ?_
  set s2 := (s1.setMem (BitVec.ofNat 64 0x2030) (s1.getReg rZero)).setPC (s1.pc + 4)
  have hs2_pc : s2.pc = BitVec.ofNat 64 (base + 4 * 2) := by
    simp only [s2, hs1_pc, pc_setPC, bv64_add_4_mul base 1 (by omega)]
  refine RunsP.step_sd hcode (k := 2) rfl hs2_pc (by omega)
    (by simp only [s2, s1, MachineState.getReg_setPC, getReg_setMem, hgp,
          sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
    (by decide) hbd_m.2.2 ?_
  set s3 := (s2.setMem (BitVec.ofNat 64 0x2038) (s2.getReg rZero)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (base + 4 * 3) := by
    simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul base 2 (by omega)]
  -- [3..10] ADDI t0, a0, a1, a2, t1; SLL s0; ADDI t3; LUI s1, 16
  refine RunsP.step_alu hcode (k := 3) rfl hs3_pc (by omega) trivial (by decide) rfl ?_
  set s4 := execInstrBr s3 (.ADDI rT0 rZero (imm12 0))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (base + 4 * 4) := by
    simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul base 3 (by omega)]
  refine RunsP.step_alu hcode (k := 4) rfl hs4_pc (by omega) trivial (by decide) rfl ?_
  set s5 := execInstrBr s4 (.ADDI rA0 rGp (imm12 0))
  have hs5_pc : s5.pc = BitVec.ofNat 64 (base + 4 * 5) := by
    simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul base 4 (by omega)]
  refine RunsP.step_alu hcode (k := 5) rfl hs5_pc (by omega) trivial (by decide) rfl ?_
  set s6 := execInstrBr s5 (.ADDI rA1 rZero (imm12 64))
  have hs6_pc : s6.pc = BitVec.ofNat 64 (base + 4 * 6) := by
    simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul base 5 (by omega)]
  refine RunsP.step_alu hcode (k := 6) rfl hs6_pc (by omega) trivial (by decide) rfl ?_
  set s7 := execInstrBr s6 (.ADDI rA2 rGp (imm12 64))
  have hs7_pc : s7.pc = BitVec.ofNat 64 (base + 4 * 7) := by
    simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul base 6 (by omega)]
  refine RunsP.step_alu hcode (k := 7) rfl hs7_pc (by omega) trivial (by decide) rfl ?_
  set s8 := execInstrBr s7 (.ADDI rT1 rZero (imm12 1))
  have hs8_pc : s8.pc = BitVec.ofNat 64 (base + 4 * 8) := by
    simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul base 7 (by omega)]
  refine RunsP.step_alu hcode (k := 8) rfl hs8_pc (by omega) trivial (by decide) rfl ?_
  set s9 := execInstrBr s8 (.SLL rS0 rT1 rA5)
  have hs9_pc : s9.pc = BitVec.ofNat 64 (base + 4 * 9) := by
    simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul base 8 (by omega)]
  refine RunsP.step_alu hcode (k := 9) rfl hs9_pc (by omega) trivial (by decide) rfl ?_
  set s10 := execInstrBr s9 (.ADDI rT3 rZero (imm12 1))
  have hs10_pc : s10.pc = BitVec.ofNat 64 (base + 4 * 10) := by
    simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul base 9 (by omega)]
  refine RunsP.step_alu hcode (k := 10) rfl hs10_pc (by omega) trivial (by decide) rfl ?_
  set s11 := execInstrBr s10 (.LUI rS1 (imm20 16))
  have hs11_pc : s11.pc = BitVec.ofNat 64 (base + 4 * 11) := by
    simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul base 10 (by omega)]
  have hs3_reg : ∀ r, s3.getReg r = s.getReg r := fun r => by
    simp only [s3, s2, s1, MachineState.getReg_setPC, getReg_setMem]
  have hs11_reg : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT3 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
      r ≠ rS0 → r ≠ rS1 → s11.getReg r = s.getReg r := by
    intro r ht0 ht1 ht3 ha0 ha1 ha2 hs0' hs1'
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get hs1'.symm, reg_ne_get ht3.symm, reg_ne_get hs0'.symm, reg_ne_get ht1.symm,
      reg_ne_get ha2.symm, reg_ne_get ha1.symm, reg_ne_get ha0.symm, reg_ne_get ht0.symm, hs3_reg]
  have hs11_mem : ∀ a, s11.getMem a = s3.getMem a := fun a => by
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs11_agree : MemAgree OutsideScratch s s11 := by
    intro a ha
    rw [hs11_mem]
    have hne : ∀ m, ¬ OutsideScratch m → m < 2 ^ 64 → a ≠ BitVec.ofNat 64 m := by
      intro m hm hlt heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat; exact hm (hnat ▸ ha)
    simp only [s3, s2, s1, MachineState.getMem_setPC,
      MachineState.getMem_setMem_ne (hne 0x2038 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2008 (not_outsideScratch_of_range _ (by decide) (by decide)) (by decide))]
  have hs11_s0 : s11.getReg rS0 = BitVec.ofNat 64 (2 ^ H) := by
    have hHmod : (BitVec.ofNat 64 H).toNat % 64 = H := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2H_lt : 1 * 2 ^ H < 2 ^ 64 := by
      have : 2 ^ H ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hH13; omega
    simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rS1 ≠ rS0 by decide), reg_ne_get (show rT3 ≠ rS0 by decide),
      reg_eq_get (show rS0 ≠ .x0 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
      reg_ne_get (show rT1 ≠ rA5 by decide), reg_ne_get (show rA2 ≠ rA5 by decide),
      reg_ne_get (show rA1 ≠ rA5 by decide), reg_ne_get (show rA0 ≠ rA5 by decide),
      reg_ne_get (show rT0 ≠ rA5 by decide), hs3_reg, ha5, getReg_x0,
      bv64_zero_imm12 1 (by decide), hHmod, bv64_shl_ofNat 1 H h2H_lt, Nat.one_mul]
  have hs11_s1 : s11.getReg rS1 = BitVec.ofNat 64 MERKLE_BUF_BASE := by
    simp only [s11, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS1 ≠ .x0 by decide),
      imm20, lui_val 16 (by decide)]
  have houter := subMerkleReduce_outer hcode hbase htree hhsh hret_al hret_bd hpq
    H hH hH13 0 (by omega) nodes target htarget authPtr hptr_al hptr_out s11 hs11_pc
    (by rw [hs11_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
    (by rw [hs11_reg rRa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra])
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS1 ≠ rT0 by decide), reg_ne_get (show rT3 ≠ rT0 by decide),
          reg_ne_get (show rS0 ≠ rT0 by decide), reg_ne_get (show rT1 ≠ rT0 by decide),
          reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
          reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS1 ≠ rA0 by decide), reg_ne_get (show rT3 ≠ rA0 by decide),
          reg_ne_get (show rS0 ≠ rA0 by decide), reg_ne_get (show rT1 ≠ rA0 by decide),
          reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
          reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
          hs3_reg, hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS1 ≠ rA1 by decide), reg_ne_get (show rT3 ≠ rA1 by decide),
          reg_ne_get (show rS0 ≠ rA1 by decide), reg_ne_get (show rT1 ≠ rA1 by decide),
          reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 64 (by decide)])
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS1 ≠ rA2 by decide), reg_ne_get (show rT3 ≠ rA2 by decide),
          reg_ne_get (show rS0 ≠ rA2 by decide), reg_ne_get (show rT1 ≠ rA2 by decide),
          reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
          reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
          hs3_reg, hgp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
    (by rw [hs11_reg rA3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
    (by rw [hs11_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha5])
    (by rw [hs11_reg rA6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha6])
    (by rw [hs11_reg rA7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ha7])
    (by simp only [s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS1 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 1 (by decide)])
    hs11_s0 hs11_s1
    (by rw [hs11_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2])
    (by rw [hs11_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, ha4])
    (by rw [hs11_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_eq, getReg_x0])
    (by rw [hs11_mem]; simp only [s3, s2, s1, MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, getReg_x0])
    (fun i => by
      have hi_lt : MERKLE_BUF_BASE + 16 * i.val + 8 < 2 ^ 64 := by
        have := i.isLt; have : 2 ^ H ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hH13
        dsimp [MERKLE_BUF_BASE]; omega
      rw [hs11_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE]; omega),
          hs11_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp [OutsideScratch, Outside, MERKLE_BUF_BASE]; omega)]
      exact hnodes i)
  refine houter.conseq_post fun res s' hs' => ?_
  rcases hs' with ⟨hpc', hs0', hs1', hs2', hauth', hregs', hmem'⟩
  refine ⟨hpc', hs0', hs1', hs2', hauth', ?_, fun a ha => by rw [hmem' a ha, hs11_agree a ha.1.1]⟩
  intro r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2''
  rw [hregs' r ht0' ht1' ht2' ht3' ht4' ht5' ht6' ha0' ha1' ha2' ha5' ha6' hs0'' hs1'' hs2'',
    hs11_reg r ht0' ht1' ht3' ha0' ha1' ha2' hs0'' hs1'']

end ShrincsGolfCandidate.RiscvSubs1
