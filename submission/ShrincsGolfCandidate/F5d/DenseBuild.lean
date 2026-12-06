import ShrincsGolfCandidate.F5d.DenseEvalProof

/-!
# F5d · the sign image's table builder `dense_build`

The sign image no longer carries the dense tables as data (227,936 bytes in submission 896d32f2): it carries only
the 1200 legacy bytes, and its entry shim tail-jumps to `dense_build` (`SG_CODE_dense_build`, 98 words at
`SG_PC_dense_build`), which writes every table entry at its address of the generated layout and then jumps to
`gc_tb` (where the entry shim used to jump). The verify image is unchanged (it still loads the tables as data).

Per layer the routine `dense_layer` (word 41) takes `a0 = countBase`, `a1 = w`, `a2 = b`, `a3 = U`, `a4 = a`,
`a5 = s`, `a6 = u₀`, `a7 = u₁` and

* writes row 0 of the count table (`cnt w 0 j = [j = 0]`, loop `L0`, words 45 to 49);
* writes rows `1 .. b` by the recursion `cnt w i j = Σ_{d < min w (j + 1)} cnt w (i - 1) (j - d)`
  (`cnt_succ`; column loop `LC` words 52 to 67, inner sum `LI` words 59 to 63, row loop `LR`);
* writes the split prefixes `H u = Σ_{u' ≤ u} cnt w a u' · cnt w b (s - u')` for `u = u₀ .. u₁` as 128-bit
  values (`mul`/`mulhu` and a carry; loop `LS`, words 82 to 96), from `H (u₀ - 1) = 0` (`split_psum_lo`);
* returns through `ra`.

The result is `DenseAt` (module `F5d.DenseAt`) in the state that reaches `gc_tb`, with every memory word outside
`[DENSE_LO, DENSE_HI)` and `sp` unchanged (`dense_build_spec`). Proofs follow the block/loop style of
`F5d.DenseEvalProof` (whose generic helpers are reused).
-/

namespace ShrincsGolfCandidate.F5d.DenseBuild

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5d
open ShrincsGolfCandidate.F5d.DenseEval

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-! ### Blocks -/

def dbBlk (i n : Nat) : List (BitVec 32) := (SG_CODE_dense_build.drop i).take n

theorem dbCode {image : Image} {D : Word} (hcode : CodeAt image D SG_CODE_dense_build) (i n : Nat)
    (h : i + n ≤ 98) : CodeAt image (D + BitVec.ofNat 64 (4 * i)) (dbBlk i n) :=
  CodeAt.sub hcode i n (by simpa [show SG_CODE_dense_build.length = 98 from rfl] using h)

shrincs_block dbSymP0 := symRun {} (dbBlk 0 9) 0x1000#64 11
shrincs_block dbSymP1 := symRun {} (dbBlk 10 9) 0x1000#64 11
shrincs_block dbSymP2 := symRun {} (dbBlk 20 9) 0x1000#64 11
shrincs_block dbSymP3 := symRun {} (dbBlk 30 9) 0x1000#64 11
shrincs_block dbSymPre := symRun {} (dbBlk 41 4) 0x1000#64 6
shrincs_block dbSymL0 := symRun {} (dbBlk 45 5) 0x1000#64 7
shrincs_block dbSymI := symRun {} (dbBlk 50 1) 0x1000#64 3
shrincs_block dbSymR := symRun {} (dbBlk 51 1) 0x1000#64 3
shrincs_block dbSymC := symRun {} (dbBlk 52 7) 0x1000#64 9
shrincs_block dbSymLI := symRun {} (dbBlk 59 5) 0x1000#64 7
shrincs_block dbSymCT := symRun {} (dbBlk 64 4) 0x1000#64 6
shrincs_block dbSymRT := symRun {} (dbBlk 68 2) 0x1000#64 4
shrincs_block dbSymSS := symRun {} (dbBlk 70 12) 0x1000#64 14
shrincs_block dbSymLS := symRun {} (dbBlk 82 15) 0x1000#64 17

theorem dbIndepP0 : allPcIndep (dbBlk 0 9) = true := by decide
theorem dbIndepP1 : allPcIndep (dbBlk 10 9) = true := by decide
theorem dbIndepP2 : allPcIndep (dbBlk 20 9) = true := by decide
theorem dbIndepP3 : allPcIndep (dbBlk 30 9) = true := by decide
theorem dbIndepPre : allPcIndep (dbBlk 41 4) = true := by decide
theorem dbIndepL0 : allPcIndep (dbBlk 45 5) = true := by decide
theorem dbIndepI : allPcIndep (dbBlk 50 1) = true := by decide
theorem dbIndepR : allPcIndep (dbBlk 51 1) = true := by decide
theorem dbIndepC : allPcIndep (dbBlk 52 7) = true := by decide
theorem dbIndepLI : allPcIndep (dbBlk 59 5) = true := by decide
theorem dbIndepCT : allPcIndep (dbBlk 64 4) = true := by decide
theorem dbIndepRT : allPcIndep (dbBlk 68 2) = true := by decide
theorem dbIndepSS : allPcIndep (dbBlk 70 12) = true := by decide
theorem dbIndepLS : allPcIndep (dbBlk 82 15) = true := by decide

/-! ### Arithmetic facts -/

theorem rv64_mulhu_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
  have hxy : x * y < 2 ^ 128 := by
    calc x * y < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_mulhu, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by omega : x < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 128), Nat.mod_eq_of_lt hxy]

/-- One 128-bit accumulation step: low word `H + p`, high word `H / 2^64 + p / 2^64 + carry`. -/
theorem acc128 (H p : Nat) :
    BitVec.ofNat 64 (H / 2 ^ 64) + BitVec.ofNat 64 (p / 2 ^ 64) +
      BitVec.ofNat 64 (if (H + p) % 2 ^ 64 < p % 2 ^ 64 then 1 else 0) =
    BitVec.ofNat 64 ((H + p) / 2 ^ 64) := by
  rw [bv_ofNat_add, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  congr 1
  split <;> omega

theorem bv_min_succ (j w : Nat) (hj : j + 1 < 2 ^ 64) (hw : w < 2 ^ 64) :
    BitVec.ofNat 64 (j + 1) -
      (BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 w) * (if w < j + 1 then (1 : Word) else 0) =
    BitVec.ofNat 64 (min w (j + 1)) := by
  by_cases h : w < j + 1
  · have e1 : (BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 w) * (1 : Word) =
        BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 w := by simp
    rw [if_pos h, e1, bv_ofNat_sub (by omega) hj, bv_ofNat_sub (by omega) hj]
    congr 1; omega
  · have e0 : BitVec.ofNat 64 (j + 1) - (BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 w) * (0 : Word) =
        BitVec.ofNat 64 (j + 1) := by simp
    rw [if_neg h, e0]
    congr 1; omega

/-- `sltu` on two literals, as the symbolic evaluator leaves it. -/
theorem ite_ult_ofNat (a b : Nat) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (if a % 2 ^ 64 < b % 2 ^ 64 then 1 else 0) := by
  by_cases h : a % 2 ^ 64 < b % 2 ^ 64
  · rw [if_pos h, if_pos (by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]; rfl
  · rw [if_neg h, if_neg (by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]; rfl

theorem ite_ult_ofNat' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then (1 : Word) else 0) =
      if a < b then (1 : Word) else 0 := by
  rw [bv_ofNat_ult ha hb]; simp only [decide_eq_true_eq]

/-! ### Block lemmas (at any base `D` of the routine) -/

section blocks
variable {image : Image} {D : Word} (hcode : CodeAt image D SG_CODE_dense_build)
include hcode

/-- `dense_layer` head (words 41 to 44): `s2 = 8 (U + 1)`, `t0 = a0`, `t1 = 0`. -/
theorem db_Pre (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 41)) (CB U : Nat)
    (hCB : CB < 2 ^ 64) (hU : 8 * (U + 1) < 2 ^ 64)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 CB) (h13 : u.getReg .x13 = BitVec.ofNat 64 U) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 45) ∧
      v.getReg .x18 = BitVec.ofNat 64 (8 * (U + 1)) ∧ v.getReg .x5 = BitVec.ofNat 64 CB ∧
      v.getReg .x6 = BitVec.ofNat 64 0 ∧
      RegsPreserved [.x5, .x6, .x18] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymPre dbIndepPre (dbCode hcode 41 4 (by decide)) u hpc
    (by simp [Result.obligs, dbSymPre.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymPre.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dbSymPre.res, RegFile.get, E.eval, BinOp.eval, h13, sh_3]
    rw [bv_ofNat_add, bv_ofNat_shl _ 3 (by decide) (by omega)]
    congr 1; ring
  · simp only [SymState.toState_getReg, dbSymPre.res, RegFile.get, E.eval, BinOp.eval, h10, BitVec.add_zero]
  · (simp only [SymState.toState_getReg, dbSymPre.res, RegFile.get, E.eval]) <;> rfl

/-- Row 0 (words 45 to 49): store `[j = 0]` at `t0`, step `t0`, `t1`; `bgeu a3, t1, L0`. -/
theorem db_L0 (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 45)) (P j U : Nat)
    (hP : P + 8 ≤ 2 ^ 24) (hal : P % 8 = 0) (hj : j + 1 < 2 ^ 63) (hU : U < 2 ^ 63)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 P) (h6 : u.getReg .x6 = BitVec.ofNat 64 j)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 U) :
    ∃ v, Steps image u 5 5 v ∧
      v.pc = (if j + 1 ≤ U then D + BitVec.ofNat 64 (4 * 45) else D + BitVec.ofNat 64 (4 * 50)) ∧
      v.getMem (BitVec.ofNat 64 P) = BitVec.ofNat 64 (if j = 0 then 1 else 0) ∧
      v.getReg .x5 = BitVec.ofNat 64 (P + 8) ∧ v.getReg .x6 = BitVec.ofNat 64 (j + 1) ∧
      RegsPreserved [.x5, .x6, .x7] u v ∧ MemEqOutside [(P, P + 8)] u v := by
  have hobl : dbSymL0.res.obligs u := by
    simp only [Result.obligs, dbSymL0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dbSymL0 dbIndepL0 (dbCode hcode 45 5 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _, ?_⟩
  · simp only [SymState.toState_pc, dbSymL0.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 45 45 50 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h13, h6]
    rw [bv_ofNat_add, bv_ofNat_uge (by omega) (by omega), decide_eq_true_eq]
  · simp only [SymState.toState_getMem, dbSymL0.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero,
      ↓reduceIte, h6, bo_sltu, bv_ofNat_toNat_of_lt (show j < 2 ^ 64 by omega)]
    congr 1
    by_cases h : j = 0 <;> simp [h]
  · simp only [SymState.toState_getReg, dbSymL0.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dbSymL0.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]
  · apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (P, P + 8) (by simp)
    simp only [dbSymL0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq
    simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    omega

/-- `addi t3, zero, 1` (word 50). -/
theorem db_I (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 50)) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 51) ∧
      v.getReg .x28 = BitVec.ofNat 64 1 ∧
      RegsPreserved [.x28] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymI dbIndepI (dbCode hcode 50 1 (by decide)) u hpc
    (by simp [Result.obligs, dbSymI.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymI.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · (simp only [SymState.toState_getReg, dbSymI.res, RegFile.get, E.eval]) <;> rfl

/-- `addi t1, zero, 0` (word 51, the row loop's head). -/
theorem db_R (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 51)) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 52) ∧
      v.getReg .x6 = BitVec.ofNat 64 0 ∧
      RegsPreserved [.x6] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymR dbIndepR (dbCode hcode 51 1 (by decide)) u hpc
    (by simp [Result.obligs, dbSymR.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymR.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · (simp only [SymState.toState_getReg, dbSymR.res, RegFile.get, E.eval]) <;> rfl

/-- Column head (words 52 to 58): `t4 = min w (j + 1)`, `t5 = 0`, `t6 = t0 - s2` (the entry above). -/
theorem db_C (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 52)) (j w P R : Nat)
    (hj : j + 1 < 2 ^ 64) (hw : w < 2 ^ 64) (hRP : R ≤ P) (hP : P < 2 ^ 64)
    (h6 : u.getReg .x6 = BitVec.ofNat 64 j) (h11 : u.getReg .x11 = BitVec.ofNat 64 w)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 P) (h18 : u.getReg .x18 = BitVec.ofNat 64 R) :
    ∃ v, Steps image u 7 10 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 59) ∧
      v.getReg .x29 = BitVec.ofNat 64 (min w (j + 1)) ∧ v.getReg .x30 = BitVec.ofNat 64 0 ∧
      v.getReg .x31 = BitVec.ofNat 64 (P - R) ∧
      RegsPreserved [.x7, .x29, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymC dbIndepC (dbCode hcode 52 7 (by decide)) u hpc
    (by simp [Result.obligs, dbSymC.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymC.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dbSymC.res, RegFile.get, E.eval, BinOp.eval, h6, h11, bo_sltu]
    rw [bv_ofNat_add, ite_ult_ofNat' hw hj]
    exact bv_min_succ j w hj hw
  · (simp only [SymState.toState_getReg, dbSymC.res, RegFile.get, E.eval]) <;> rfl
  · simp only [SymState.toState_getReg, dbSymC.res, RegFile.get, E.eval, BinOp.eval, h5, h18]
    exact bv_ofNat_sub hRP hP

/-- One term of the inner sum (words 59 to 63): `t5 += [t6]`, `t6 -= 8`, `t4 -= 1`; `bne t4, zero, LI`. -/
theorem db_LI (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 59)) (m q acc x : Nat)
    (hm1 : 1 ≤ m) (hm : m < 2 ^ 64) (hq8 : 8 ≤ q) (hq : q + 8 ≤ 2 ^ 24) (hal : q % 8 = 0)
    (h29 : u.getReg .x29 = BitVec.ofNat 64 m) (h31 : u.getReg .x31 = BitVec.ofNat 64 q)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 acc) (hmem : u.getMem (BitVec.ofNat 64 q) = BitVec.ofNat 64 x) :
    ∃ v, Steps image u 5 5 v ∧
      v.pc = (if m - 1 ≠ 0 then D + BitVec.ofNat 64 (4 * 59) else D + BitVec.ofNat 64 (4 * 64)) ∧
      v.getReg .x30 = BitVec.ofNat 64 (acc + x) ∧ v.getReg .x31 = BitVec.ofNat 64 (q - 8) ∧
      v.getReg .x29 = BitVec.ofNat 64 (m - 1) ∧
      RegsPreserved [.x7, .x29, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hobl : dbSymLI.res.obligs u := by
    simp only [Result.obligs, dbSymLI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dbSymLI dbIndepLI (dbCode hcode 59 5 (by decide)) u hpc hobl
  have hm' : BitVec.ofNat 64 m + 0xffffffffffffffff#64 = BitVec.ofNat 64 (m - 1) := by
    have := bv_add_neg_one (n := m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at this
  have hq' : BitVec.ofNat 64 q + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (q - 8) := by
    have := bv_ofNat_add_neg8 (n := q - 8) (by omega); rwa [show q - 8 + 8 = q by omega] at this
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymLI.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 59 59 64 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h29, hm']
    rw [bv_ofNat_bne (by omega) (by decide)]
    simp
  · simp only [SymState.toState_getReg, dbSymLI.res, RegFile.get, E.eval, BinOp.eval, h30, h31,
      BitVec.add_zero, hmem]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dbSymLI.res, RegFile.get, E.eval, BinOp.eval, h31, hq']
  · simp only [SymState.toState_getReg, dbSymLI.res, RegFile.get, E.eval, BinOp.eval, h29, hm']

/-- Column tail (words 64 to 67): `[t0] = t5`, `t0 += 8`, `t1 += 1`; `bgeu a3, t1, LC`. -/
theorem db_CT (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 64)) (P j U : Nat)
    (hP : P + 8 ≤ 2 ^ 24) (hal : P % 8 = 0) (hj : j + 1 < 2 ^ 63) (hU : U < 2 ^ 63)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 P) (h6 : u.getReg .x6 = BitVec.ofNat 64 j)
    (h13 : u.getReg .x13 = BitVec.ofNat 64 U) :
    ∃ v, Steps image u 4 4 v ∧
      v.pc = (if j + 1 ≤ U then D + BitVec.ofNat 64 (4 * 52) else D + BitVec.ofNat 64 (4 * 68)) ∧
      v.getMem (BitVec.ofNat 64 P) = u.getReg .x30 ∧
      v.getReg .x5 = BitVec.ofNat 64 (P + 8) ∧ v.getReg .x6 = BitVec.ofNat 64 (j + 1) ∧
      RegsPreserved [.x5, .x6] u v ∧ MemEqOutside [(P, P + 8)] u v := by
  have hobl : dbSymCT.res.obligs u := by
    simp only [Result.obligs, dbSymCT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat] <;> omega
  have hst := symRun_reloc dbSymCT dbIndepCT (dbCode hcode 64 4 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _, ?_⟩
  · simp only [SymState.toState_pc, dbSymCT.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 64 52 68 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h13, h6]
    rw [bv_ofNat_add, bv_ofNat_uge (by omega) (by omega), decide_eq_true_eq]
  · simp only [SymState.toState_getMem, dbSymCT.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero,
      ↓reduceIte]
  · simp only [SymState.toState_getReg, dbSymCT.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dbSymCT.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]
  · apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (P, P + 8) (by simp)
    simp only [dbSymCT.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq
    simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega)] at this
    omega

/-- Row tail (words 68, 69): `t3 += 1`; `bgeu a2, t3, LR`. -/
theorem db_RT (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 68)) (i b : Nat)
    (hi : i + 1 < 2 ^ 63) (hb : b < 2 ^ 63)
    (h28 : u.getReg .x28 = BitVec.ofNat 64 i) (h12 : u.getReg .x12 = BitVec.ofNat 64 b) :
    ∃ v, Steps image u 2 2 v ∧
      v.pc = (if i + 1 ≤ b then D + BitVec.ofNat 64 (4 * 51) else D + BitVec.ofNat 64 (4 * 70)) ∧
      v.getReg .x28 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved [.x28] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymRT dbIndepRT (dbCode hcode 68 2 (by decide)) u hpc
    (by simp [Result.obligs, dbSymRT.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymRT.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 68 51 70 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h12, h28]
    rw [bv_ofNat_add, bv_ofNat_uge (by omega) (by omega), decide_eq_true_eq]
  · simp only [SymState.toState_getReg, dbSymRT.res, RegFile.get, E.eval, BinOp.eval, h28]
    rw [bv_ofNat_add]

/-- Split head (words 70 to 81): `s3 = a0 + s2 a4 + 8 a6` (`&n(a, u₀)`), `s4 = a0 + s2 a2 + 8 (a5 - a6)`
(`&n(b, s - u₀)`), `t5 = t6 = 0`, `t1 = a6`. -/
theorem db_SS (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 70)) (CB R a b s lo : Nat)
    (hlo : lo ≤ s) (hs : s < 2 ^ 60) (h1 : CB + R * b + 8 * s < 2 ^ 64) (hab : a ≤ b)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 R) (h14 : u.getReg .x14 = BitVec.ofNat 64 a)
    (h10 : u.getReg .x10 = BitVec.ofNat 64 CB) (h16 : u.getReg .x16 = BitVec.ofNat 64 lo)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 b) (h15 : u.getReg .x15 = BitVec.ofNat 64 s) :
    ∃ v, Steps image u 12 18 v ∧ v.pc = D + BitVec.ofNat 64 (4 * 82) ∧
      v.getReg .x19 = BitVec.ofNat 64 (CB + R * a + 8 * lo) ∧
      v.getReg .x20 = BitVec.ofNat 64 (CB + R * b + 8 * (s - lo)) ∧
      v.getReg .x30 = BitVec.ofNat 64 0 ∧ v.getReg .x31 = BitVec.ofNat 64 0 ∧
      v.getReg .x6 = BitVec.ofNat 64 lo ∧
      RegsPreserved [.x6, .x7, .x19, .x20, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymSS dbIndepSS (dbCode hcode 70 12 (by decide)) u hpc
    (by simp [Result.obligs, dbSymSS.res, Oblig.all])
  have hRa : R * a ≤ R * b := Nat.mul_le_mul_left _ hab
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymSS.res, E.eval]; exact bv_reloc_off D _ _ _ rfl
  · simp only [SymState.toState_getReg, dbSymSS.res, RegFile.get, E.eval, BinOp.eval, h18, h14, h10, h16, sh_3]
    rw [bv_ofNat_mul, bv_ofNat_add, bv_ofNat_shl _ 3 (by decide) (by omega), bv_ofNat_add]
    congr 1; ring
  · simp only [SymState.toState_getReg, dbSymSS.res, RegFile.get, E.eval, BinOp.eval, h18, h12, h10, h16,
      h15, sh_3]
    rw [bv_ofNat_mul, bv_ofNat_add, bv_ofNat_sub hlo (by omega), bv_ofNat_shl _ 3 (by decide) (by omega),
      bv_ofNat_add]
    congr 1; ring
  · (simp only [SymState.toState_getReg, dbSymSS.res, RegFile.get, E.eval]) <;> rfl
  · (simp only [SymState.toState_getReg, dbSymSS.res, RegFile.get, E.eval]) <;> rfl
  · simp only [SymState.toState_getReg, dbSymSS.res, RegFile.get, E.eval, BinOp.eval, h16, BitVec.add_zero]

/-- One split prefix (words 82 to 96): `p = [s3] · [s4]` (128 bits by `mulhu`/`mul`), `(t6:t5) += p`, store
`t5`, `t6` at `t0`, `t0 += 16`, `s3 += 8`, `s4 -= 8`, `t1 += 1`; `bgeu a7, t1, LS`. -/
theorem db_LS (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 82)) (A1 A2 P uu hi H x y : Nat)
    (hA1 : A1 + 8 ≤ 2 ^ 24) (hA1a : A1 % 8 = 0) (hA2 : A2 + 8 ≤ 2 ^ 24) (hA2a : A2 % 8 = 0) (hA28 : 8 ≤ A2)
    (hP : P + 16 ≤ 2 ^ 24) (hPa : P % 8 = 0) (hu : uu + 1 < 2 ^ 63) (hhi : hi < 2 ^ 63)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h19 : u.getReg .x19 = BitVec.ofNat 64 A1) (h20 : u.getReg .x20 = BitVec.ofNat 64 A2)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 P) (h6 : u.getReg .x6 = BitVec.ofNat 64 uu)
    (h17 : u.getReg .x17 = BitVec.ofNat 64 hi)
    (h30 : u.getReg .x30 = BitVec.ofNat 64 H) (h31 : u.getReg .x31 = BitVec.ofNat 64 (H / 2 ^ 64))
    (hm1 : u.getMem (BitVec.ofNat 64 A1) = BitVec.ofNat 64 x)
    (hm2 : u.getMem (BitVec.ofNat 64 A2) = BitVec.ofNat 64 y) :
    ∃ v, Steps image u 15 21 v ∧
      v.pc = (if uu + 1 ≤ hi then D + BitVec.ofNat 64 (4 * 82) else D + BitVec.ofNat 64 (4 * 97)) ∧
      v.getMem (BitVec.ofNat 64 P) = BitVec.ofNat 64 (H + x * y) ∧
      v.getMem (BitVec.ofNat 64 (P + 8)) = BitVec.ofNat 64 ((H + x * y) / 2 ^ 64) ∧
      v.getReg .x30 = BitVec.ofNat 64 (H + x * y) ∧
      v.getReg .x31 = BitVec.ofNat 64 ((H + x * y) / 2 ^ 64) ∧
      v.getReg .x5 = BitVec.ofNat 64 (P + 16) ∧ v.getReg .x19 = BitVec.ofNat 64 (A1 + 8) ∧
      v.getReg .x20 = BitVec.ofNat 64 (A2 - 8) ∧ v.getReg .x6 = BitVec.ofNat 64 (uu + 1) ∧
      RegsPreserved [.x5, .x6, .x7, .x19, .x20, .x28, .x29, .x30, .x31] u v ∧
      MemEqOutside [(P, P + 16)] u v := by
  have hobl : dbSymLS.res.obligs u := by
    simp only [Result.obligs, dbSymLS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h19, h20,
      BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first
      | (apply accessValid_of_nat <;> simp only [MEMORY_BYTES, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)
      | skip
  have hst := symRun_reloc dbSymLS dbIndepLS (dbCode hcode 82 15 (by decide)) u hpc hobl
  have hxy : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have hlo : BitVec.ofNat 64 H + BitVec.ofNat 64 (x * y) = BitVec.ofNat 64 (H + x * y) := bv_ofNat_add _ _
  have hcar : BinOp.eval .sltu (BitVec.ofNat 64 (H + x * y)) (BitVec.ofNat 64 (x * y)) =
      BitVec.ofNat 64 (if (H + x * y) % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    rw [bo_sltu]; simp only [BitVec.toNat_ofNat]
  have hhiw : BitVec.ofNat 64 (H / 2 ^ 64) + rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) +
      BitVec.ofNat 64 (if (H + x * y) % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) =
      BitVec.ofNat 64 ((H + x * y) / 2 ^ 64) := by
    rw [rv64_mulhu_ofNat hx hy]; exact acc128 H (x * y)
  have hP8 : BitVec.ofNat 64 P + 8#64 = BitVec.ofNat 64 (P + 8) := bv_ofNat_add _ _
  have hne : BitVec.ofNat 64 P ≠ BitVec.ofNat 64 (P + 8) := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hA2' : BitVec.ofNat 64 A2 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (A2 - 8) := by
    have := bv_ofNat_add_neg8 (n := A2 - 8) (by omega); rwa [show A2 - 8 + 8 = A2 by omega] at this
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) u _, ?_⟩
  · simp only [SymState.toState_pc, dbSymLS.res]
    rw [E_eval_ite]
    refine pc_branch D _ _ _ ?_ 82 82 97 _ _ rfl rfl
    simp only [CmpOp.eval, E.eval, BinOp.eval, h17, h6]
    rw [bv_ofNat_add, bv_ofNat_uge (by omega) (by omega), decide_eq_true_eq]
  · simp only [SymState.toState_getMem, dbSymLS.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h19, h20,
      h30, h31, BitVec.add_zero, hm1, hm2, hxy, hlo, hP8, hne, ↓reduceIte]
  · simp only [SymState.toState_getMem, dbSymLS.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h19, h20,
      h30, h31, BitVec.add_zero, hm1, hm2, hxy, hlo, hP8, ↓reduceIte, hcar]
    rw [ite_ult_ofNat]; exact hhiw
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h19, h20, h30,
      BitVec.add_zero, hm1, hm2, hxy, hlo]
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h19, h20, h30, h31,
      BitVec.add_zero, hm1, hm2, hxy, hlo, hcar]
    rw [ite_ult_ofNat]; exact hhiw
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h19]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h20, hA2']
  · simp only [SymState.toState_getReg, dbSymLS.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]
  · apply SymState.memEqOutside u _
    intro kv hkv a ha
    have h0 := ha (P, P + 16) (by simp)
    simp only [dbSymLS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
    · intro heq
      simp only [Addr.eval, E.eval, h5, BitVec.add_zero] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega

end blocks

/-! ### One layer's parameters and the table invariants -/

/-- The parameters of `dense_layer`: count base, `w`, `b`, `U`, `a`, `s`, `u₀`, `u₁`. -/
structure LP where
  CB : Nat
  w : Nat
  b : Nat
  U : Nat
  a : Nat
  s : Nat
  lo : Nat
  hi : Nat

namespace LP

/-- Count entry `(i, j)`. -/
def cntA (p : LP) (i j : Nat) : Nat := p.CB + 8 * ((p.U + 1) * i + j)
/-- First split entry (the end of the count table). -/
def SB (p : LP) : Nat := p.CB + 8 * ((p.U + 1) * (p.b + 1))
/-- Split entry `u`. -/
def splA (p : LP) (u : Nat) : Nat := p.SB + 16 * (u - p.lo)
/-- End of the layer's tables. -/
def EN (p : LP) : Nat := p.SB + 16 * (p.hi + 1 - p.lo)
/-- `H (n - 1)`: the split prefix sums. -/
def Hs (p : LP) (n : Nat) : Nat := psum (splitTerm (cnt p.w) p.a p.b p.s) n

/-- The side conditions (decided on the four layers). -/
structure Ok (p : LP) : Prop where
  w1 : 1 ≤ p.w
  w2 : p.w < 2 ^ 12
  b1 : 1 ≤ p.b
  b2 : p.b < 2 ^ 12
  U2 : p.U < 2 ^ 12
  ab : p.a ≤ p.b
  lohi : p.lo ≤ p.hi
  his : p.hi ≤ p.s
  s2 : p.s < 2 ^ 12
  slo : p.s - p.lo ≤ p.U
  hiU : p.hi ≤ p.U
  loeq : p.lo = p.s - p.b * (p.w - 1)
  CB1 : 0x10000 ≤ p.CB
  CB8 : p.CB % 8 = 0
  EN2 : p.EN ≤ 2 ^ 24
  cnt64 : ∀ i, i ≤ p.b → ∀ j, cnt p.w i j < 2 ^ 64

end LP

open LP

def CntOK (p : LP) (t : MachineState) (i j : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (p.cntA i j)) = BitVec.ofNat 64 (cnt p.w i j)

/-- Count entries `(i, j)` with `(i, j) < (I, J)` lexicographically are written. -/
def Done (p : LP) (t : MachineState) (I J : Nat) : Prop :=
  ∀ i j, i ≤ p.b → j ≤ p.U → (i < I ∨ (i = I ∧ j < J)) → CntOK p t i j

def SplitOK (p : LP) (t : MachineState) (u : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (p.splA u)) = BitVec.ofNat 64 (p.Hs (u + 1)) ∧
    t.getMem (BitVec.ofNat 64 (p.splA u + 8)) = BitVec.ofNat 64 (p.Hs (u + 1) / 2 ^ 64)

/-- Split entries `u₀ ≤ u < V` are written. -/
def SDone (p : LP) (t : MachineState) (V : Nat) : Prop :=
  ∀ u, p.lo ≤ u → u < V → SplitOK p t u

theorem cntA_bound {p : LP} (hp : p.Ok) {i j : Nat} (hi : i ≤ p.b) (hj : j ≤ p.U) :
    p.CB ≤ p.cntA i j ∧ p.cntA i j + 8 ≤ p.SB := by
  have h1 : (p.U + 1) * i ≤ (p.U + 1) * p.b := Nat.mul_le_mul_left _ hi
  have h2 : (p.U + 1) * (p.b + 1) = (p.U + 1) * p.b + (p.U + 1) := by ring
  unfold LP.cntA LP.SB; constructor <;> omega

theorem SB_le_EN (p : LP) : p.SB ≤ p.EN := by unfold LP.EN; omega

theorem splA_bound {p : LP} (hp : p.Ok) {u : Nat} (h1 : p.lo ≤ u) (h2 : u ≤ p.hi) :
    p.SB ≤ p.splA u ∧ p.splA u + 16 ≤ p.EN := by
  unfold LP.splA LP.EN; constructor <;> omega

theorem cntA_inj {p : LP} {i j i' j' : Nat} (hj : j ≤ p.U) (hj' : j' ≤ p.U)
    (h : p.cntA i j = p.cntA i' j') : i = i' ∧ j = j' := by
  unfold LP.cntA at h
  have h' : (p.U + 1) * i + j = (p.U + 1) * i' + j' := by omega
  have hi : i = i' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : (p.U + 1) * (i + 1) ≤ (p.U + 1) * i' := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this; omega
    · have : (p.U + 1) * (i' + 1) ≤ (p.U + 1) * i := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this; omega
  subst hi; exact ⟨rfl, by omega⟩

theorem Done.zero (p : LP) (t : MachineState) : Done p t 0 0 := fun i j _ _ h => by omega

theorem Done.next {p : LP} {t : MachineState} {I : Nat} (h : Done p t I (p.U + 1)) : Done p t (I + 1) 0 :=
  fun i j hi hj hlt => h i j hi hj (by
    rcases hlt with h1 | ⟨_, h2⟩
    · by_cases hiI : i = I
      · exact Or.inr ⟨hiI, by omega⟩
      · exact Or.inl (by omega)
    · omega)

theorem Done.mono_mem {p : LP} {t t' : MachineState} {I J : Nat} (h : Done p t I J)
    (hm : ∀ i j, i ≤ p.b → j ≤ p.U → (i < I ∨ (i = I ∧ j < J)) →
      t'.getMem (BitVec.ofNat 64 (p.cntA i j)) = t.getMem (BitVec.ofNat 64 (p.cntA i j))) :
    Done p t' I J :=
  fun i j hi hj hlt => (hm i j hi hj hlt).trans (h i j hi hj hlt)

theorem Done.of_memEq {p : LP} {t t' : MachineState} {I J : Nat} (h : Done p t I J)
    (hm : ∀ a, t'.getMem a = t.getMem a) : Done p t' I J :=
  h.mono_mem fun _ _ _ _ _ => hm _

/-- `Done` survives a change of memory outside `[c, e)` when the count table is below `c` or above `e`. -/
theorem Done.of_memEqOutside {p : LP} (hp : p.Ok) {t t' : MachineState} {I J c e : Nat}
    (h : Done p t I J) (hm : MemEqOutside [(c, e)] t t') (hce : p.SB ≤ c ∨ e ≤ p.CB) : Done p t' I J :=
  h.mono_mem fun i j hi hj _ => hm _ (by
    intro rng hrng
    simp only [List.mem_singleton] at hrng; subst hrng
    have := cntA_bound hp hi hj
    rw [bv_ofNat_toNat_of_lt (by have := hp.EN2; have := SB_le_EN p; omega)]
    omega)

theorem Done.write {p : LP} (hp : p.Ok) {t t' : MachineState} {I J : Nat} (hI : I ≤ p.b) (hJ : J ≤ p.U)
    (h : Done p t I J) (hm : MemEqOutside [(p.cntA I J, p.cntA I J + 8)] t t')
    (hv : CntOK p t' I J) : Done p t' I (J + 1) := by
  intro i j hi hj hlt
  by_cases heq : i = I ∧ j = J
  · obtain ⟨rfl, rfl⟩ := heq; exact hv
  · have hlt' : i < I ∨ (i = I ∧ j < J) := by
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by by_contra hc; exact heq ⟨h1, by omega⟩⟩
    have hne : p.cntA i j ≠ p.cntA I J := fun hh => heq (cntA_inj hj hJ hh)
    have hb1 := cntA_bound hp hi hj
    have hb2 := cntA_bound hp hI hJ
    have h8 : ∀ i j, (p.cntA i j) % 8 = 0 := fun i j => by
      unfold LP.cntA; have := hp.CB8; omega
    have hsep : p.cntA i j + 8 ≤ p.cntA I J ∨ p.cntA I J + 8 ≤ p.cntA i j := by
      have := h8 i j; have := h8 I J; omega
    unfold CntOK
    rw [hm _ (by
      intro rng hrng
      simp only [List.mem_singleton] at hrng; subst hrng
      rw [bv_ofNat_toNat_of_lt (by have := hp.EN2; have := SB_le_EN p; omega)]
      omega)]
    exact h i j hi hj hlt'

theorem SDone.of_memEqOutside {p : LP} (hp : p.Ok) {t t' : MachineState} {V c e : Nat}
    (h : SDone p t V) (hm : MemEqOutside [(c, e)] t t') (hce : p.EN ≤ c ∨ e ≤ p.SB) (hV : V ≤ p.hi + 1) :
    SDone p t' V := by
  intro u h1 h2
  have hb := splA_bound hp h1 (by omega)
  have hE := hp.EN2
  have hout : ∀ off, off < 16 → ∀ rng ∈ [(c, e)],
      (BitVec.ofNat 64 (p.splA u + off)).toNat < rng.1 ∨ rng.2 ≤ (BitVec.ofNat 64 (p.splA u + off)).toNat := by
    intro off hoff rng hrng
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  obtain ⟨h3, h4⟩ := h u h1 h2
  refine ⟨?_, ?_⟩
  · have := hm _ (hout 0 (by decide)); rw [Nat.add_zero] at this; rw [this]; exact h3
  · rw [hm _ (hout 8 (by decide))]; exact h4

theorem SDone.of_memEq {p : LP} {t t' : MachineState} {V : Nat} (h : SDone p t V)
    (hm : ∀ a, t'.getMem a = t.getMem a) : SDone p t' V := fun u h1 h2 =>
  ⟨(hm _).trans (h u h1 h2).1, (hm _).trans (h u h1 h2).2⟩

theorem cnt_succ_min (w i j : Nat) :
    cnt w (i + 1) j = ∑ e ∈ Finset.range (min w (j + 1)), cnt w i (j - e) := by
  rw [cnt_succ]
  by_cases h : w ≤ j + 1
  · rw [Nat.min_eq_left h]
    apply Finset.sum_congr rfl
    intro d hd; have := Finset.mem_range.mp hd; rw [if_pos (by omega)]
  · rw [Nat.min_eq_right (by omega)]
    have hsplit : Finset.range w = Finset.range (j + 1) ∪ Finset.Ico (j + 1) w := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)).symm
    rw [hsplit, Finset.sum_union (by
      rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h0 : ∑ d ∈ Finset.Ico (j + 1) w, (if d ≤ j then cnt w i (j - d) else 0) = 0 :=
      Finset.sum_eq_zero fun d hd => by have := (Finset.mem_Ico.mp hd).1; rw [if_neg (by omega)]
    rw [h0, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro d hd; have := Finset.mem_range.mp hd; rw [if_pos (by omega)]

/-! ### Loops -/

section loops
variable {image : Image} {D : Word} (hcode : CodeAt image D SG_CODE_dense_build)
include hcode

/-- The inner sum (`LI`): `m` terms `f d, …, f (d + m - 1)` read at `Q - 8 d, Q - 8 (d + 1), …`. -/
theorem db_li_loop (f : Nat → Nat) (Q : Nat) (hQ : Q + 8 ≤ 2 ^ 24) (hQa : Q % 8 = 0) :
    ∀ (m d acc : Nat) (u : MachineState), 1 ≤ m → 8 * (d + m) ≤ Q →
      u.pc = D + BitVec.ofNat 64 (4 * 59) →
      u.getReg .x29 = BitVec.ofNat 64 m → u.getReg .x31 = BitVec.ofNat 64 (Q - 8 * d) →
      u.getReg .x30 = BitVec.ofNat 64 acc →
      (∀ e, d ≤ e → e < d + m → u.getMem (BitVec.ofNat 64 (Q - 8 * e)) = BitVec.ofNat 64 (f e)) →
      ∃ v, Steps image u (5 * m) (5 * m) v ∧ v.pc = D + BitVec.ofNat 64 (4 * 64) ∧
        v.getReg .x30 = BitVec.ofNat 64 (acc + ∑ e ∈ Finset.range m, f (d + e)) ∧
        RegsPreserved [.x7, .x29, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro d acc u _ hdQ hpc h29 h31 h30 hmem
    obtain ⟨v, hst, hpcv, h30v, h31v, h29v, hregv, hmemv⟩ :=
      db_LI hcode u hpc (k + 1) (Q - 8 * d) acc (f d) (by omega) (by omega) (by omega) (by omega)
        (by omega) h29 h31 h30 (by have := hmem d le_rfl (by omega); simpa using this)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [if_neg (by omega)] at hpcv
      refine ⟨v, Steps.of_eq hst rfl rfl, hpcv, ?_, hregv, hmemv⟩
      rw [h30v]; simp
    · rw [if_pos (by omega)] at hpcv
      obtain ⟨w, hstw, hpcw, h30w, hregw, hmemw⟩ :=
        ih (d + 1) (acc + f d) v hk (by omega) hpcv (by rw [h29v, Nat.add_sub_cancel])
          (by rw [h31v, show Q - 8 * d - 8 = Q - 8 * (d + 1) by omega]) h30v
          (fun e h1 h2 => by rw [hmemv]; exact hmem e (by omega) (by omega))
      refine ⟨w, Steps.of_eq (hst.trans hstw) (by ring) (by ring), hpcw, ?_,
        (hregv.trans hregw (by decide) (by decide)), fun a => by rw [hmemw, hmemv]⟩
      rw [h30w, Finset.sum_range_succ']
      congr 1
      have hc : ∀ e ∈ Finset.range k, f (d + 1 + e) = f (d + (e + 1)) := fun e _ => by congr 1; omega
      rw [Finset.sum_congr rfl hc, Nat.add_zero]
      omega

/-- The column loop of row `i ≥ 1` (`LC`, words 52 to 67), from column `j`. -/
theorem db_lc_loop (p : LP) (hp : p.Ok) (i : Nat) (hi1 : 1 ≤ i) (hib : i ≤ p.b) :
    ∀ (k j : Nat) (u : MachineState), j + k = p.U + 1 → 1 ≤ k →
      u.pc = D + BitVec.ofNat 64 (4 * 52) →
      u.getReg .x5 = BitVec.ofNat 64 (p.cntA i j) → u.getReg .x6 = BitVec.ofNat 64 j →
      u.getReg .x11 = BitVec.ofNat 64 p.w → u.getReg .x13 = BitVec.ofNat 64 p.U →
      u.getReg .x18 = BitVec.ofNat 64 (8 * (p.U + 1)) →
      Done p u i j →
      ∃ v n c, Steps image u n c v ∧ n ≤ k * (11 + 5 * p.w) ∧ c ≤ k * (14 + 5 * p.w) ∧
        v.pc = D + BitVec.ofNat 64 (4 * 68) ∧ v.getReg .x5 = BitVec.ofNat 64 (p.cntA (i + 1) 0) ∧
        Done p v (i + 1) 0 ∧
        RegsPreserved [.x5, .x6, .x7, .x29, .x30, .x31] u v ∧ MemEqOutside [(p.CB, p.EN)] u v := by
  have hE := hp.EN2; have hSE := SB_le_EN p; have hw1 := hp.w1; have hw2 := hp.w2
  have hU2 := hp.U2; have hCB1 := hp.CB1; have hCB8 := hp.CB8
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro j u hjk _ hpc h5 h6 h11 h13 h18 hdone
    have hjU : j ≤ p.U := by omega
    have hb := cntA_bound hp hib hjU
    have hb' := cntA_bound hp (show i - 1 ≤ p.b by omega) hjU
    have hR : 8 * (p.U + 1) ≤ p.cntA i j := by
      have : p.cntA i j = p.cntA (i - 1) j + 8 * (p.U + 1) := by
        unfold LP.cntA
        have : (p.U + 1) * i = (p.U + 1) * (i - 1) + (p.U + 1) := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      omega
    have hAbove : p.cntA i j - 8 * (p.U + 1) = p.cntA (i - 1) j := by
      unfold LP.cntA
      have : (p.U + 1) * i = (p.U + 1) * (i - 1) + (p.U + 1) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    -- column head
    obtain ⟨v1, hst1, hpc1, h29a, h30a, h31a, hreg1, hmem1⟩ :=
      db_C hcode u hpc j p.w (p.cntA i j) (8 * (p.U + 1)) (by omega) (by omega) hR (by omega) h6 h11 h5 h18
    rw [hAbove] at h31a
    -- the inner sum
    set m := min p.w (j + 1) with hm
    have hm1 : 1 ≤ m := by rw [hm]; omega
    have hmj : m ≤ j + 1 := Nat.min_le_right _ _
    have hmw : m ≤ p.w := Nat.min_le_left _ _
    have hQ : p.cntA (i - 1) j + 8 ≤ 2 ^ 24 := by omega
    have hQa : p.cntA (i - 1) j % 8 = 0 := by unfold LP.cntA; omega
    have hQ8 : 8 * (0 + m) ≤ p.cntA (i - 1) j := by unfold LP.cntA; omega
    obtain ⟨v2, hst2, hpc2, h30b, hreg2, hmem2⟩ :=
      db_li_loop hcode (fun e => cnt p.w (i - 1) (j - e)) (p.cntA (i - 1) j) hQ hQa m 0 0 v1 hm1 hQ8 hpc1
        h29a (by rw [h31a]; simp) (by rw [h30a])
        (fun e _ he => by
          rw [hmem1]
          have hent := hdone (i - 1) (j - e) (by omega) (by omega) (Or.inl (by omega))
          unfold CntOK at hent
          rw [show p.cntA (i - 1) j - 8 * e = p.cntA (i - 1) (j - e) by unfold LP.cntA; omega]
          exact hent)
    have hval : (0 + ∑ e ∈ Finset.range m, (fun e => cnt p.w (i - 1) (j - e)) (0 + e)) = cnt p.w i j := by
      rw [Nat.zero_add, show i = (i - 1) + 1 by omega, cnt_succ_min, ← hm]
      simp only [Nat.zero_add]; rw [show i - 1 + 1 - 1 = i - 1 by omega]
    rw [hval] at h30b
    -- column tail
    have h5b : v2.getReg .x5 = BitVec.ofNat 64 (p.cntA i j) := by
      rw [hreg2 .x5 (by decide), hreg1 .x5 (by decide), h5]
    have h6b : v2.getReg .x6 = BitVec.ofNat 64 j := by rw [hreg2 .x6 (by decide), hreg1 .x6 (by decide), h6]
    have h13b : v2.getReg .x13 = BitVec.ofNat 64 p.U := by
      rw [hreg2 .x13 (by decide), hreg1 .x13 (by decide), h13]
    obtain ⟨v3, hst3, hpc3, hw3, h5c, h6c, hreg3, hmem3⟩ :=
      db_CT hcode v2 hpc2 (p.cntA i j) j p.U (by omega) (by unfold LP.cntA; omega) (by omega) (by omega)
        h5b h6b h13b
    rw [h30b] at hw3
    have hdone3 : Done p v3 i (j + 1) := by
      refine Done.write hp hib hjU (hdone.of_memEq (fun a => by rw [hmem2, hmem1])) hmem3 hw3
    have hfr3 : MemEqOutside [(p.CB, p.EN)] u v3 := fun a ha => by
      have h0 := ha (p.CB, p.EN) (by simp)
      rw [hmem3 a (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem2, hmem1]
    have hreg13 : RegsPreserved [.x5, .x6, .x7, .x29, .x30, .x31] u v3 :=
      ((hreg1.trans (c := [.x5, .x6, .x7, .x29, .x30, .x31]) hreg2 (by decide) (by decide)).trans hreg3
        (by decide) (by decide))
    by_cases hlast : j + 1 ≤ p.U
    · rw [if_pos hlast] at hpc3
      obtain ⟨v, n, c, hst, hn, hc, hpcv, h5v, hdv, hregv, hmemv⟩ :=
        ih (j + 1) v3 (by omega) (by omega) hpc3
          (by rw [h5c, show p.cntA i j + 8 = p.cntA i (j + 1) by unfold LP.cntA; ring]) h6c
          (by rw [hreg13 .x11 (by decide), h11]) (by rw [hreg13 .x13 (by decide), h13])
          (by rw [hreg13 .x18 (by decide), h18]) hdone3
      refine ⟨v, 7 + 5 * m + 4 + n, 10 + 5 * m + 4 + c,
        Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst) rfl rfl, ?_, ?_, hpcv, h5v, hdv,
        hreg13.trans hregv (by decide) (by decide), hfr3.trans hmemv⟩
      · have := Nat.mul_le_mul_left 5 hmw; nlinarith
      · have := Nat.mul_le_mul_left 5 hmw; nlinarith
    · rw [if_neg hlast] at hpc3
      have hjU' : j = p.U := by omega
      refine ⟨v3, 7 + 5 * m + 4, 10 + 5 * m + 4,
        Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, ?_, ?_, hpc3, ?_, ?_, hreg13, hfr3⟩
      · have := Nat.mul_le_mul_left 5 hmw; nlinarith
      · have := Nat.mul_le_mul_left 5 hmw; nlinarith
      · rw [h5c]; congr 1; unfold LP.cntA; subst hjU'; ring
      · exact Done.next (by rw [hjU'] at hdone3; exact hdone3)


/-- Row 0 (`L0`): `[j = 0]` for columns `j` to `U`. -/
theorem db_l0_loop (p : LP) (hp : p.Ok) :
    ∀ (k j : Nat) (u : MachineState), j + k = p.U + 1 → 1 ≤ k →
      u.pc = D + BitVec.ofNat 64 (4 * 45) →
      u.getReg .x5 = BitVec.ofNat 64 (p.cntA 0 j) → u.getReg .x6 = BitVec.ofNat 64 j →
      u.getReg .x13 = BitVec.ofNat 64 p.U → Done p u 0 j →
      ∃ v, Steps image u (5 * k) (5 * k) v ∧ v.pc = D + BitVec.ofNat 64 (4 * 50) ∧
        v.getReg .x5 = BitVec.ofNat 64 (p.cntA 1 0) ∧ Done p v 1 0 ∧
        RegsPreserved [.x5, .x6, .x7] u v ∧ MemEqOutside [(p.CB, p.EN)] u v := by
  have hE := hp.EN2; have hSE := SB_le_EN p; have hU2 := hp.U2; have hCB8 := hp.CB8
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro j u hjk _ hpc h5 h6 h13 hdone
    have hjU : j ≤ p.U := by omega
    have hb := cntA_bound hp (Nat.zero_le p.b) hjU
    obtain ⟨v1, hst1, hpc1, hm1, h5a, h6a, hreg1, hmeo1⟩ :=
      db_L0 hcode u hpc (p.cntA 0 j) j p.U (by omega) (by unfold LP.cntA; omega) (by omega) (by omega)
        h5 h6 h13
    have hdone1 : Done p v1 0 (j + 1) :=
      Done.write hp (Nat.zero_le _) hjU hdone hmeo1 (by unfold CntOK; rw [cnt_zero]; exact hm1)
    have hfr1 : MemEqOutside [(p.CB, p.EN)] u v1 := fun a ha => by
      have h0 := ha (p.CB, p.EN) (by simp)
      exact hmeo1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
    by_cases hlast : j + 1 ≤ p.U
    · rw [if_pos hlast] at hpc1
      obtain ⟨v, hst, hpcv, h5v, hdv, hregv, hmemv⟩ :=
        ih (j + 1) v1 (by omega) (by omega) hpc1
          (by rw [h5a, show p.cntA 0 j + 8 = p.cntA 0 (j + 1) by unfold LP.cntA; ring]) h6a
          (by rw [hreg1 .x13 (by decide), h13]) hdone1
      exact ⟨v, Steps.of_eq (hst1.trans hst) (by ring) (by ring), hpcv, h5v, hdv,
        hreg1.trans hregv (by decide) (by decide), hfr1.trans hmemv⟩
    · rw [if_neg hlast] at hpc1
      have hjU' : j = p.U := by omega
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨v1, Steps.of_eq hst1 rfl rfl, hpc1, ?_, Done.next (by rw [hjU'] at hdone1; exact hdone1),
        hreg1, hfr1⟩
      rw [h5a, show p.cntA 0 j + 8 = p.cntA 1 0 by unfold LP.cntA; rw [hjU']; ring]

/-- Rows `i` to `b` (`LR`). -/
theorem db_lr_loop (p : LP) (hp : p.Ok) :
    ∀ (k i : Nat) (u : MachineState), i + k = p.b + 1 → 1 ≤ k → 1 ≤ i →
      u.pc = D + BitVec.ofNat 64 (4 * 51) →
      u.getReg .x5 = BitVec.ofNat 64 (p.cntA i 0) → u.getReg .x28 = BitVec.ofNat 64 i →
      u.getReg .x11 = BitVec.ofNat 64 p.w → u.getReg .x12 = BitVec.ofNat 64 p.b →
      u.getReg .x13 = BitVec.ofNat 64 p.U → u.getReg .x18 = BitVec.ofNat 64 (8 * (p.U + 1)) →
      Done p u i 0 →
      ∃ v n c, Steps image u n c v ∧ n ≤ k * (3 + (p.U + 1) * (11 + 5 * p.w)) ∧
        c ≤ k * (3 + (p.U + 1) * (14 + 5 * p.w)) ∧
        v.pc = D + BitVec.ofNat 64 (4 * 70) ∧ v.getReg .x5 = BitVec.ofNat 64 (p.cntA (p.b + 1) 0) ∧
        Done p v (p.b + 1) 0 ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] u v ∧ MemEqOutside [(p.CB, p.EN)] u v := by
  have hb2 := hp.b2
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro i u hik _ hi1 hpc h5 h28 h11 h12 h13 h18 hdone
    obtain ⟨v1, hst1, hpc1, h6a, hreg1, hmem1⟩ := db_R hcode u hpc
    obtain ⟨v2, n2, c2, hst2, hn2, hc2, hpc2, h5b, hdone2, hreg2, hmem2⟩ :=
      db_lc_loop hcode p hp i hi1 (by omega) (p.U + 1) 0 v1 (by omega) (by omega) hpc1
        (by rw [hreg1 .x5 (by decide), h5]) h6a (by rw [hreg1 .x11 (by decide), h11])
        (by rw [hreg1 .x13 (by decide), h13]) (by rw [hreg1 .x18 (by decide), h18])
        (hdone.of_memEq hmem1)
    have hreg12 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] u v2 :=
      hreg1.trans hreg2 (by decide) (by decide)
    obtain ⟨v3, hst3, hpc3, h28c, hreg3, hmem3⟩ :=
      db_RT hcode v2 hpc2 i p.b (by omega) (by omega)
        (by rw [hreg2 .x28 (by decide), hreg1 .x28 (by decide), h28])
        (by rw [hreg12 .x12 (by decide), h12])
    have hreg13 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] u v3 :=
      hreg12.trans hreg3 (by decide) (by decide)
    have hfr3 : MemEqOutside [(p.CB, p.EN)] u v3 := fun a ha => by
      rw [hmem3, hmem2 a ha, hmem1]
    have hdone3 : Done p v3 (i + 1) 0 := hdone2.of_memEq hmem3
    have h5c : v3.getReg .x5 = BitVec.ofNat 64 (p.cntA (i + 1) 0) := by rw [hreg3 .x5 (by decide), h5b]
    have hn2' : n2 ≤ (p.U + 1) * (11 + 5 * p.w) := hn2
    have hc2' : c2 ≤ (p.U + 1) * (14 + 5 * p.w) := hc2
    by_cases hlast : i + 1 ≤ p.b
    · rw [if_pos hlast] at hpc3
      obtain ⟨v, n, c, hst, hn, hc, hpcv, h5v, hdv, hregv, hmemv⟩ :=
        ih (i + 1) v3 (by omega) (by omega) (by omega) hpc3 h5c h28c
          (by rw [hreg13 .x11 (by decide), h11]) (by rw [hreg13 .x12 (by decide), h12])
          (by rw [hreg13 .x13 (by decide), h13]) (by rw [hreg13 .x18 (by decide), h18]) hdone3
      refine ⟨v, 1 + n2 + 2 + n, 1 + c2 + 2 + c, ((hst1.trans hst2).trans hst3).trans hst, ?_, ?_, hpcv, h5v,
        hdv, hreg13.trans hregv (by decide) (by decide), hfr3.trans hmemv⟩
      · nlinarith
      · nlinarith
    · rw [if_neg hlast] at hpc3
      have hib : i = p.b := by omega
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨v3, 1 + n2 + 2, 1 + c2 + 2, (hst1.trans hst2).trans hst3, ?_, ?_, hpc3,
        by rw [h5c, hib], by rw [← hib]; exact hdone3, hreg13, hfr3⟩
      · nlinarith
      · nlinarith

/-- The split prefixes `u` to `u₁` (`LS`). -/
theorem db_ls_loop (p : LP) (hp : p.Ok) :
    ∀ (k uu : Nat) (u : MachineState), uu + k = p.hi + 1 → 1 ≤ k → p.lo ≤ uu →
      u.pc = D + BitVec.ofNat 64 (4 * 82) →
      u.getReg .x19 = BitVec.ofNat 64 (p.cntA p.a uu) →
      u.getReg .x20 = BitVec.ofNat 64 (p.cntA p.b (p.s - uu)) →
      u.getReg .x5 = BitVec.ofNat 64 (p.splA uu) → u.getReg .x6 = BitVec.ofNat 64 uu →
      u.getReg .x17 = BitVec.ofNat 64 p.hi →
      u.getReg .x30 = BitVec.ofNat 64 (p.Hs uu) → u.getReg .x31 = BitVec.ofNat 64 (p.Hs uu / 2 ^ 64) →
      Done p u (p.b + 1) 0 → SDone p u uu →
      ∃ v, Steps image u (15 * k) (21 * k) v ∧ v.pc = D + BitVec.ofNat 64 (4 * 97) ∧
        Done p v (p.b + 1) 0 ∧ SDone p v (p.hi + 1) ∧
        RegsPreserved [.x5, .x6, .x7, .x19, .x20, .x28, .x29, .x30, .x31] u v ∧
        MemEqOutside [(p.SB, p.EN)] u v := by
  have hE := hp.EN2; have hSE := SB_le_EN p; have hCB8 := hp.CB8; have hU2 := hp.U2
  have hCB1 := hp.CB1; have hhis := hp.his; have hslo := hp.slo; have hhiU := hp.hiU; have hba := hp.ab
  have hSB8 : p.SB % 8 = 0 := by unfold LP.SB; omega
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro uu u huk _ hlo hpc h19 h20 h5 h6 h17 h30 h31 hdone hsd
    have huhi : uu ≤ p.hi := by omega
    have huU : uu ≤ p.U := by omega
    have hsu : p.s - uu ≤ p.U := by omega
    have hA1 := cntA_bound hp hba huU
    have hA2 := cntA_bound hp le_rfl hsu
    have hsp := splA_bound hp hlo huhi
    have hx := hdone p.a uu hba huU (Or.inl (by omega))
    have hy := hdone p.b (p.s - uu) le_rfl hsu (Or.inl (by omega))
    unfold CntOK at hx hy
    have hA2_8 : 8 ≤ p.cntA p.b (p.s - uu) := by unfold LP.cntA; omega
    obtain ⟨v1, hst1, hpc1, hw0, hw1, h30a, h31a, h5a, h19a, h20a, h6a, hreg1, hmeo1⟩ :=
      db_LS hcode u hpc (p.cntA p.a uu) (p.cntA p.b (p.s - uu)) (p.splA uu) uu p.hi (p.Hs uu)
        (cnt p.w p.a uu) (cnt p.w p.b (p.s - uu))
        (by omega) (by unfold LP.cntA; omega) (by omega) (by unfold LP.cntA; omega) hA2_8
        (by omega) (by unfold LP.splA; omega) (by omega) (by omega)
        (hp.cnt64 _ hba _) (hp.cnt64 _ le_rfl _)
        h19 h20 h5 h6 h17 h30 h31 hx hy
    have hHs : p.Hs uu + cnt p.w p.a uu * cnt p.w p.b (p.s - uu) = p.Hs (uu + 1) := by
      unfold LP.Hs
      rw [psum_succ, show splitTerm (cnt p.w) p.a p.b p.s uu = cnt p.w p.a uu * cnt p.w p.b (p.s - uu) from
        if_pos (by omega)]
    rw [hHs] at hw0 hw1 h30a h31a
    have hsd1 : SDone p v1 (uu + 1) := by
      intro u' h1 h2
      by_cases hu' : u' = uu
      · subst hu'; exact ⟨hw0, hw1⟩
      · obtain ⟨e0, e1⟩ := hsd u' h1 (by omega)
        have hb' := splA_bound hp h1 (show u' ≤ p.hi by omega)
        have hlt : p.splA u' + 16 ≤ p.splA uu := by unfold LP.splA; omega
        refine ⟨?_, ?_⟩
        · rw [hmeo1 _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact e0
        · rw [hmeo1 _ (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact e1
    have hdone1 : Done p v1 (p.b + 1) 0 := hdone.of_memEqOutside hp hmeo1 (Or.inl hsp.1)
    have hfr1 : MemEqOutside [(p.SB, p.EN)] u v1 := fun a ha => by
      have h0 := ha (p.SB, p.EN) (by simp)
      exact hmeo1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
    by_cases hlast : uu + 1 ≤ p.hi
    · rw [if_pos hlast] at hpc1
      obtain ⟨v, hst, hpcv, hdv, hsdv, hregv, hmemv⟩ :=
        ih (uu + 1) v1 (by omega) (by omega) (by omega) hpc1
          (by rw [h19a, show p.cntA p.a uu + 8 = p.cntA p.a (uu + 1) by unfold LP.cntA; ring])
          (by rw [h20a, show p.cntA p.b (p.s - uu) - 8 = p.cntA p.b (p.s - (uu + 1)) by
                unfold LP.cntA; omega])
          (by rw [h5a, show p.splA uu + 16 = p.splA (uu + 1) by unfold LP.splA; omega])
          h6a (by rw [hreg1 .x17 (by decide), h17]) h30a h31a hdone1 hsd1
      exact ⟨v, Steps.of_eq (hst1.trans hst) (by ring) (by ring), hpcv, hdv, hsdv,
        hreg1.trans hregv (by decide) (by decide), hfr1.trans hmemv⟩
    · rw [if_neg hlast] at hpc1
      have hk0 : k = 0 := by omega
      subst hk0
      have he : uu + 1 = p.hi + 1 := by omega
      exact ⟨v1, Steps.of_eq hst1 rfl rfl, hpc1, hdone1, by rw [← he]; exact hsd1, hreg1, hfr1⟩

/-- Step and cycle bounds of one `dense_layer` call (from word 41 through its `ret`). -/
def layerSteps (p : LP) : Nat :=
  4 + 5 * (p.U + 1) + 1 + p.b * (3 + (p.U + 1) * (11 + 5 * p.w)) + 12 + 15 * (p.hi + 1 - p.lo) + 1
def layerCycles (p : LP) : Nat :=
  4 + 5 * (p.U + 1) + 1 + p.b * (3 + (p.U + 1) * (14 + 5 * p.w)) + 18 + 21 * (p.hi + 1 - p.lo) + 1

/-- A layer's tables are complete. -/
def LayerOK (p : LP) (t : MachineState) : Prop := Done p t (p.b + 1) 0 ∧ SDone p t (p.hi + 1)

/-- One `dense_layer` call: from word 41 with the parameters in `a0` to `a7`, through `ret`. -/
theorem db_layer (p : LP) (hp : p.Ok) (u : MachineState) (hpc : u.pc = D + BitVec.ofNat 64 (4 * 41))
    (h10 : u.getReg .x10 = BitVec.ofNat 64 p.CB) (h11 : u.getReg .x11 = BitVec.ofNat 64 p.w)
    (h12 : u.getReg .x12 = BitVec.ofNat 64 p.b) (h13 : u.getReg .x13 = BitVec.ofNat 64 p.U)
    (h14 : u.getReg .x14 = BitVec.ofNat 64 p.a) (h15 : u.getReg .x15 = BitVec.ofNat 64 p.s)
    (h16 : u.getReg .x16 = BitVec.ofNat 64 p.lo) (h17 : u.getReg .x17 = BitVec.ofNat 64 p.hi) :
    ∃ v n c, Steps image u n c v ∧ n ≤ layerSteps p ∧ c ≤ layerCycles p ∧
      v.pc = (u.getReg .x1 &&& ~~~1#64) ∧ LayerOK p v ∧
      RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28, .x29, .x30, .x31] u v ∧
      MemEqOutside [(p.CB, p.EN)] u v := by
  have hE := hp.EN2; have hSE := SB_le_EN p; have hU2 := hp.U2; have hb2 := hp.b2; have hw2 := hp.w2
  have hCB1 := hp.CB1; have hCB8 := hp.CB8; have hlohi := hp.lohi; have hhis := hp.his; have hs2 := hp.s2
  have hCS : p.CB ≤ p.SB := by unfold LP.SB; omega
  obtain ⟨v1, hst1, hpc1, h18a, h5a, h6a, hreg1, hmem1⟩ :=
    db_Pre hcode u hpc p.CB p.U (by omega) (by omega) h10 h13
  obtain ⟨v2, hst2, hpc2, h5b, hdone2, hreg2, hmeo2⟩ :=
    db_l0_loop hcode p hp (p.U + 1) 0 v1 (by omega) (by omega) hpc1
      (by rw [h5a]; congr 1) h6a (by rw [hreg1 .x13 (by decide), h13]) (Done.zero p v1)
  obtain ⟨v3, hst3, hpc3, h28c, hreg3, hmem3⟩ := db_I hcode v2 hpc2
  have hreg13 : RegsPreserved [.x5, .x6, .x7, .x18, .x28] u v3 :=
    (hreg1.trans (c := [.x5, .x6, .x7, .x18, .x28]) hreg2 (by decide) (by decide)).trans hreg3
      (by decide) (by decide)
  obtain ⟨v4, n4, c4, hst4, hn4, hc4, hpc4, h5d, hdone4, hreg4, hmeo4⟩ :=
    db_lr_loop hcode p hp p.b 1 v3 (by omega) hp.b1 le_rfl hpc3
      (by rw [hreg3 .x5 (by decide), h5b]) h28c
      (by rw [hreg13 .x11 (by decide), h11]) (by rw [hreg13 .x12 (by decide), h12])
      (by rw [hreg13 .x13 (by decide), h13])
      (by rw [hreg3 .x18 (by decide), hreg2 .x18 (by decide), h18a])
      (hdone2.of_memEq hmem3)
  have hreg14 : RegsPreserved [.x5, .x6, .x7, .x18, .x28, .x29, .x30, .x31] u v4 :=
    hreg13.trans hreg4 (by decide) (by decide)
  have h18d : v4.getReg .x18 = BitVec.ofNat 64 (8 * (p.U + 1)) := by
    rw [hreg4 .x18 (by decide), hreg3 .x18 (by decide), hreg2 .x18 (by decide), h18a]
  have hRb : 8 * (p.U + 1) * p.b ≤ 8 * 4096 * 4096 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨v5, hst5, hpc5, h19e, h20e, h30e, h31e, h6e, hreg5, hmem5⟩ :=
    db_SS hcode v4 hpc4 p.CB (8 * (p.U + 1)) p.a p.b p.s p.lo (by omega) (by omega) (by omega) hp.ab h18d
      (by rw [hreg14 .x14 (by decide), h14]) (by rw [hreg14 .x10 (by decide), h10])
      (by rw [hreg14 .x16 (by decide), h16]) (by rw [hreg14 .x12 (by decide), h12])
      (by rw [hreg14 .x15 (by decide), h15])
  have hreg15 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28, .x29, .x30, .x31] u v5 :=
    hreg14.trans hreg5 (by decide) (by decide)
  have hH0 : p.Hs p.lo = 0 := by unfold LP.Hs; rw [hp.loeq]; exact split_psum_lo _ _ _ _
  obtain ⟨v6, hst6, hpc6, hdone6, hsd6, hreg6, hmeo6⟩ :=
    db_ls_loop hcode p hp (p.hi + 1 - p.lo) p.lo v5 (by omega) (by omega) le_rfl hpc5
      (by rw [h19e]; congr 1; unfold LP.cntA; ring)
      (by rw [h20e]; congr 1; unfold LP.cntA; ring)
      (by rw [hreg5 .x5 (by decide), h5d]; congr 1; unfold LP.cntA LP.splA LP.SB; simp)
      h6e (by rw [hreg15 .x17 (by decide), h17]) (by rw [h30e, hH0]) (by rw [h31e, hH0, Nat.zero_div])
      (hdone4.of_memEq hmem5) (fun _ _ h2 => absurd h2 (by omega))
  have hreg16 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28, .x29, .x30, .x31] u v6 :=
    hreg15.trans hreg6 (by decide) (by decide)
  have hf : fetch image v6 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode 97 0x00008067#32 rfl v6 hpc6]; rfl
  have hst7 := Steps.of_jalr0 hf
  have hfr : MemEqOutside [(p.CB, p.EN)] u v6 := fun a ha => by
    have h0 := ha (p.CB, p.EN) (by simp)
    rw [hmeo6 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega), hmem5,
      hmeo4 a ha, hmem3, hmeo2 a ha, hmem1]
  refine ⟨_, 4 + 5 * (p.U + 1) + 1 + n4 + 12 + 15 * (p.hi + 1 - p.lo) + 1,
    4 + 5 * (p.U + 1) + 1 + c4 + 18 + 21 * (p.hi + 1 - p.lo) + 1,
    (((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7, ?_, ?_, ?_,
    ⟨hdone6.of_memEq (fun a => MachineState.getMem_setPC ..), hsd6.of_memEq (fun a => MachineState.getMem_setPC ..)⟩,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hreg16 r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact hfr a ha⟩
  · unfold layerSteps; omega
  · unfold layerCycles; omega
  · show v6.getReg .x1 &&& ~~~1#64 = u.getReg .x1 &&& ~~~1#64
    rw [hreg16 .x1 (by decide)]

end loops

/-! ### The four layers and the routine -/

/-- The four layers' parameters, as the routine's immediates hold them. -/
def lpOf : Fin 4 → LP
  | 0 => ⟨0xfc70f0, 36, 12, 420, 11, 446, 26, 385⟩
  | 1 => ⟨0xfd3278, 42, 11, 451, 11, 494, 43, 451⟩
  | 2 => ⟨0xfdf588, 51, 11, 550, 10, 588, 38, 500⟩
  | 3 => ⟨0xfee118, 69, 10, 680, 10, 847, 167, 680⟩

theorem lpOf_CB (l : Fin 4) : (lpOf l).CB = denseCountBase l := by fin_cases l <;> decide
theorem lpOf_w (l : Fin 4) : (lpOf l).w = htW l := by fin_cases l <;> decide
theorem lpOf_b (l : Fin 4) : (lpOf l).b = denseB l := by fin_cases l <;> decide
theorem lpOf_U (l : Fin 4) : (lpOf l).U = denseU l := by fin_cases l <;> decide
theorem lpOf_a (l : Fin 4) : (lpOf l).a = denseA l := by fin_cases l <;> decide
theorem lpOf_s (l : Fin 4) : (lpOf l).s = htTargetSum l := by fin_cases l <;> decide
theorem lpOf_lo (l : Fin 4) : (lpOf l).lo = splitLo l := by fin_cases l <;> decide
theorem lpOf_hi (l : Fin 4) : (lpOf l).hi = splitHi l := by fin_cases l <;> decide

theorem lpOf_ok (l : Fin 4) : (lpOf l).Ok := by
  have hc : ∀ i, i ≤ (lpOf l).b → ∀ j, cnt (lpOf l).w i j < 2 ^ 64 := by
    rw [lpOf_b, lpOf_w]; exact fun i hi j => cnt_lt_pow64 l hi j
  fin_cases l <;> (constructor <;> first | decide | exact hc)

/-- Layer `l`'s tables end where layer `l + 1`'s start, and the last ends at `DENSE_HI`. -/
theorem lpOf_chain : (lpOf 0).EN = (lpOf 1).CB ∧ (lpOf 1).EN = (lpOf 2).CB ∧ (lpOf 2).EN = (lpOf 3).CB ∧
    (lpOf 3).EN ≤ DENSE_HI ∧ DENSE_LO = (lpOf 0).CB := by decide

theorem LayerOK.of_memEqOutside {p : LP} (hp : p.Ok) {t t' : MachineState} {c e : Nat} (h : LayerOK p t)
    (hm : MemEqOutside [(c, e)] t t') (hce : p.EN ≤ c ∨ e ≤ p.CB) : LayerOK p t' := by
  have hSE := SB_le_EN p
  have hCS : p.CB ≤ p.SB := by unfold LP.SB; omega
  refine ⟨h.1.of_memEqOutside hp hm (by omega), h.2.of_memEqOutside hp hm (by omega) le_rfl⟩

theorem LayerOK.of_memEq {p : LP} {t t' : MachineState} (h : LayerOK p t)
    (hm : ∀ a, t'.getMem a = t.getMem a) : LayerOK p t' := ⟨h.1.of_memEq hm, h.2.of_memEq hm⟩

theorem denseAt_of_layers (t : MachineState) (h : ∀ l, LayerOK (lpOf l) t) : DenseAt t := by
  intro l
  obtain ⟨hd, hs⟩ := h l
  have hSB : (lpOf l).SB = denseSplitBase l := by
    unfold LP.SB; rw [lpOf_CB, lpOf_U, lpOf_b]; exact denseCount_end l
  refine ⟨fun i j hi hj => ?_, fun u h1 h2 => ?_⟩
  · have := hd i j (by rw [lpOf_b]; exact hi) (by rw [lpOf_U]; exact hj) (Or.inl (by rw [lpOf_b]; omega))
    unfold CntOK LP.cntA at this
    rw [lpOf_CB, lpOf_U, lpOf_w] at this
    exact this
  · obtain ⟨e1, e2⟩ := hs u (by rw [lpOf_lo]; exact h1) (by rw [lpOf_hi]; omega)
    unfold LP.splA LP.Hs at e1 e2
    rw [hSB, lpOf_lo, lpOf_w, lpOf_a, lpOf_b, lpOf_s] at e1 e2
    exact ⟨e1, e2⟩

/-! ### The routine at `SG_PC_dense_build` in the sign image -/

/-- The parameter registers of a layer. -/
def ParamRegs (p : LP) (v : MachineState) : Prop :=
  v.getReg .x10 = BitVec.ofNat 64 p.CB ∧ v.getReg .x11 = BitVec.ofNat 64 p.w ∧
  v.getReg .x12 = BitVec.ofNat 64 p.b ∧ v.getReg .x13 = BitVec.ofNat 64 p.U ∧
  v.getReg .x14 = BitVec.ofNat 64 p.a ∧ v.getReg .x15 = BitVec.ofNat 64 p.s ∧
  v.getReg .x16 = BitVec.ofNat 64 p.lo ∧ v.getReg .x17 = BitVec.ofNat 64 p.hi

/-- The registers `dense_build` may change. -/
abbrev dbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x28, .x29, .x30, .x31]

theorem jal0_getReg (t : MachineState) (v p : Word) (r : Reg) :
    ((t.setReg .x0 v).setPC p).getReg r = t.getReg r := by
  rw [MachineState.getReg_setPC]; rfl

theorem jal0_getMem (t : MachineState) (v p a : Word) :
    ((t.setReg .x0 v).setPC p).getMem a = t.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem db_P0 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 0)) :
    ∃ v, Steps signImage u 9 9 v ∧ v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 9) ∧
      ParamRegs (lpOf 0) v ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymP0 dbIndepP0 (dbCode codeAt_SG_dense_build 0 9 (by decide)) u hpc
    (by simp [Result.obligs, dbSymP0.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [SymState.toState_getReg, dbSymP0.res, RegFile.get, E.eval, BinOp.eval]) <;>
      first | rfl | decide

theorem db_J0 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 9)) :
    Steps signImage u 1 1 ((u.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 10))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := by
  have hf : fetch signImage u = some (.base (.JAL .x1 128#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_dense_build 9 _ rfl u hpc]; rfl
  have h := Steps.of_jal_ra hf
  have e1 : u.pc + 4#64 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 10) := by rw [hpc]; decide
  have e2 : u.pc + signExtend21 128#21 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 41) := by rw [hpc]; decide
  rwa [e1, e2] at h

/-- Layer 0: its parameters, `jal ra, dense_layer`, the layer. -/
theorem db_round0 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 0)) :
    ∃ v n c, Steps signImage u n c v ∧ n ≤ 10 + layerSteps (lpOf 0) ∧ c ≤ 10 + layerCycles (lpOf 0) ∧
      v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 10) ∧ LayerOK (lpOf 0) v ∧
      RegsPreserved dbClob u v ∧ MemEqOutside [((lpOf 0).CB, (lpOf 0).EN)] u v := by
  obtain ⟨v1, hst1, hpc1, ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩, hreg1, hmem1⟩ := db_P0 u hpc
  have hst2 := db_J0 v1 hpc1
  obtain ⟨v, n, c, hst3, hn, hc, hpcv, hok, hreg3, hmeo3⟩ :=
    db_layer codeAt_SG_dense_build (lpOf 0) (lpOf_ok 0)
      ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 10))).setPC
        (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) rfl
      (by rw [jal_getReg_ne _ _ _ (by decide), h10]) (by rw [jal_getReg_ne _ _ _ (by decide), h11])
      (by rw [jal_getReg_ne _ _ _ (by decide), h12]) (by rw [jal_getReg_ne _ _ _ (by decide), h13])
      (by rw [jal_getReg_ne _ _ _ (by decide), h14]) (by rw [jal_getReg_ne _ _ _ (by decide), h15])
      (by rw [jal_getReg_ne _ _ _ (by decide), h16]) (by rw [jal_getReg_ne _ _ _ (by decide), h17])
  have hJ : RegsPreserved [.x1] v1 ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 10))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := fun r hr =>
    jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; simp))
  refine ⟨v, 9 + 1 + n, 9 + 1 + c, (hst1.trans hst2).trans hst3, by omega, by omega, ?_, hok,
    (hreg1.trans (c := dbClob) hJ (by decide) (by decide)).trans hreg3 (by decide) (by decide),
    fun a ha => by rw [hmeo3 a ha, jal_getMem, hmem1]⟩
  rw [hpcv, jal_getReg_x1]; decide

theorem db_P1 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 10)) :
    ∃ v, Steps signImage u 9 9 v ∧ v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 19) ∧
      ParamRegs (lpOf 1) v ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymP1 dbIndepP1 (dbCode codeAt_SG_dense_build 10 9 (by decide)) u hpc
    (by simp [Result.obligs, dbSymP1.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [SymState.toState_getReg, dbSymP1.res, RegFile.get, E.eval, BinOp.eval]) <;>
      first | rfl | decide

theorem db_J1 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 19)) :
    Steps signImage u 1 1 ((u.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 20))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := by
  have hf : fetch signImage u = some (.base (.JAL .x1 88#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_dense_build 19 _ rfl u hpc]; rfl
  have h := Steps.of_jal_ra hf
  have e1 : u.pc + 4#64 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 20) := by rw [hpc]; decide
  have e2 : u.pc + signExtend21 88#21 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 41) := by rw [hpc]; decide
  rwa [e1, e2] at h

/-- Layer 1: its parameters, `jal ra, dense_layer`, the layer. -/
theorem db_round1 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 10)) :
    ∃ v n c, Steps signImage u n c v ∧ n ≤ 10 + layerSteps (lpOf 1) ∧ c ≤ 10 + layerCycles (lpOf 1) ∧
      v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 20) ∧ LayerOK (lpOf 1) v ∧
      RegsPreserved dbClob u v ∧ MemEqOutside [((lpOf 1).CB, (lpOf 1).EN)] u v := by
  obtain ⟨v1, hst1, hpc1, ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩, hreg1, hmem1⟩ := db_P1 u hpc
  have hst2 := db_J1 v1 hpc1
  obtain ⟨v, n, c, hst3, hn, hc, hpcv, hok, hreg3, hmeo3⟩ :=
    db_layer codeAt_SG_dense_build (lpOf 1) (lpOf_ok 1)
      ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 20))).setPC
        (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) rfl
      (by rw [jal_getReg_ne _ _ _ (by decide), h10]) (by rw [jal_getReg_ne _ _ _ (by decide), h11])
      (by rw [jal_getReg_ne _ _ _ (by decide), h12]) (by rw [jal_getReg_ne _ _ _ (by decide), h13])
      (by rw [jal_getReg_ne _ _ _ (by decide), h14]) (by rw [jal_getReg_ne _ _ _ (by decide), h15])
      (by rw [jal_getReg_ne _ _ _ (by decide), h16]) (by rw [jal_getReg_ne _ _ _ (by decide), h17])
  have hJ : RegsPreserved [.x1] v1 ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 20))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := fun r hr =>
    jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; simp))
  refine ⟨v, 9 + 1 + n, 9 + 1 + c, (hst1.trans hst2).trans hst3, by omega, by omega, ?_, hok,
    (hreg1.trans (c := dbClob) hJ (by decide) (by decide)).trans hreg3 (by decide) (by decide),
    fun a ha => by rw [hmeo3 a ha, jal_getMem, hmem1]⟩
  rw [hpcv, jal_getReg_x1]; decide

theorem db_P2 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 20)) :
    ∃ v, Steps signImage u 9 9 v ∧ v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 29) ∧
      ParamRegs (lpOf 2) v ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymP2 dbIndepP2 (dbCode codeAt_SG_dense_build 20 9 (by decide)) u hpc
    (by simp [Result.obligs, dbSymP2.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [SymState.toState_getReg, dbSymP2.res, RegFile.get, E.eval, BinOp.eval]) <;>
      first | rfl | decide

theorem db_J2 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 29)) :
    Steps signImage u 1 1 ((u.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 30))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := by
  have hf : fetch signImage u = some (.base (.JAL .x1 48#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_dense_build 29 _ rfl u hpc]; rfl
  have h := Steps.of_jal_ra hf
  have e1 : u.pc + 4#64 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 30) := by rw [hpc]; decide
  have e2 : u.pc + signExtend21 48#21 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 41) := by rw [hpc]; decide
  rwa [e1, e2] at h

/-- Layer 2: its parameters, `jal ra, dense_layer`, the layer. -/
theorem db_round2 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 20)) :
    ∃ v n c, Steps signImage u n c v ∧ n ≤ 10 + layerSteps (lpOf 2) ∧ c ≤ 10 + layerCycles (lpOf 2) ∧
      v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 30) ∧ LayerOK (lpOf 2) v ∧
      RegsPreserved dbClob u v ∧ MemEqOutside [((lpOf 2).CB, (lpOf 2).EN)] u v := by
  obtain ⟨v1, hst1, hpc1, ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩, hreg1, hmem1⟩ := db_P2 u hpc
  have hst2 := db_J2 v1 hpc1
  obtain ⟨v, n, c, hst3, hn, hc, hpcv, hok, hreg3, hmeo3⟩ :=
    db_layer codeAt_SG_dense_build (lpOf 2) (lpOf_ok 2)
      ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 30))).setPC
        (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) rfl
      (by rw [jal_getReg_ne _ _ _ (by decide), h10]) (by rw [jal_getReg_ne _ _ _ (by decide), h11])
      (by rw [jal_getReg_ne _ _ _ (by decide), h12]) (by rw [jal_getReg_ne _ _ _ (by decide), h13])
      (by rw [jal_getReg_ne _ _ _ (by decide), h14]) (by rw [jal_getReg_ne _ _ _ (by decide), h15])
      (by rw [jal_getReg_ne _ _ _ (by decide), h16]) (by rw [jal_getReg_ne _ _ _ (by decide), h17])
  have hJ : RegsPreserved [.x1] v1 ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 30))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := fun r hr =>
    jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; simp))
  refine ⟨v, 9 + 1 + n, 9 + 1 + c, (hst1.trans hst2).trans hst3, by omega, by omega, ?_, hok,
    (hreg1.trans (c := dbClob) hJ (by decide) (by decide)).trans hreg3 (by decide) (by decide),
    fun a ha => by rw [hmeo3 a ha, jal_getMem, hmem1]⟩
  rw [hpcv, jal_getReg_x1]; decide

theorem db_P3 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 30)) :
    ∃ v, Steps signImage u 9 9 v ∧ v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 39) ∧
      ParamRegs (lpOf 3) v ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc dbSymP3 dbIndepP3 (dbCode codeAt_SG_dense_build 30 9 (by decide)) u hpc
    (by simp [Result.obligs, dbSymP3.res, Oblig.all])
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, dbSymP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [SymState.toState_getReg, dbSymP3.res, RegFile.get, E.eval, BinOp.eval]) <;>
      first | rfl | decide

theorem db_J3 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 39)) :
    Steps signImage u 1 1 ((u.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 40))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := by
  have hf : fetch signImage u = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_dense_build 39 _ rfl u hpc]; rfl
  have h := Steps.of_jal_ra hf
  have e1 : u.pc + 4#64 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 40) := by rw [hpc]; decide
  have e2 : u.pc + signExtend21 8#21 = SG_PC_dense_build + BitVec.ofNat 64 (4 * 41) := by rw [hpc]; decide
  rwa [e1, e2] at h

/-- Layer 3: its parameters, `jal ra, dense_layer`, the layer. -/
theorem db_round3 (u : MachineState) (hpc : u.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 30)) :
    ∃ v n c, Steps signImage u n c v ∧ n ≤ 10 + layerSteps (lpOf 3) ∧ c ≤ 10 + layerCycles (lpOf 3) ∧
      v.pc = SG_PC_dense_build + BitVec.ofNat 64 (4 * 40) ∧ LayerOK (lpOf 3) v ∧
      RegsPreserved dbClob u v ∧ MemEqOutside [((lpOf 3).CB, (lpOf 3).EN)] u v := by
  obtain ⟨v1, hst1, hpc1, ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩, hreg1, hmem1⟩ := db_P3 u hpc
  have hst2 := db_J3 v1 hpc1
  obtain ⟨v, n, c, hst3, hn, hc, hpcv, hok, hreg3, hmeo3⟩ :=
    db_layer codeAt_SG_dense_build (lpOf 3) (lpOf_ok 3)
      ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 40))).setPC
        (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) rfl
      (by rw [jal_getReg_ne _ _ _ (by decide), h10]) (by rw [jal_getReg_ne _ _ _ (by decide), h11])
      (by rw [jal_getReg_ne _ _ _ (by decide), h12]) (by rw [jal_getReg_ne _ _ _ (by decide), h13])
      (by rw [jal_getReg_ne _ _ _ (by decide), h14]) (by rw [jal_getReg_ne _ _ _ (by decide), h15])
      (by rw [jal_getReg_ne _ _ _ (by decide), h16]) (by rw [jal_getReg_ne _ _ _ (by decide), h17])
  have hJ : RegsPreserved [.x1] v1 ((v1.setReg .x1 (SG_PC_dense_build + BitVec.ofNat 64 (4 * 40))).setPC
      (SG_PC_dense_build + BitVec.ofNat 64 (4 * 41))) := fun r hr =>
    jal_getReg_ne _ _ _ (fun h => hr (by rw [h]; simp))
  refine ⟨v, 9 + 1 + n, 9 + 1 + c, (hst1.trans hst2).trans hst3, by omega, by omega, ?_, hok,
    (hreg1.trans (c := dbClob) hJ (by decide) (by decide)).trans hreg3 (by decide) (by decide),
    fun a ha => by rw [hmeo3 a ha, jal_getMem, hmem1]⟩
  rw [hpcv, jal_getReg_x1]; decide

/-- `dense_build`: from `SG_PC_dense_build` in the sign image, the four layers' count and split tables are written
in `[DENSE_LO, DENSE_HI)` (`DenseAt`) and the routine tail-jumps to `gc_tb`; no memory outside the tables and no register
outside `dbClob` changes. At most 6,200,000 instructions and 6,300,000 cycles. -/
theorem dense_build_spec (s : MachineState) (hpc : s.pc = SG_PC_dense_build) :
    ∃ t n c, Steps signImage s n c t ∧ n ≤ 6200000 ∧ c ≤ 6300000 ∧ t.pc = SG_PC_gc_tb ∧
      RegsPreserved dbClob s t ∧ MemEqOutside [(DENSE_LO, DENSE_HI)] s t ∧ DenseAt t := by
  have ok0 := lpOf_ok 0; have ok1 := lpOf_ok 1; have ok2 := lpOf_ok 2; have ok3 := lpOf_ok 3
  obtain ⟨hc01, hc12, hc23, hc3, hc0⟩ := lpOf_chain
  have hCE : ∀ l, (lpOf l).CB ≤ (lpOf l).EN := fun l => by
    have := SB_le_EN (lpOf l); unfold LP.SB at this; omega
  have hce0 := hCE 0; have hce1 := hCE 1; have hce2 := hCE 2; have hce3 := hCE 3
  obtain ⟨t0, n0, c0, hs0, hn0, hcy0, hp0, hok0, hr0, hm0⟩ := db_round0 s (by rw [hpc]; decide)
  obtain ⟨t1, n1, c1, hs1, hn1, hcy1, hp1, hok1, hr1, hm1⟩ := db_round1 t0 hp0
  obtain ⟨t2, n2, c2, hs2, hn2, hcy2, hp2, hok2, hr2, hm2⟩ := db_round2 t1 hp1
  obtain ⟨t3, n3, c3, hs3, hn3, hcy3, hp3, hok3, hr3, hm3⟩ := db_round3 t2 hp2
  have hf : fetch signImage t3 = some (.base (.JAL .x0 2095744#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_dense_build 40 _ rfl t3 hp3]; rfl
  have hs4 := Steps.of_jal_x hf
  have hL : 10 + layerSteps (lpOf 0) + (10 + layerSteps (lpOf 1)) + (10 + layerSteps (lpOf 2)) +
      (10 + layerSteps (lpOf 3)) + 1 ≤ 6200000 := by decide
  have hC : 10 + layerCycles (lpOf 0) + (10 + layerCycles (lpOf 1)) + (10 + layerCycles (lpOf 2)) +
      (10 + layerCycles (lpOf 3)) + 1 ≤ 6300000 := by decide
  have hok0' : LayerOK (lpOf 0) t3 :=
    ((hok0.of_memEqOutside ok0 hm1 (Or.inl (by omega))).of_memEqOutside ok0 hm2 (Or.inl (by omega))).of_memEqOutside
      ok0 hm3 (Or.inl (by omega))
  have hok1' : LayerOK (lpOf 1) t3 :=
    (hok1.of_memEqOutside ok1 hm2 (Or.inl (by omega))).of_memEqOutside ok1 hm3 (Or.inl (by omega))
  have hok2' : LayerOK (lpOf 2) t3 := hok2.of_memEqOutside ok2 hm3 (Or.inl (by omega))
  refine ⟨_, n0 + n1 + n2 + n3 + 1, c0 + c1 + c2 + c3 + 1, (((hs0.trans hs1).trans hs2).trans hs3).trans hs4,
    by omega, by omega, ?_, ?_, ?_, ?_⟩
  · show t3.pc + signExtend21 2095744#21 = SG_PC_gc_tb
    rw [hp3]; decide
  · intro r hr
    rw [jal0_getReg, hr3 r hr, hr2 r hr, hr1 r hr, hr0 r hr]
  · intro a ha
    have h0 := ha (DENSE_LO, DENSE_HI) (by simp)
    have hx : ∀ c e, (c = (lpOf 0).CB ∧ e = (lpOf 0).EN) ∨ (c = (lpOf 1).CB ∧ e = (lpOf 1).EN) ∨
        (c = (lpOf 2).CB ∧ e = (lpOf 2).EN) ∨ (c = (lpOf 3).CB ∧ e = (lpOf 3).EN) →
        ∀ rng ∈ [(c, e)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro c e hce rng hrng
      simp only [List.mem_singleton] at hrng; subst hrng
      dsimp only
      omega
    rw [jal0_getMem, hm3 a (hx _ _ (by simp)), hm2 a (hx _ _ (by simp)), hm1 a (hx _ _ (by simp)),
      hm0 a (hx _ _ (by simp))]
  · apply denseAt_of_layers
    intro l
    refine LayerOK.of_memEq ?_ (fun a => jal0_getMem _ _ _ a)
    fin_cases l
    · exact hok0'
    · exact hok1'
    · exact hok2'
    · exact hok3

end ShrincsGolfCandidate.F5d.DenseBuild
