import ShrincsGolfCandidate.RiscvPrograms

/-!
# RV64I Refinement Proof for `keygen`

Proves that `submission.run .keygen sk` refines `Spec.keygenSpec sk` with:
- Exact output equivalence (`(fun r => r.output) <$> submission.run .keygen sk = some <$> keygenSpec sk`)
- Exact compression count equality (`(evalWithAnswerFn hash (submission.run .keygen sk)).compressions = evalBlocks hash (keygenSpec sk)`)
- Universal termination (`(evalWithAnswerFn hash (submission.run .keygen sk)).cycles < CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.RiscvKeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.RiscvAsm
  ShrincsGolfCandidate.RiscvHoare ShrincsGolfCandidate.RiscvStep
  ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2
  ShrincsGolfCandidate.RiscvPrograms

/-! ### Helper: `wotsDigit 0 j = 0` and `qXmssNode` pair-query bridge -/

private theorem wotsDigit_zero (j : Nat) : wotsDigit 0 j = 0 := by
  unfold wotsDigit; simp

theorem qXmssNode_hdr_bridge (layer tree : Nat) (hl : layer < 256) (ht : tree < 2 ^ 64) :
    ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((BitVec.ofNat 64 (11 + layer * 256) ||| (BitVec.ofNat 64 lvl <<< 16)) |||
        (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      qXmssNode layer tree lvl ix l r := by
  intro lvl ix l r _ hlvl hix
  unfold qXmssNode
  congr 1
  rw [hdr0_eq_or 11 layer lvl ix (by decide) hl (by omega) hix]
  have h11_eq : BitVec.ofNat 64 (11 + layer * 256) = BitVec.ofNat 64 11 ||| (BitVec.ofNat 64 layer <<< 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h1 : (11 + layer * 256) / 2 ^ i = 11 / 2 ^ i + layer * 2 ^ (8 - i) := by
        have : (256 : Nat) = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
        rw [this, ← Nat.mul_assoc, Nat.mul_comm layer (2 ^ i), Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      rw [Nat.testBit_eq_decide_div_mod_eq, h1]
      obtain ⟨m, hm⟩ : 2 ∣ layer * 2 ^ (8 - i) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      rw [hm, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
      simp [h8]
    · have h2 : (11 + layer * 256) / 2 ^ i = layer / 2 ^ (i - 8) := by
        have : 2 ^ i = 256 * 2 ^ (i - 8) := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, show 8 + (i - 8) = i by omega]
        rw [this, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
          show 11 / 256 = 0 by decide, Nat.zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, h2, ← Nat.testBit_eq_decide_div_mod_eq]
      have h11_0 : (11 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 11 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h8, h11_0, show i - 8 < 64 by omega]
  rw [h11_eq]

/-! ### Initial State Lemmas for `keygen` -/

private theorem initialState_keygen_sk (sk : SecretKey) :
    let s0 := initialState submission .keygen sk
    s0.pc = 0x1000#64 ∧
    s0.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
    s0.getMem 0x0#64 = wordOf256 sk 0 ∧
    s0.getMem 0x8#64 = wordOf256 sk 1 ∧
    s0.getMem 0x10#64 = wordOf256 sk 2 ∧
    s0.getMem 0x18#64 = wordOf256 sk 3 := by
  dsimp only [initialState, submission, candidateLayout, inputBuffers, List.foldl]
  rw [dataBase_keygen]
  have hnil : Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 MEMORY_BYTES) keygenImage.data =
      Riscv.initialMachine := by simp [keygenImage, assemble]
  rw [hnil]
  refine ⟨by simp [Riscv.initialMachine], by simp [MachineState.getReg_setReg_eq], ?_, ?_, ?_, ?_⟩
  · simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 0 (by decide) (by decide)
  · simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 1 (by decide) (by decide)
  · simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 2 (by decide) (by decide)
  · simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 3 (by decide) (by decide)

/-! ### Keygen 128-Leaf Loop (`[7]..[12]`) -/

def KG_LEAF_STEPS : Nat := 1 + WLG_MAX_STEPS + 5
def KG_LEAF_CYCS  : Nat := 1 + WLG_MAX_CYCS + 5

private theorem keygen_leaf_loop (sk : SecretKey) :
    ∀ (rem idx : Nat) (_hrem : 0 < rem) (_hsum : idx + rem = 128)
      (leaves : Fin (2 ^ layerHp 4) → Node) (wsig : Fin WOTS_LEN → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg rS3 = 4#64 →
      s.getReg rS4 = 0#64 →
      s.getReg rS5 = BitVec.ofNat 64 idx →
      s.getReg rS6 = 0#64 →
      s.getReg rS7 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
      s.getReg rS8 = 128#64 →
      s.getMem 0x0#64 = wordOf256 sk 0 →
      s.getMem 0x8#64 = wordOf256 sk 1 →
      s.getMem 0x10#64 = wordOf256 sk 2 →
      s.getMem 0x18#64 = wordOf256 sk 3 →
      (∀ i : Fin (2 ^ layerHp 4), i.val < idx →
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (leaves i)) →
      RunsP keygenImage s
        (xmssLeavesLoop 4 0 0 0 sk rem idx leaves wsig)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 13) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          ∀ i : Fin (2 ^ layerHp 4),
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i))
        (rem * KG_LEAF_STEPS) (rem * KG_LEAF_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro idx _ hsum leaves wsig s hpc hgp hsp hs3 hs4 hs5 hs6 hs7 hs8 hsk0 hsk1 hsk2 hsk3 hleaves
    have hidx_lt : idx < 2 ^ layerHp 4 := by unfold layerHp; simp; omega
    have hbd_m : MERKLE_BUF_BASE + 16 * idx + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 16 * idx + 8 + 8 ≤ MEMORY_BYTES := by
      dsimp [MERKLE_BUF_BASE, MEMORY_BYTES]; omega
    -- Unfold 1 step of `xmssLeavesLoop`
    have hspec :
        xmssLeavesLoop 4 0 0 0 sk (k + 1) idx leaves wsig =
        (wotsLeafGen 4 0 idx sk (fun _ => 0) >>= fun wres =>
          xmssLeavesLoop 4 0 0 0 sk k (idx + 1)
            (Function.update leaves ⟨idx, hidx_lt⟩ wres.1)
            (if idx = 0 then wres.2 else wsig)) := by
      conv_lhs => unfold xmssLeavesLoop
      rw [dif_pos hidx_lt]
      have hcap : (if idx = 0 then fun j : Fin WOTS_LEN => wotsDigit 0 j.val else fun _ => 0) =
          fun _ => 0 := by
        funext j; split_ifs
        · unfold wotsDigit; simp
        · rfl
      dsimp only
      rw [hcap]
    rw [hspec]
    rw [show (k + 1) * KG_LEAF_STEPS = (WLG_MAX_STEPS + (5 + k * KG_LEAF_STEPS)) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [KG_LEAF_STEPS]; omega,
        show (k + 1) * KG_LEAF_CYCS = (WLG_MAX_CYCS + (5 + k * KG_LEAF_CYCS)) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [KG_LEAF_CYCS]; omega]
    -- [7] JAL rRa (imm21 184) -> 0x10d4 (subWotsLeafGen)
    refine RunsP.step_alu codeAt_keygen_driver (k := 7) rfl hpc (by decide)
      (supported_of_codeAt codeAt_keygen_driver (k := 7) rfl) (by decide) rfl ?_
    set s_call := execInstrBr s (.JAL rRa (imm21 184))
    have hsc_pc : s_call.pc = BitVec.ofNat 64 0x10d4 := by
      simp only [s_call, execInstrBr, pc_setPC, hpc]
      rw [bv64_add_sext21 (0x1000 + 4 * 7) 184 (by decide) (by omega) (by omega) (by decide) (by decide)]
      rfl
    have hsc_ra : s_call.getReg rRa = BitVec.ofNat 64 (0x1000 + 4 * 8) := by
      simp only [s_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hpc, bv64_add_4_mul 0x1000 7 (by decide)]
    have hsc_reg : ∀ r, r ≠ rRa → s_call.getReg r = s.getReg r := fun r hr => by
      simp only [s_call, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
    have hsc_mem : ∀ a, s_call.getMem a = s.getMem a := fun a => by
      simp only [s_call, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hwlg := subWotsLeafGen_runs (retPC := 0x1000 + 4 * 8) (layer := 4) (tree := 0) (leaf := idx)
      (d := 0) (sp0 := MEMORY_BYTES) (capPtr := 0)
      codeAt_keygen_wotsLeafGen codeAt_keygen_hash1 codeAt_keygen_wotsChain
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) le_rfl
      (by decide) (Or.inl rfl) hsc_pc
      (by rw [hsc_reg rGp (by decide), hgp]) hsc_ra
      (by rw [hsc_reg rSp (by decide), hsp])
      (by rw [hsc_reg rS3 (by decide), hs3])
      (by rw [hsc_reg rS4 (by decide), hs4])
      (by rw [hsc_reg rS5 (by decide), hs5])
      (by rw [hsc_reg rS6 (by decide), hs6])
      (fun h => absurd rfl h) (fun h => absurd rfl h)
      (by rw [hsc_mem, hsk0]) (by rw [hsc_mem, hsk1]) (by rw [hsc_mem, hsk2]) (by rw [hsc_mem, hsk3])
    simp only [↓reduceIte] at hwlg
    refine RunsP.bind hwlg ?_
    intro wres s8 hs8'
    rcases hs8' with ⟨hs8_pc, hs8_s0, hs8_s1, _, hs8_reg, hs8_mem⟩
    have hs8_s7 : s8.getReg rS7 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) := by
      rw [hs8_reg rS7 (by tauto), hsc_reg rS7 (by decide), hs7]
    -- [8] SD rS7 rS0 0; [9] SD rS7 rS1 8; [10] ADDI rS7+16; [11] ADDI rS5+1; [12] BNE rS5 rS8 -20
    rw [show 5 + k * KG_LEAF_STEPS = (((((k * KG_LEAF_STEPS) + 1) + 1) + 1) + 1) + 1 by omega,
        show 5 + k * KG_LEAF_CYCS = (((((k * KG_LEAF_CYCS) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_sd codeAt_keygen_driver (k := 8) (addr := MERKLE_BUF_BASE + 16 * idx) rfl
      hs8_pc (by decide)
      (by rw [hs8_s7, sext12_nat 0 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 0 (by dsimp [MERKLE_BUF_BASE]; omega),
            Nat.add_zero])
      (by dsimp [MERKLE_BUF_BASE]; omega) hbd_m.1 ?_
    set s9 := (s8.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) (s8.getReg rS0)).setPC (s8.pc + 4)
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 9) := by
      simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul 0x1000 8 (by decide)]
    refine RunsP.step_sd codeAt_keygen_driver (k := 9) (addr := MERKLE_BUF_BASE + 16 * idx + 8) rfl
      hs9_pc (by decide)
      (by simp only [s9, MachineState.getReg_setPC, getReg_setMem, hs8_s7, sext12_nat 8 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) hbd_m.2 ?_
    set s10 := (s9.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) (s9.getReg rS1)).setPC (s9.pc + 4)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 10) := by
      simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x1000 9 (by decide)]
    refine RunsP.step_alu codeAt_keygen_driver (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
    set s11 := execInstrBr s10 (.ADDI rS7 rS7 (imm12 16))
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1000 + 4 * 11) := by
      simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x1000 10 (by decide)]
    refine RunsP.step_alu codeAt_keygen_driver (k := 11) rfl hs11_pc (by decide) trivial (by decide) rfl ?_
    set s12 := execInstrBr s11 (.ADDI rS5 rS5 (imm12 1))
    have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1000 + 4 * 12) := by
      simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul 0x1000 11 (by decide)]
    have hs12_s5 : s12.getReg rS5 = BitVec.ofNat 64 (idx + 1) := by
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rS5 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS5 by decide),
        hs8_reg rS5 (by tauto), hsc_reg rS5 (by decide), hs5, sext12_nat 1 (by decide),
        bv64_add_ofNat idx 1 (by omega)]
    have hs12_s8 : s12.getReg rS8 = 128#64 := by
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rS5 ≠ rS8 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
        hs8_reg rS8 (by tauto), hsc_reg rS8 (by decide), hs8]
    have hs12_reg : ∀ r, r ≠ rS5 → r ≠ rS7 → s12.getReg r = s8.getReg r := fun r h1 h2 => by
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h1.symm, reg_ne_get h2.symm]
    have hs12_mem_eq0 : s12.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) = nodeLo wres.1 := by
      have hne : BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
        bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, hs8_s0]
    have hs12_mem_eq1 : s12.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) = nodeHi wres.1 := by
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs8_s1]
    have hs12_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
        a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) → s12.getMem a = s8.getMem a := fun a h1 h2 => by
      simp only [s12, s11, s10, s9, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
    refine RunsP.step_alu codeAt_keygen_driver (k := 12) rfl hs12_pc (by decide)
      (supported_of_codeAt codeAt_keygen_driver (k := 12) rfl) (by decide) rfl ?_
    set s13 := execInstrBr s12 (.BNE rS5 rS8 (imm13 (-20)))
    have hleaves_next : ∀ i : Fin (2 ^ layerHp 4), i.val < idx + 1 →
        s12.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) =
          nodeLo (Function.update leaves ⟨idx, hidx_lt⟩ wres.1 i) ∧
        s12.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) =
          nodeHi (Function.update leaves ⟨idx, hidx_lt⟩ wres.1 i) := by
      intro i hi
      by_cases heq : i.val = idx
      · have hf : i = ⟨idx, hidx_lt⟩ := Fin.ext heq; subst hf
        simp only [Function.update_self]; exact ⟨hs12_mem_eq0, hs12_mem_eq1⟩
      · have hne : i ≠ ⟨idx, hidx_lt⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hlt : i.val < idx := by omega
        have hout : ∀ o : Nat, o ≤ 8 → OutsideWlg MEMORY_BYTES 0 (MERKLE_BUF_BASE + 16 * i.val + o) := fun o ho =>
          ⟨by unfold OutsideScratch Outside QBUF1_BASE MERKLE_BUF_BASE; omega,
           by dsimp [Outside, MERKLE_BUF_BASE]; omega,
           by dsimp [Outside, MERKLE_BUF_BASE, MEMORY_BYTES]; omega, Or.inl rfl⟩
        rw [hs12_mem_ne _ (bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs12_mem_ne _ (bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs8_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)]; simpa using hout 0 (by omega)),
            hs8_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)]; exact hout 8 (by omega)),
            hsc_mem, hsc_mem]
        exact hleaves i hlt
    cases k with
    | zero =>
      -- Done (`idx + 1 = 128`): BNE not taken -> `[13]`
      have h128 : idx + 1 = 128 := by omega
      have hbne : (BitVec.ofNat 64 (idx + 1) != 128#64) = false := by rw [h128]; decide
      have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1000 + 4 * 13) := by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs12_pc, bv64_add_4_mul 0x1000 12 (by decide)]
      have hs13_reg : ∀ r, s13.getReg r = s12.getReg r := fun r => by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs13_mem : ∀ a, s13.getMem a = s12.getMem a := fun a => by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      simp only [xmssLeavesLoop, Nat.zero_mul]
      refine RunsP.ret ⟨hs13_pc, ?_, ?_⟩
      · rw [hs13_reg, hs12_reg rGp (by decide) (by decide), hs8_reg rGp (by tauto), hsc_reg rGp (by decide), hgp]
      · intro i
        rw [hs13_mem, hs13_mem]
        exact hleaves_next i (by have := i.isLt; unfold layerHp at this; simp at this; omega)
    | succ k' =>
      -- Continue (`idx + 1 < 128`): BNE taken -> `[7]`
      have hbne : (BitVec.ofNat 64 (idx + 1) != 128#64) = true := by
        rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl,
          bv64_bne_iff (idx + 1) 128 (by omega) (by decide)]
        simp; omega
      have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, ↓reduceIte, pc_setPC, hs12_pc]
        rw [bv64_add_sext13 (0x1000 + 4 * 12) (-20) (by decide) (by omega) (by omega) (by decide) (by decide)]
        rfl
      have hs13_reg : ∀ r, s13.getReg r = s12.getReg r := fun r => by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs13_mem : ∀ a, s13.getMem a = s12.getMem a := fun a => by
        simp only [s13, execInstrBr, hs12_s5, hs12_s8, hbne, ↓reduceIte, MachineState.getMem_setPC]
      have hsk_out : ∀ m : Nat, m < 32 → s13.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := by
        intro m hm
        have hout : OutsideWlg MEMORY_BYTES 0 m :=
          ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
           by dsimp [Outside]; omega,
           by dsimp [Outside, MEMORY_BYTES]; omega, Or.inl rfl⟩
        rw [hs13_mem,
          hs12_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
            (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
          hs8_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hout), hsc_mem]
      exact ih (idx + 1) (Nat.succ_pos k') (by omega)
        (Function.update leaves ⟨idx, hidx_lt⟩ wres.1)
        (if idx = 0 then wres.2 else wsig)
        s13 hs13_pc
        (by rw [hs13_reg, hs12_reg rGp (by decide) (by decide), hs8_reg rGp (by tauto), hsc_reg rGp (by decide), hgp])
        (by rw [hs13_reg, hs12_reg rSp (by decide) (by decide), hs8_reg rSp (by tauto), hsc_reg rSp (by decide), hsp])
        (by rw [hs13_reg, hs12_reg rS3 (by decide) (by decide), hs8_reg rS3 (by tauto), hsc_reg rS3 (by decide), hs3])
        (by rw [hs13_reg, hs12_reg rS4 (by decide) (by decide), hs8_reg rS4 (by tauto), hsc_reg rS4 (by decide), hs4])
        (by rw [hs13_reg, hs12_s5])
        (by rw [hs13_reg, hs12_reg rS6 (by decide) (by decide), hs8_reg rS6 (by tauto), hsc_reg rS6 (by decide), hs6])
        (by rw [hs13_reg]
            simp only [s12, s11, s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rS5 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
              hs8_s7, sext12_nat 16 (by decide),
              bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 16 (by dsimp [MERKLE_BUF_BASE]; omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs13_reg, hs12_s8])
        (by simpa using (hsk_out 0 (by decide)).trans hsk0)
        (by simpa using (hsk_out 8 (by decide)).trans hsk1)
        (by simpa using (hsk_out 16 (by decide)).trans hsk2)
        (by simpa using (hsk_out 24 (by decide)).trans hsk3)
        (fun i hi => by rw [hs13_mem, hs13_mem]; exact hleaves_next i hi)

/-! ### Top-Level `keygen` Refinement Theorem -/

def KEYGEN_MAX_STEPS : Nat := 7 + 128 * KG_LEAF_STEPS + 7 + (14 + 19 * 7 + 20 * (2 ^ 7 - 1)) + 4
def KEYGEN_MAX_CYCS  : Nat := 7 + 128 * KG_LEAF_CYCS + 7 + (14 + 19 * 7 + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ 7 - 1)) + 4

theorem keygen_runs (sk : SecretKey) :
    RunsP keygenImage (initialState submission .keygen sk) (keygenSpec sk)
      (fun pk s' =>
        fetch keygenImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧
        s'.getReg .x10 = 0#64 ∧
        readBuffer s' 64 16 = pk)
      KEYGEN_MAX_STEPS KEYGEN_MAX_CYCS := by
  obtain ⟨hs0_pc, hs0_sp, hs0_sk0, hs0_sk1, hs0_sk2, hs0_sk3⟩ := initialState_keygen_sk sk
  set s0 := initialState submission .keygen sk
  -- Unfold `keygenSpec` -> `xmssLeavesLoop` >>= `merkleReduce` >>= `pure`
  have hspec : keygenSpec sk =
      (xmssLeavesLoop 4 0 0 0 sk (2 ^ layerHp 4) 0 (fun _ => 0) (fun _ => 0) >>= fun lres =>
        merkleReduce (qXmssNode 4 0) (layerHp 4) 0 lres.1 0 >>= fun mres => pure mres.1) := by
    unfold keygenSpec xmssTreeSign
    trans (xmssLeavesLoop 4 0 0 0 sk (2 ^ layerHp 4) 0 (fun _ => 0) (fun _ => 0) >>= fun lres =>
      (merkleReduce (qXmssNode 4 0) (layerHp 4) 0 lres.1 0 >>= fun mres => pure (mres.1, mres.2, lres.2)) >>= fun xres => pure xres.1)
    · exact bind_assoc _ _ _
    · apply congrArg (Bind.bind (xmssLeavesLoop 4 0 0 0 sk (2 ^ layerHp 4) 0 (fun _ => 0) (fun _ => 0)))
      funext lres
      trans (merkleReduce (qXmssNode 4 0) (layerHp 4) 0 lres.1 0 >>= fun mres =>
        pure (mres.1, mres.2, lres.2) >>= fun xres => pure xres.1)
      · exact bind_assoc _ _ _
      · apply congrArg (Bind.bind (merkleReduce (qXmssNode 4 0) (layerHp 4) 0 lres.1 0))
        funext mres; exact pure_bind _ _
  rw [hspec]
  rw [show KEYGEN_MAX_STEPS =
        ((((((((2 ^ layerHp 4) * KG_LEAF_STEPS + (7 + ((14 + 19 * (layerHp 4) + 20 * (2 ^ (layerHp 4) - 1)) + 4))) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [KEYGEN_MAX_STEPS, layerHp]; omega,
      show KEYGEN_MAX_CYCS =
        ((((((((2 ^ layerHp 4) * KG_LEAF_CYCS + (7 + ((14 + 19 * (layerHp 4) + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (layerHp 4) - 1)) + 4))) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [KEYGEN_MAX_CYCS, layerHp]; omega]
  -- [0..6] Prologue
  refine RunsP.step_alu codeAt_keygen_driver (k := 0) rfl hs0_pc (by decide) trivial (by decide) rfl ?_
  set s1 := execInstrBr s0 (.LUI rGp 2#20)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1) := by
    simp only [s1, execInstrBr, hs0_pc, pc_setPC]; rfl
  refine RunsP.step_alu codeAt_keygen_driver (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rS3 rZero (imm12 4))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 2) := by
    simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1000 1 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
  set s3 := execInstrBr s2 (.ADDI rS4 rZero (imm12 0))
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 3) := by
    simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x1000 2 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 3) rfl hs3_pc (by decide) trivial (by decide) rfl ?_
  set s4 := execInstrBr s3 (.ADDI rS5 rZero (imm12 0))
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 4) := by
    simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul 0x1000 3 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
  set s5 := execInstrBr s4 (.ADDI rS6 rZero (imm12 0))
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 5) := by
    simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x1000 4 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 5) rfl hs5_pc (by decide) trivial (by decide) rfl ?_
  set s6 := execInstrBr s5 (.LUI rS7 16#20)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by
    simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul 0x1000 5 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
  set s7 := execInstrBr s6 (.ADDI rS8 rZero (imm12 128))
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by
    simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x1000 6 (by decide)]
  have hs7_mem : ∀ a, s7.getMem a = s0.getMem a := fun a => by
    simp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- Run 128-leaf loop `[7..12]`
  have hloop := keygen_leaf_loop sk (2 ^ layerHp 4) 0 (by decide) (by decide) (fun _ => 0) (fun _ => 0) s7 hs7_pc
    (by simp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rGp by decide), reg_ne_get (show rS7 ≠ rGp by decide),
          reg_ne_get (show rS6 ≠ rGp by decide), reg_ne_get (show rS5 ≠ rGp by decide),
          reg_ne_get (show rS4 ≠ rGp by decide), reg_ne_get (show rS3 ≠ rGp by decide),
          reg_eq_get (show rGp ≠ .x0 by decide)]
        exact lui_val 2 (by decide))
    (by simp only [s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
          reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rS5 ≠ rSp by decide),
          reg_ne_get (show rS4 ≠ rSp by decide), reg_ne_get (show rS3 ≠ rSp by decide),
          reg_ne_get (show rGp ≠ rSp by decide), hs0_sp])
    (by simp only [s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS3 by decide), reg_ne_get (show rS7 ≠ rS3 by decide),
          reg_ne_get (show rS6 ≠ rS3 by decide), reg_ne_get (show rS5 ≠ rS3 by decide),
          reg_ne_get (show rS4 ≠ rS3 by decide), reg_eq_get (show rS3 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 4 (by decide)])
    (by simp only [s7, s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS4 by decide), reg_ne_get (show rS7 ≠ rS4 by decide),
          reg_ne_get (show rS6 ≠ rS4 by decide), reg_ne_get (show rS5 ≠ rS4 by decide),
          reg_eq_get (show rS4 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s7, s6, s5, s4, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS5 by decide), reg_ne_get (show rS7 ≠ rS5 by decide),
          reg_ne_get (show rS6 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s7, s6, s5, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS6 by decide), reg_ne_get (show rS7 ≠ rS6 by decide),
          reg_eq_get (show rS6 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [s7, s6, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
          Nat.mul_zero, Nat.add_zero]
        exact lui_val 16 (by decide))
    (by simp only [s7, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rS8 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 128 (by decide)])
    (by rw [hs7_mem, hs0_sk0]) (by rw [hs7_mem, hs0_sk1])
    (by rw [hs7_mem, hs0_sk2]) (by rw [hs7_mem, hs0_sk3])
    (fun i hi => absurd hi (Nat.not_lt_zero i.val))
  refine RunsP.bind hloop ?_
  intro lres s13 hs13
  rcases hs13 with ⟨hs13_pc, hs13_gp, hs13_leaves⟩
  -- [13..19] Setup and call `subMerkleReduce`
  rw [show 7 + ((14 + 19 * (layerHp 4) + 20 * (2 ^ (layerHp 4) - 1)) + 4) =
        ((((((((14 + 19 * (layerHp 4) + 20 * (2 ^ (layerHp 4) - 1)) + 4) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      show 7 + ((14 + 19 * (layerHp 4) + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (layerHp 4) - 1)) + 4) =
        ((((((((14 + 19 * (layerHp 4) + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ (layerHp 4) - 1)) + 4) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
  refine RunsP.step_alu codeAt_keygen_driver (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
  set s14 := execInstrBr s13 (.ADDI rA3 rZero (imm12 1035))
  have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) := by
    simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x1000 13 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
  set s15 := execInstrBr s14 (.ADDI rA4 rZero (imm12 0))
  have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1000 + 4 * 15) := by
    simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x1000 14 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
  set s16 := execInstrBr s15 (.ADDI rA5 rZero (imm12 7))
  have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1000 + 4 * 16) := by
    simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x1000 15 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 16) rfl hs16_pc (by decide) trivial (by decide) rfl ?_
  set s17 := execInstrBr s16 (.ADDI rA6 rZero (imm12 0))
  have hs17_pc : s17.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
    simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul 0x1000 16 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
  set s18 := execInstrBr s17 (.ADDI rA7 rZero (imm12 16))
  have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1000 + 4 * 18) := by
    simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x1000 17 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
  set s19 := execInstrBr s18 (.ADDI rS2 rZero (imm12 0))
  have hs19_pc : s19.pc = BitVec.ofNat 64 (0x1000 + 4 * 19) := by
    simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x1000 18 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 19) rfl hs19_pc (by decide)
    (supported_of_codeAt codeAt_keygen_driver (k := 19) rfl) (by decide) rfl ?_
  set smr_call := execInstrBr s19 (.JAL rRa (imm21 600))
  have hmr_pc : smr_call.pc = BitVec.ofNat 64 0x12a4 := by
    simp only [smr_call, execInstrBr, pc_setPC, hs19_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 19) 600 (by decide) (by omega) (by omega) (by decide) (by decide)]
    rfl
  have hmr_mem : ∀ a, smr_call.getMem a = s13.getMem a := fun a => by
    simp only [smr_call, s19, s18, s17, s16, s15, s14, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hmr := subMerkleReduce_runs (retPC := 0x1000 + 4 * 20) (authPtr := 0) (H := layerHp 4) (tree := 0) (target := 0) (hShift := 16)
    (baseHdr := BitVec.ofNat 64 (11 + 4 * 256))
    codeAt_keygen_merkleReduce (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
    (qXmssNode_hdr_bridge 4 0 (by decide) (by decide)) hmr_pc
    (by simp only [smr_call, s19, s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rGp by decide), reg_ne_get (show rS2 ≠ rGp by decide),
          reg_ne_get (show rA7 ≠ rGp by decide), reg_ne_get (show rA6 ≠ rGp by decide),
          reg_ne_get (show rA5 ≠ rGp by decide), reg_ne_get (show rA4 ≠ rGp by decide),
          reg_ne_get (show rA3 ≠ rGp by decide), hs13_gp])
    (by simp only [smr_call, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rRa ≠ .x0 by decide), hs19_pc, bv64_add_4_mul 0x1000 19 (by decide)])
    (by simp only [smr_call, s19, s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rS2 ≠ rA3 by decide),
          reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
          reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
          reg_eq_get (show rA3 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1035 (by decide)])
    (by simp only [smr_call, s19, s18, s17, s16, s15, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rS2 ≠ rA4 by decide),
          reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
          reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [smr_call, s19, s18, s17, s16, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rS2 ≠ rA5 by decide),
          reg_ne_get (show rA7 ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
          reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 7 (by decide)]; rfl)
    (by simp only [smr_call, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
          reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (by simp only [smr_call, s19, s18, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rA7 by decide), reg_ne_get (show rS2 ≠ rA7 by decide),
          reg_eq_get (show rA7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 16 (by decide)])
    (by simp only [smr_call, s19, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 0 (by decide)])
    (fun i => by rw [hmr_mem, hmr_mem]; exact hs13_leaves i)
  refine RunsP.bind hmr ?_
  intro mres s20 hs20
  rcases hs20 with ⟨hs20_pc, hs20_s0, hs20_s1, _, _, _, _⟩
  -- [20] SD rZero rS0 64; [21] SD rZero rS1 72; [22] ADDI rT0 1; [23] ADDI rA0 0 -> [24] ECALL
  have hbd_pk : 64 + 8 ≤ MEMORY_BYTES ∧ 72 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  refine RunsP.step_sd codeAt_keygen_driver (k := 20) (addr := 64) rfl hs20_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 64 (by decide)]) (by decide) hbd_pk.1 ?_
  set s21 := (s20.setMem 64#64 (s20.getReg rS0)).setPC (s20.pc + 4)
  have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1000 + 4 * 21) := by
    simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul 0x1000 20 (by decide)]
  refine RunsP.step_sd codeAt_keygen_driver (k := 21) (addr := 72) rfl hs21_pc (by decide)
    (by simp only [s21, getReg_x0, bv64_zero_imm12 72 (by decide)])
    (by decide) hbd_pk.2 ?_
  set s22 := (s21.setMem 72#64 (s21.getReg rS1)).setPC (s21.pc + 4)
  have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1000 + 4 * 22) := by
    simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul 0x1000 21 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 22) rfl hs22_pc (by decide) trivial (by decide) rfl ?_
  set s23 := execInstrBr s22 (.ADDI rT0 rZero (imm12 1))
  have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1000 + 4 * 23) := by
    simp only [s23, execInstrBr, hs22_pc, pc_setPC, bv64_add_4_mul 0x1000 22 (by decide)]
  refine RunsP.step_alu codeAt_keygen_driver (k := 23) rfl hs23_pc (by decide) trivial (by decide) rfl ?_
  set s24 := execInstrBr s23 (.ADDI rA0 rZero (imm12 0))
  have hs24_pc : s24.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by
    simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul 0x1000 23 (by decide)]
  refine RunsP.ret ⟨?_, ?_, ?_, ?_⟩
  · exact fetch_of_codeAt_opt codeAt_keygen_driver (k := 24) rfl hs24_pc (by decide)
  · simp only [s24, s23, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 1 (by decide)]
  · simp only [s24, execInstrBr, MachineState.getReg_setPC,
      reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)]
  · apply readBuffer_pk
    · simp only [s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 64#64 ≠ 72#64), MachineState.getMem_setMem_eq, hs20_s0]
    · simp only [s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs20_s1]

theorem keygen_refines (sk : SecretKey) :
    ((fun r => r.output) <$> submission.run .keygen sk = some <$> keygenSpec sk) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .keygen sk)).compressions =
      evalBlocks hash (keygenSpec sk)) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .keygen sk)).cycles < CYCLE_LIMIT) := by
  have hlt_steps : KEYGEN_MAX_STEPS + 1 ≤ CYCLE_LIMIT := by
    dsimp [KEYGEN_MAX_STEPS, KG_LEAF_STEPS, WLG_MAX_STEPS, WLG_PAIR_STEPS, CYCLE_LIMIT]; omega
  have hlt_cycs : KEYGEN_MAX_CYCS + 1 < CYCLE_LIMIT := by
    dsimp [KEYGEN_MAX_CYCS, KG_LEAF_CYCS, WLG_MAX_CYCS, WLG_PAIR_CYCS,
      ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT]; omega
  have h := RunsP.halt (sub := submission) (p := .keygen) (input := sk) (outFn := some)
    (keygen_runs sk) hlt_steps (fun pk s' ⟨hf, hx5, hx10, hpk⟩ =>
      ⟨hf, hx5, fun _ => by simp [readOutput, submission, candidateLayout, hpk],
        fun hne => absurd hx10 hne⟩)
  exact ⟨h.1, h.2.1, fun hash => lt_of_le_of_lt (h.2.2 hash) hlt_cycs⟩

end ShrincsGolfCandidate.RiscvKeygenProof
