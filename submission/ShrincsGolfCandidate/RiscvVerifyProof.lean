import ShrincsGolfCandidate.RiscvVerifyLoops

/-!
# RV64I Verify Proof — Part 2: `verify_phase1`, `verify_phase2_tail`, `verify_ht_loop`, `verify_refines`

Completes the full refinement proof for `submission.run .verify (msg, pk, sigBytes)`:
- Exact output equivalence against `Spec.verifySpec msg pk (decodeSig sigBytes)`
- Exact compression count equality for every oracle `hash`
- Universal worst-case verification cycle bound `VERIFY_CYCLE_BOUND = 480000 ≤ 4414 * 200 = 882800`
-/

namespace ShrincsGolfCandidate.RiscvVerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.RiscvAsm
  ShrincsGolfCandidate.RiscvHoare ShrincsGolfCandidate.RiscvStep
  ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2
  ShrincsGolfCandidate.RiscvPrograms ShrincsGolfCandidate.RiscvKeygenProof
  ShrincsGolfCandidate.RiscvVerifyLoops

/-! ### Helper: `layerTree`/`layerLeaf` shift lemmas & `Node` equality via `nodeLo`/`nodeHi` -/

private theorem node_eq_iff_lo_hi (a b : Node) :
    a = b ↔ nodeLo a = nodeLo b ∧ nodeHi a = nodeHi b := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hlo, hhi⟩
    rw [← mkNode_eta a, ← mkNode_eta b, hlo, hhi]

private theorem pos_shift_layerTree_leaf (pos l : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (hl : l < HT_LAYERS) :
    let cur := pos >>> (9 * l)
    let hp := layerHp l
    cur < 2 ^ 64 ∧
    cur >>> hp = layerTree pos l ∧
    cur % 2 ^ hp = layerLeaf pos l ∧
    (l < 4 → cur >>> hp = pos >>> (9 * (l + 1))) := by
  dsimp [HT_HEIGHT, HT_LAYERS] at hpos hl
  have hcur_lt : pos >>> (9 * l) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine ⟨hcur_lt, ?_, ?_, ?_⟩
  · unfold layerTree
    split_ifs with hl4
    · have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
      rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 9 * l + 9 = 9 * (l + 1) by omega]
    · have hl4_eq : l = 4 := by omega
      subst hl4_eq
      have hhp : layerHp 4 = 7 := rfl
      rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
      exact Nat.div_eq_of_lt (by omega)
  · unfold layerLeaf
    split_ifs with hl4
    · have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
      rw [hhp]; rfl
    · have hl4_eq : l = 4 := by omega
      subst hl4_eq
      have hhp : layerHp 4 = 7 := rfl
      rw [hhp]; rfl
  · intro hl4
    have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
    rw [hhp, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 9 * l + 9 = 9 * (l + 1) by omega]

private theorem bv64_andi_pow2_sub1 (n k : Nat) (hn : n < 2 ^ 64) (hk : 2 ^ k - 1 < 2048) (hk64 : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega)]
  have hmod_lt : n % 2 ^ k < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) hk64)
  rw [Nat.mod_eq_of_lt hmod_lt, Nat.and_two_pow_sub_one_eq_mod]

/-! ### 1. `verify_ht_loop` (`verifyPhase3` + `verifyPhase4` + `verifyPhase5[0..29]`) -/

def VF_HT_WOTS_STEPS : Nat := 21 * 38 + 11 * 621
def VF_HT_WOTS_CYCS  : Nat := 21 * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * 621

def VF_HT_ITER_STEPS : Nat :=
  6 + 6 + 17 + 6 + 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6
def VF_HT_ITER_CYCS  : Nat :=
  6 + 6 + 17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 +
  (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6

set_option maxHeartbeats 800000 in
theorem verify_ht_loop (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES)
    (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (w550 w551 : Word) :
    ∀ (rem l : Nat) (_hrem : 0 < rem) (_hsum : l + rem = HT_LAYERS) (curRoot : Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x11e4 + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l) →
      s.getReg rS5 = BitVec.ofNat 64 l →
      s.getReg rS7 = nodeLo (wctrPackOfWords w550 w551 >>> (16 * l)) →
      s.getReg rS8 = nodeHi (wctrPackOfWords w550 w551 >>> (16 * l)) →
      s.getReg rS9 = BitVec.ofNat 64 (pos >>> (9 * l)) →
      s.getMem 0x20A0#64 = nodeLo curRoot →
      s.getMem 0x20A8#64 = nodeHi curRoot →
      s.getMem 4480#64 = w550 →
      s.getMem 4488#64 = w551 →
      VerifyInputsMem msg pk sigBytes s →
      RunsP verifyImage s
        (verifyHtLoop pos (decodeSig sigBytes) rem l curRoot)
        (fun res s' =>
          match res with
          | none => s'.pc = BitVec.ofNat 64 (0x1324 + 4 * 37)
          | some topRoot =>
            s'.pc = BitVec.ofNat 64 (0x1324 + 4 * 30) ∧
            s'.getReg rS0 = nodeLo topRoot ∧
            s'.getReg rS1 = nodeHi topRoot ∧
            MemAgree OutsideVerifyScratch s s')
        (rem * VF_HT_ITER_STEPS) (rem * VF_HT_ITER_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro l _ hsum curRoot s hpc hgp hsp hs2 hs5 hs7 hs8 hs9 hcur0 hcur1 hw0 hw1 hvin
    have hl_lt : l < HT_LAYERS := by dsimp [HT_LAYERS] at hsum ⊢; omega
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl_lt; omega
    set sig := decodeSig sigBytes
    set tree := layerTree pos l
    set leaf := layerLeaf pos l
    set hp := layerHp l
    have hhp_bd : 0 < hp ∧ hp ≤ 9 := by unfold hp layerHp; split_ifs <;> omega
    obtain ⟨hcur_lt, htr_eq, hlf_eq, hnext_pos⟩ := pos_shift_layerTree_leaf pos l hpos hl_lt
    have htr_lt : tree < 2 ^ 64 := by
      dsimp [tree]; rw [← htr_eq, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
    have hlf_lt_hp : leaf < 2 ^ hp := by
      dsimp [leaf, hp]; rw [← hlf_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hlf_lt : leaf < 512 := lt_of_lt_of_le hlf_lt_hp (Nat.pow_le_pow_right (by decide) hhp_bd.2)
    have hbd_ht : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
        0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
        0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
        0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
        0x20A0 + 8 ≤ MEMORY_BYTES ∧ 0x20A8 + 8 ≤ MEMORY_BYTES ∧
        0x2400 + 8 ≤ MEMORY_BYTES ∧ 0x2408 + 8 ≤ MEMORY_BYTES ∧
        0x2560 + 8 ≤ MEMORY_BYTES ∧ 0x2568 + 8 ≤ MEMORY_BYTES ∧
        0x2570 + 8 ≤ MEMORY_BYTES ∧ 0x2578 + 8 ≤ MEMORY_BYTES ∧
        0x2400 + 384 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
    -- Unfold 1 step of `verifyHtLoop`
    have hspec :
        verifyHtLoop pos sig (k + 1) l curRoot =
        (queryH (qWotsDigest l tree leaf (sig.wctr ⟨l, hl_lt⟩).toNat curRoot) >>= fun ans =>
          let d := hashLoNode ans
          if wotsDigitSum d != WOTS_TARGET then pure none
          else
            verifyWotsLoop sig l hl_lt tree leaf d WOTS_LEN 0 (fun _ => 0) >>= fun ends =>
              queryH (qWotsCompress l tree leaf ends) >>= fun ans2 =>
                merkleClimb (qXmssNode l tree) hp 0 (hashLoNode ans2) leaf (sig.htAuth ⟨l, hl_lt⟩) >>= fun nextRoot =>
                  verifyHtLoop pos sig k (l + 1) nextRoot) := by
      conv_lhs => unfold verifyHtLoop
      rw [dif_pos hl_lt]
      simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, tree, leaf, hp]
    rw [hspec]
    -- Factor out common continuation from `verifyPhase3[9]` (`v_hp_done`)!
    have hfrom9 : ∀ s9 : MachineState,
        s9.pc = BitVec.ofNat 64 (0x11e4 + 4 * 9) →
        s9.getReg rS10 = BitVec.ofNat 64 hp →
        s9.getReg rS3 = BitVec.ofNat 64 tree →
        s9.getReg rS4 = BitVec.ofNat 64 leaf →
        (∀ r, r ≠ rT1 → r ≠ rS3 → r ≠ rS4 → r ≠ rS10 → s9.getReg r = s.getReg r) →
        (∀ a, s9.getMem a = s.getMem a) →
        RunsP verifyImage s9
          (queryH (qWotsDigest l tree leaf (sig.wctr ⟨l, hl_lt⟩).toNat curRoot) >>= fun ans =>
            let d := hashLoNode ans
            if wotsDigitSum d != WOTS_TARGET then pure none
            else
              verifyWotsLoop sig l hl_lt tree leaf d WOTS_LEN 0 (fun _ => 0) >>= fun ends =>
                queryH (qWotsCompress l tree leaf ends) >>= fun ans2 =>
                  merkleClimb (qXmssNode l tree) hp 0 (hashLoNode ans2) leaf (sig.htAuth ⟨l, hl_lt⟩) >>= fun nextRoot =>
                    verifyHtLoop pos sig k (l + 1) nextRoot)
          (fun res s' =>
            match res with
            | none => s'.pc = BitVec.ofNat 64 (0x1324 + 4 * 37)
            | some topRoot =>
              s'.pc = BitVec.ofNat 64 (0x1324 + 4 * 30) ∧
              s'.getReg rS0 = nodeLo topRoot ∧
              s'.getReg rS1 = nodeHi topRoot ∧
              MemAgree OutsideVerifyScratch s s')
          (6 + 17 + 6 + 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6 + k * VF_HT_ITER_STEPS)
          (6 + 17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 +
            (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6 + k * VF_HT_ITER_CYCS) := by
      intro s9 hs9_pc hs9_s10 hs9_s3 hs9_s4 hs9_reg hs9_mem
      have hs9_gp : s9.getReg rGp = BitVec.ofNat 64 GP_BASE := by
        rw [hs9_reg rGp (by decide) (by decide) (by decide) (by decide), hgp]
      -- [9..14] (6 steps): extract wctr_l -> t1, shift (s7, s8) >>= 16
      -- [15..31] (17 steps): build qWotsDigest -> JAL subHash1 (`0x13c4`)
      set tailS := 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6 + k * VF_HT_ITER_STEPS
      set tailC := 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 + (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 +
        (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6 + k * VF_HT_ITER_CYCS
      rw [show 6 + 17 + 6 + 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6 + k * VF_HT_ITER_STEPS =
            (((((((((((((((((((((((6 + tailS) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
              dsimp [tailS]; omega,
          show 6 + 17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 +
              (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6 + k * VF_HT_ITER_CYCS =
            ((((((((((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + tailC) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
              dsimp [tailC]; omega]
      refine RunsP.step_alu codeAt_verify_p3 (k := 9) rfl hs9_pc (by decide) trivial (by decide) rfl ?_
      set s10 := execInstrBr s9 (.SLLI rT1 rS7 48#6)
      have hs10_pc : s10.pc = BitVec.ofNat 64 (0x11e4 + 4 * 10) := by simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul 0x11e4 9 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
      set s11 := execInstrBr s10 (.SRLI rT1 rT1 48#6)
      have hs11_pc : s11.pc = BitVec.ofNat 64 (0x11e4 + 4 * 11) := by simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x11e4 10 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 11) rfl hs11_pc (by decide) trivial (by decide) rfl ?_
      set s12 := execInstrBr s11 (.SRLI rS7 rS7 16#6)
      have hs12_pc : s12.pc = BitVec.ofNat 64 (0x11e4 + 4 * 12) := by simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul 0x11e4 11 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 12) rfl hs12_pc (by decide) trivial (by decide) rfl ?_
      set s13 := execInstrBr s12 (.SLLI rT2 rS8 48#6)
      have hs13_pc : s13.pc = BitVec.ofNat 64 (0x11e4 + 4 * 13) := by simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul 0x11e4 12 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
      set s14 := execInstrBr s13 (.OR rS7 rS7 rT2)
      have hs14_pc : s14.pc = BitVec.ofNat 64 (0x11e4 + 4 * 14) := by simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x11e4 13 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
      set s15 := execInstrBr s14 (.SRLI rS8 rS8 16#6)
      have hs15_pc : s15.pc = BitVec.ofNat 64 (0x11e4 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x11e4 14 (by decide)]
      have hs15_t1 : s15.getReg rT1 = BitVec.ofNat 64 (sig.wctr ⟨l, hl_lt⟩).toNat := by
        simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT1 by decide), reg_ne_get (show rS7 ≠ rT1 by decide),
          reg_ne_get (show rT2 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
          hs9_reg rS7 (by decide) (by decide) (by decide) (by decide), hs7,
          show (48#6 : BitVec 6).toNat = 48 by decide]
        rw [← hw0, ← hw1]; exact wctrPack_extract hvin ⟨l, hl_lt⟩
      have hs15_s78 : s15.getReg rS7 = nodeLo (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) ∧
          s15.getReg rS8 = nodeHi (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) := by
        have hsh := shift128_step (wctrPackOfWords w550 w551 >>> (16 * l)) 16 (by decide) (by decide)
        have hcomb : (wctrPackOfWords w550 w551 >>> (16 * l)) >>> 16 =
            wctrPackOfWords w550 w551 >>> (16 * (l + 1)) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_ushiftRight, show 16 * l + (16 + i) = 16 * (l + 1) + i by omega]
        rw [hcomb] at hsh
        constructor
        · simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
            reg_eq_get (show rT2 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rS7 by decide),
            reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rT1 ≠ rS8 by decide),
            reg_ne_get (show rT1 ≠ rS7 by decide),
            hs9_reg rS7 (by decide) (by decide) (by decide) (by decide),
            hs9_reg rS8 (by decide) (by decide) (by decide) (by decide), hs7, hs8,
            show (16#6 : BitVec 6).toNat = 16 by decide, show (48#6 : BitVec 6).toNat = 48 by decide]
          exact hsh.1
        · simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
            reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
            reg_ne_get (show rT2 ≠ rS8 by decide), reg_ne_get (show rT1 ≠ rS8 by decide),
            hs9_reg rS8 (by decide) (by decide) (by decide) (by decide), hs8,
            show (16#6 : BitVec 6).toNat = 16 by decide]
          exact hsh.2
      have hs15_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rS7 → r ≠ rS8 → s15.getReg r = s9.getReg r := fun r h1 h2 h3 h4 => by
        simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
      have hs15_mem : ∀ a, s15.getMem a = s.getMem a := fun a => by
        simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hs9_mem]
      -- [15..20] build hdr0 5 l leaf wctr_l -> t1
      refine RunsP.step_alu codeAt_verify_p3 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
      set s16 := execInstrBr s15 (.SLLI rT2 rS5 8#6)
      have hs16_pc : s16.pc = BitVec.ofNat 64 (0x11e4 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x11e4 15 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 16) rfl hs16_pc (by decide) trivial (by decide) rfl ?_
      set s17 := execInstrBr s16 (.SLLI rT3 rS4 16#6)
      have hs17_pc : s17.pc = BitVec.ofNat 64 (0x11e4 + 4 * 17) := by simp only [s17, execInstrBr, hs16_pc, pc_setPC, bv64_add_4_mul 0x11e4 16 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
      set s18 := execInstrBr s17 (.OR rT2 rT2 rT3)
      have hs18_pc : s18.pc = BitVec.ofNat 64 (0x11e4 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x11e4 17 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
      set s19 := execInstrBr s18 (.SLLI rT1 rT1 32#6)
      have hs19_pc : s19.pc = BitVec.ofNat 64 (0x11e4 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x11e4 18 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
      set s20 := execInstrBr s19 (.OR rT1 rT2 rT1)
      have hs20_pc : s20.pc = BitVec.ofNat 64 (0x11e4 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x11e4 19 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.ORI rT1 rT1 (imm12 5))
      have hs21_pc : s21.pc = BitVec.ofNat 64 (0x11e4 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x11e4 20 (by decide)]
      have hs21_t1 : s21.getReg rT1 = hdr0 5 l leaf (sig.wctr ⟨l, hl_lt⟩).toNat := by
        simp only [s21, s20, s19, s18, s17, s16, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rT2 by decide),
          reg_eq_get (show rT2 ≠ .x0 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
          reg_ne_get (show rT3 ≠ rT2 by decide), reg_ne_get (show rT2 ≠ rS4 by decide),
          reg_ne_get (show rT2 ≠ rT1 by decide), reg_ne_get (show rT3 ≠ rT1 by decide),
          hs15_t1, hs15_reg rS5 (by decide) (by decide) (by decide) (by decide),
          hs9_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5,
          hs15_reg rS4 (by decide) (by decide) (by decide) (by decide), hs9_s4,
          show (8#6 : BitVec 6).toNat = 8 by decide, show (16#6 : BitVec 6).toNat = 16 by decide,
          show (32#6 : BitVec 6).toNat = 32 by decide, sext12_nat 5 (by decide)]
        exact hdr0_wotsDigest_eq l leaf (sig.wctr ⟨l, hl_lt⟩).toNat hl256 (by omega)
          (lt_trans (sig.wctr ⟨l, hl_lt⟩).isLt (by decide))
      have hs21_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → s21.getReg r = s15.getReg r := fun r h1 h2 h3 => by
        simp only [s21, s20, s19, s18, s17, s16, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
      have hs21_gp : s21.getReg rGp = BitVec.ofNat 64 GP_BASE := by
        rw [hs21_reg rGp (by decide) (by decide) (by decide),
            hs15_reg rGp (by decide) (by decide) (by decide) (by decide), hs9_gp]
      have hs21_mem : ∀ a, s21.getMem a = s.getMem a := fun a => by
        simp only [s21, s20, s19, s18, s17, s16, execInstrBr, MachineState.getMem_setPC,
          MachineState.getMem_setReg, hs15_mem]
      -- [21..31] Fill QBUF1 and JAL subHash1 (`0x13c4`)
      refine RunsP.step_sd codeAt_verify_p3 (k := 21) (addr := 0x2000) rfl hs21_pc (by decide)
        (by rw [hs21_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd_ht.1 ?_
      set s22 := (s21.setMem 0x2000#64 (s21.getReg rT1)).setPC (s21.pc + 4)
      have hs22_pc : s22.pc = BitVec.ofNat 64 (0x11e4 + 4 * 22) := by simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul 0x11e4 21 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 22) (addr := 0x2008) rfl hs22_pc (by decide)
        (by simp only [s22, MachineState.getReg_setPC, getReg_setMem, hs21_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
        (by decide) hbd_ht.2.1 ?_
      set s23 := (s22.setMem 0x2008#64 (s22.getReg rS3)).setPC (s22.pc + 4)
      have hs23_pc : s23.pc = BitVec.ofNat 64 (0x11e4 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x11e4 22 (by decide)]
      refine RunsP.step_ld codeAt_verify_p3 (k := 23) (addr := 0x20A0) rfl hs23_pc (by decide)
        (by simp only [s23, s22, MachineState.getReg_setPC, getReg_setMem, hs21_gp, sext12_nat 160 (by decide), bv64_add_ofNat GP_BASE 160 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.1 ?_
      set s24 := (s23.setReg rT1 (s23.getMem 0x20A0#64)).setPC (s23.pc + 4)
      have hs24_pc : s24.pc = BitVec.ofNat 64 (0x11e4 + 4 * 24) := by simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul 0x11e4 23 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 24) (addr := 0x2010) rfl hs24_pc (by decide)
        (by simp only [s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
        (by decide) hbd_ht.2.2.1 ?_
      set s25 := (s24.setMem 0x2010#64 (s24.getReg rT1)).setPC (s24.pc + 4)
      have hs25_pc : s25.pc = BitVec.ofNat 64 (0x11e4 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x11e4 24 (by decide)]
      refine RunsP.step_ld codeAt_verify_p3 (k := 25) (addr := 0x20A8) rfl hs25_pc (by decide)
        (by simp only [s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.1 ?_
      set s26 := (s25.setReg rT1 (s25.getMem 0x20A8#64)).setPC (s25.pc + 4)
      have hs26_pc : s26.pc = BitVec.ofNat 64 (0x11e4 + 4 * 26) := by simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul 0x11e4 25 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 26) (addr := 0x2018) rfl hs26_pc (by decide)
        (by simp only [s26, s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
        (by decide) hbd_ht.2.2.2.1 ?_
      set s27 := (s26.setMem 0x2018#64 (s26.getReg rT1)).setPC (s26.pc + 4)
      have hs27_pc : s27.pc = BitVec.ofNat 64 (0x11e4 + 4 * 27) := by simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul 0x11e4 26 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 27) (addr := 0x2020) rfl hs27_pc (by decide)
        (by simp only [s27, s26, s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
        (by decide) hbd_ht.2.2.2.2.1 ?_
      set s28 := (s27.setMem 0x2020#64 (s27.getReg rZero)).setPC (s27.pc + 4)
      have hs28_pc : s28.pc = BitVec.ofNat 64 (0x11e4 + 4 * 28) := by simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul 0x11e4 27 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 28) (addr := 0x2028) rfl hs28_pc (by decide)
        (by simp only [s28, s27, s26, s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.1 ?_
      set s29 := (s28.setMem 0x2028#64 (s28.getReg rZero)).setPC (s28.pc + 4)
      have hs29_pc : s29.pc = BitVec.ofNat 64 (0x11e4 + 4 * 29) := by simp only [s29, hs28_pc, pc_setPC, bv64_add_4_mul 0x11e4 28 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 29) (addr := 0x2030) rfl hs29_pc (by decide)
        (by simp only [s29, s28, s27, s26, s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.1 ?_
      set s30 := (s29.setMem 0x2030#64 (s29.getReg rZero)).setPC (s29.pc + 4)
      have hs30_pc : s30.pc = BitVec.ofNat 64 (0x11e4 + 4 * 30) := by simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul 0x11e4 29 (by decide)]
      refine RunsP.step_sd codeAt_verify_p3 (k := 30) (addr := 0x2038) rfl hs30_pc (by decide)
        (by simp only [s30, s29, s28, s27, s26, s25, s24, s23, s22, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
              hs21_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.2.1 ?_
      set s31 := (s30.setMem 0x2038#64 (s30.getReg rZero)).setPC (s30.pc + 4)
      have hs31_pc : s31.pc = BitVec.ofNat 64 (0x11e4 + 4 * 31) := by simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul 0x11e4 30 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 31) rfl hs31_pc (by decide)
        (supported_of_codeAt codeAt_verify_p3 (k := 31) rfl) (by decide) rfl ?_
      set s32_call := execInstrBr s31 (.JAL rRa (imm21 356))
      have hs32c_pc : s32_call.pc = BitVec.ofNat 64 0x13c4 := by
        simp only [s32_call, execInstrBr, pc_setPC, hs31_pc]
        rw [bv64_add_sext21 (0x11e4 + 4 * 31) 356 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs32c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → s32_call.getReg r = s21.getReg r := fun r h1 h2 => by
        simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
          MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm]
      have hs32c_out : MemAgree OutsideScratch s s32_call := by
        intro a ha
        have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
          have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          unfold OutsideScratch Outside QBUF1_BASE at ha; omega
        simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide)), hs21_mem]
      have hs32c_q : qbuf1Query s32_call = qWotsDigest l tree leaf (sig.wctr ⟨l, hl_lt⟩).toNat curRoot := by
        unfold qbuf1Query qWotsDigest
        have hw0' : s32_call.getMem 0x2000#64 = hdr0 5 l leaf (sig.wctr ⟨l, hl_lt⟩).toNat := by
          simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
            MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64),
            MachineState.getMem_setMem_eq, hs21_t1]
        have hw1' : s32_call.getMem 0x2008#64 = BitVec.ofNat 64 tree := by
          simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
            MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
            hs21_reg rS3 (by decide) (by decide) (by decide),
            hs15_reg rS3 (by decide) (by decide) (by decide) (by decide), hs9_s3]
        have hw2' : s32_call.getMem 0x2010#64 = nodeLo curRoot := by
          simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
            MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
            MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x2008#64),
            MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x2000#64), hs21_mem, hcur0]
        have hw3' : s32_call.getMem 0x2018#64 = nodeHi curRoot := by
          simp only [s32_call, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
            MachineState.getMem_setMem_ne (by decide : 0x20A8#64 ≠ 0x2010#64),
            MachineState.getMem_setMem_ne (by decide : 0x20A8#64 ≠ 0x2008#64),
            MachineState.getMem_setMem_ne (by decide : 0x20A8#64 ≠ 0x2000#64), hs21_mem, hcur1]
        have hw4' : s32_call.getMem 0x2020#64 = 0#64 := by
          simp only [s32_call, s31, s30, s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
            MachineState.getMem_setMem_eq, getReg_x0]
        have hw5' : s32_call.getMem 0x2028#64 = 0#64 := by
          simp only [s32_call, s31, s30, s29, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
            MachineState.getMem_setMem_eq, getReg_x0]
        have hw6' : s32_call.getMem 0x2030#64 = 0#64 := by
          simp only [s32_call, s31, s30, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
            MachineState.getMem_setMem_eq, getReg_x0]
        have hw7' : s32_call.getMem 0x2038#64 = 0#64 := by
          simp only [s32_call, s31, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, getReg_x0]
        rw [hw0', hw1', hw2', hw3', hw4', hw5', hw6', hw7']; rfl
      refine RunsP.bind (subHash1_runs (retPC := 0x11e4 + 4 * 32) codeAt_verify_hash1 (by decide) hs32c_pc
        (by rw [hs32c_reg rGp (by decide) (by decide), hs21_gp])
        (by simp only [s32_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
              hs31_pc, bv64_add_4_mul 0x11e4 31 (by decide)])
        (by decide) (by decide) hs32c_q) ?_
      intro ans s32 hs32
      rcases hs32 with ⟨hs32_pc, hs32_h0, hs32_h1, _, _, hs32_reg, hs32_agree⟩
      set d := hashLoNode ans
      have hs32_gp : s32.getReg rGp = BitVec.ofNat 64 GP_BASE := by
        rw [hs32_reg rGp (by decide) (by decide) (by decide) (by decide),
            hs32c_reg rGp (by decide) (by decide), hs21_gp]
      -- [32..34] (3 steps): LD s0, s1 -> JAL subWotsSum (`0x1434`)
      set tail2S := 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6 + k * VF_HT_ITER_STEPS
      set tail2C := 9 + VF_HT_WOTS_CYCS + 3 + (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 +
        (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6 + k * VF_HT_ITER_CYCS
      rw [show tailS = (((237 + tail2S) + 1) + 1) + 1 by dsimp [tailS, tail2S]; omega,
          show tailC = (((237 + tail2C) + 1) + 1) + 1 by dsimp [tailC, tail2C]; omega]
      refine RunsP.step_ld codeAt_verify_p3 (k := 32) (addr := 0x2040) rfl hs32_pc (by decide)
        (by rw [hs32_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.2.2.1 ?_
      set s33 := (s32.setReg rS0 (s32.getMem 0x2040#64)).setPC (s32.pc + 4)
      have hs33_pc : s33.pc = BitVec.ofNat 64 (0x11e4 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x11e4 32 (by decide)]
      refine RunsP.step_ld codeAt_verify_p3 (k := 33) (addr := 0x2048) rfl hs33_pc (by decide)
        (by simp only [s33, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
              hs32_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
        (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.1 ?_
      set s34 := (s33.setReg rS1 (s33.getMem 0x2048#64)).setPC (s33.pc + 4)
      have hs34_pc : s34.pc = BitVec.ofNat 64 (0x11e4 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x11e4 33 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 34) rfl hs34_pc (by decide)
        (supported_of_codeAt codeAt_verify_p3 (k := 34) rfl) (by decide) rfl ?_
      set s35_call := execInstrBr s34 (.JAL rRa (imm21 456))
      have hs35c_pc : s35_call.pc = BitVec.ofNat 64 0x1434 := by
        simp only [s35_call, execInstrBr, pc_setPC, hs34_pc]
        rw [bv64_add_sext21 (0x11e4 + 4 * 34) 456 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs35c_s0 : s35_call.getReg rS0 = nodeLo d := by
        simp only [s35_call, s34, s33, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rS1 ≠ rS0 by decide),
          reg_eq_get (show rS0 ≠ .x0 by decide), hs32_h0, wordOf256_0_eq_nodeLo, d]
      have hs35c_s1 : s35_call.getReg rS1 = nodeHi d := by
        simp only [s35_call, s34, s33, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rRa ≠ rS1 by decide), reg_eq_get (show rS1 ≠ .x0 by decide),
          MachineState.getMem_setPC, MachineState.getMem_setReg, hs32_h1, wordOf256_1_eq_nodeHi, d]
      have hs35c_reg : ∀ r, r ≠ rRa → r ≠ rS0 → r ≠ rS1 → s35_call.getReg r = s32.getReg r := fun r h1 h2 h3 => by
        simp only [s35_call, s34, s33, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get h1.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
      have hs35c_mem : ∀ a, s35_call.getMem a = s32.getMem a := fun a => by
        simp only [s35_call, s34, s33, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [← pure_bind () (fun _ =>
        if wotsDigitSum d != WOTS_TARGET then pure none
        else
          verifyWotsLoop sig l hl_lt tree leaf d WOTS_LEN 0 (fun _ => 0) >>= fun ends =>
            queryH (qWotsCompress l tree leaf ends) >>= fun ans2 =>
              merkleClimb (qXmssNode l tree) hp 0 (hashLoNode ans2) leaf (sig.htAuth ⟨l, hl_lt⟩) >>= fun nextRoot =>
                verifyHtLoop pos sig k (l + 1) nextRoot)]
      refine RunsP.seq (subWotsSum_runs (retPC := 0x11e4 + 4 * 35) codeAt_verify_wotsSum (by decide)
        (by decide) (by decide) hs35c_pc
        (by simp only [s35_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
              hs34_pc, bv64_add_4_mul 0x11e4 34 (by decide)])
        hs35c_s0 hs35c_s1) ?_
      intro s35 hs35
      rcases hs35 with ⟨hs35_pc, hs35_a0, hs35_reg, hs35_mem⟩
      have hsum_le : wotsDigitSum d < 2 ^ 64 := by
        have h1 : wotsDigitSum d ≤ 127 * WOTS_LEN := by
          unfold wotsDigitSum
          calc ∑ j : Fin WOTS_LEN, wotsDigit d j.val
              ≤ ∑ _j : Fin WOTS_LEN, 127 := Finset.sum_le_sum fun j _ =>
                  (wotsDigit_le_max d j.val).trans (by unfold wotsMaxDigit; split_ifs <;> omega)
            _ = 127 * WOTS_LEN := by simp [Finset.sum_const, Nat.mul_comm]
        dsimp [WOTS_LEN] at h1; omega
      by_cases hhit : wotsDigitSum d = WOTS_TARGET
      · -- Target sum 830 matched! BNE not taken -> [37..43] -> `verify_wots_loop` -> `verifyPhase5`!
        have hbne_spec : (wotsDigitSum d != WOTS_TARGET) = false := by rw [hhit]; decide
        simp only [hbne_spec, Bool.false_eq_true, ↓reduceIte]
        have hs35_out_s : MemAgree OutsideScratch s s35 := hs32c_out.trans (fun a ha => by
          rw [hs35_mem, hs35c_mem, hs32_agree a (by unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega)])
        have hs35_reg_s15 : ∀ r, r = rGp ∨ r = rSp ∨ r = rS2 ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS10 →
            s35.getReg r = s15.getReg r := by
          intro r hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rw [hs35_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hs35c_reg _ (by decide) (by decide) (by decide),
                 hs32_reg _ (by decide) (by decide) (by decide) (by decide),
                 hs32c_reg _ (by decide) (by decide),
                 hs21_reg _ (by decide) (by decide) (by decide)])
        -- [35..43] (9 steps)
        rw [show tail2S =
              (((((((((VF_HT_WOTS_STEPS + (3 + (15 + (9 + ((9 + 22 * 9) + (6 + k * VF_HT_ITER_STEPS)))))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
                dsimp [tail2S]; omega,
            show tail2C =
              (((((((((VF_HT_WOTS_CYCS + (3 + ((14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + (9 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + (6 + k * VF_HT_ITER_CYCS)))))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
                dsimp [tail2C]; omega]
        refine RunsP.step_alu codeAt_verify_p3 (k := 35) rfl hs35_pc (by decide) trivial (by decide) rfl ?_
        set s36 := execInstrBr s35 (.ADDI rT1 rZero (imm12 830))
        have hs36_pc : s36.pc = BitVec.ofNat 64 (0x11e4 + 4 * 36) := by simp only [s36, execInstrBr, hs35_pc, pc_setPC, bv64_add_4_mul 0x11e4 35 (by decide)]
        have hs36_a0 : s36.getReg rA0 = BitVec.ofNat 64 830 := by
          simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rA0 by decide), hs35_a0, hhit]; rfl
        have hs36_t1 : s36.getReg rT1 = BitVec.ofNat 64 830 := by
          simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 830 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 36) rfl hs36_pc (by decide)
          (supported_of_codeAt codeAt_verify_p3 (k := 36) rfl) (by decide) rfl ?_
        set s37 := execInstrBr s36 (.BNE rA0 rT1 (imm13 324))
        have hs37_pc : s37.pc = BitVec.ofNat 64 (0x11e4 + 4 * 37) := by
          simp only [s37, execInstrBr, hs36_a0, hs36_t1, show (BitVec.ofNat 64 830 != BitVec.ofNat 64 830) = false by decide,
            Bool.false_eq_true, ↓reduceIte, pc_setPC, hs36_pc, bv64_add_4_mul 0x11e4 36 (by decide)]
        have hs37_reg : ∀ r, r ≠ rT1 → s37.getReg r = s35.getReg r := fun r hr => by
          simp only [s37, execInstrBr, hs36_a0, hs36_t1, show (BitVec.ofNat 64 830 != BitVec.ofNat 64 830) = false by decide,
            Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
          simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
        have hs37_mem : ∀ a, s37.getMem a = s35.getMem a := fun a => by
          simp only [s37, execInstrBr, hs36_a0, hs36_t1, show (BitVec.ofNat 64 830 != BitVec.ofNat 64 830) = false by decide,
            Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
          simp only [s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        refine RunsP.step_alu codeAt_verify_p3 (k := 37) rfl hs37_pc (by decide) trivial (by decide) rfl ?_
        set s38 := execInstrBr s37 (.ADDI rSp rSp (imm12 (-16)))
        have hs38_pc : s38.pc = BitVec.ofNat 64 (0x11e4 + 4 * 38) := by simp only [s38, execInstrBr, hs37_pc, pc_setPC, bv64_add_4_mul 0x11e4 37 (by decide)]
        have hs38_sp : s38.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 16) := by
          simp only [s38, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide),
            hs37_reg rSp (by decide), hs35_reg_s15 rSp (by simp),
            hs15_reg rSp (by decide) (by decide) (by decide) (by decide),
            hs9_reg rSp (by decide) (by decide) (by decide) (by decide), hsp]
          rw [bv64_add_sext12 MEMORY_BYTES (-16) (by dsimp [MEMORY_BYTES]; omega) (by omega) (by omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)]
          rfl
        refine RunsP.step_sd codeAt_verify_p3 (k := 38) (addr := MEMORY_BYTES - 16) rfl hs38_pc (by decide)
          (by rw [hs38_sp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 16) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s39 := (s38.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) (s38.getReg rS7)).setPC (s38.pc + 4)
        have hs39_pc : s39.pc = BitVec.ofNat 64 (0x11e4 + 4 * 39) := by simp only [s39, hs38_pc, pc_setPC, bv64_add_4_mul 0x11e4 38 (by decide)]
        refine RunsP.step_sd codeAt_verify_p3 (k := 39) (addr := MEMORY_BYTES - 8) rfl hs39_pc (by decide)
          (by simp only [s39, MachineState.getReg_setPC, getReg_setMem, hs38_sp, sext12_nat 8 (by decide),
                bv64_add_ofNat (MEMORY_BYTES - 16) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set s40 := (s39.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) (s39.getReg rS8)).setPC (s39.pc + 4)
        have hs40_pc : s40.pc = BitVec.ofNat 64 (0x11e4 + 4 * 40) := by simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul 0x11e4 39 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 40) rfl hs40_pc (by decide) trivial (by decide) rfl ?_
        set s41 := execInstrBr s40 (.ADDI rS7 rS0 (imm12 0))
        have hs41_pc : s41.pc = BitVec.ofNat 64 (0x11e4 + 4 * 41) := by simp only [s41, execInstrBr, hs40_pc, pc_setPC, bv64_add_4_mul 0x11e4 40 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 41) rfl hs41_pc (by decide) trivial (by decide) rfl ?_
        set s42 := execInstrBr s41 (.ADDI rS8 rS1 (imm12 0))
        have hs42_pc : s42.pc = BitVec.ofNat 64 (0x11e4 + 4 * 42) := by simp only [s42, execInstrBr, hs41_pc, pc_setPC, bv64_add_4_mul 0x11e4 41 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
        set s43 := execInstrBr s42 (.ADDI rS6 rGp (imm12 1040))
        have hs43_pc : s43.pc = BitVec.ofNat 64 (0x11e4 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x11e4 42 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 43) rfl hs43_pc (by decide) trivial (by decide) rfl ?_
        set s44 := execInstrBr s43 (.ADDI rS11 rZero (imm12 0))
        have hs44_pc : s44.pc = BitVec.ofNat 64 (0x1294 + 4 * 0) := by
          simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul 0x11e4 43 (by decide)]
        have hs44_reg : ∀ r, r ≠ rSp → r ≠ rS6 → r ≠ rS7 → r ≠ rS8 → r ≠ rS11 → s44.getReg r = s37.getReg r := fun r h1 h2 h3 h4 h5 => by
          simp only [s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get h5.symm, reg_ne_get h2.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h1.symm]
        have hs44_sp : s44.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 16) := by
          simp only [s44, s43, s42, s41, s40, s39, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS11 ≠ rSp by decide), reg_ne_get (show rS6 ≠ rSp by decide),
            reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide), hs38_sp]
        have hs44_out_v : MemAgree OutsideVerifyScratch s s44 := by
          intro a ha
          have h1 : OutsideScratch a.toNat := by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega
          have hne0 : a ≠ BitVec.ofNat 64 (MEMORY_BYTES - 16) := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)] at this
            have := ha.2; dsimp [Outside, MEMORY_BYTES] at this ⊢; omega
          have hne1 : a ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)] at this
            have := ha.2; dsimp [Outside, MEMORY_BYTES] at this ⊢; omega
          simp only [s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0, hs37_mem, hs35_out_s a h1]
        have hs44_stk0 : s44.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) =
            nodeLo (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) := by
          have hne : BitVec.ofNat 64 (MEMORY_BYTES - 16) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) :=
            bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
          simp only [s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
            reg_ne_get (show rSp ≠ rS7 by decide), hs37_reg rS7 (by decide), hs35_reg_s15 rS7 (by simp), hs15_s78.1]
        have hs44_stk1 : s44.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) =
            nodeHi (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) := by
          simp only [s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rSp ≠ rS8 by decide), hs37_reg rS8 (by decide), hs35_reg_s15 rS8 (by simp), hs15_s78.2]
        -- Call `verify_wots_loop` (`remSteps = 621`)!
        have hwots := verify_wots_loop msg pk sigBytes l hl_lt tree leaf htr_lt hlf_lt d WOTS_LEN 0
          (by decide) (by decide) (fun _ => 0) s44 hs44_pc
          (by rw [hs44_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rGp (by decide), hs35_reg_s15 rGp (by simp),
                hs15_reg rGp (by decide) (by decide) (by decide) (by decide), hs9_gp])
          (by rw [hs44_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rS2 (by decide), hs35_reg_s15 rS2 (by simp),
                hs15_reg rS2 (by decide) (by decide) (by decide) (by decide),
                hs9_reg rS2 (by decide) (by decide) (by decide) (by decide), hs2]; simp)
          (by rw [hs44_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rS3 (by decide), hs35_reg_s15 rS3 (by simp),
                hs15_reg rS3 (by decide) (by decide) (by decide) (by decide), hs9_s3])
          (by rw [hs44_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rS4 (by decide), hs35_reg_s15 rS4 (by simp),
                hs15_reg rS4 (by decide) (by decide) (by decide) (by decide), hs9_s4])
          (by rw [hs44_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rS5 (by decide), hs35_reg_s15 rS5 (by simp),
                hs15_reg rS5 (by decide) (by decide) (by decide) (by decide),
                hs9_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5])
          (by simp only [s44, s43, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rS11 ≠ rS6 by decide), reg_eq_get (show rS6 ≠ .x0 by decide),
                s42, s41, s40, s39, s38, getReg_setMem, reg_ne_get (show rS8 ≠ rGp by decide),
                reg_ne_get (show rS7 ≠ rGp by decide), reg_ne_get (show rSp ≠ rGp by decide),
                hs37_reg rGp (by decide), hs35_reg_s15 rGp (by simp),
                hs15_reg rGp (by decide) (by decide) (by decide) (by decide), hs9_gp,
                sext12_nat 1040 (by decide), bv64_add_ofNat GP_BASE 1040 (by decide)])
          (by simp only [s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rS11 ≠ rS7 by decide), reg_ne_get (show rS6 ≠ rS7 by decide),
                reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
                s40, s39, s38, getReg_setMem, reg_ne_get (show rSp ≠ rS0 by decide),
                hs37_reg rS0 (by decide),
                hs35_reg rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hs35c_s0, sext12_nat 0 (by decide), BitVec.add_zero]; rfl)
          (by simp only [s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rS11 ≠ rS8 by decide), reg_ne_get (show rS6 ≠ rS8 by decide),
                reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS1 by decide),
                s40, s39, s38, getReg_setMem, reg_ne_get (show rSp ≠ rS1 by decide),
                hs37_reg rS1 (by decide),
                hs35_reg rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hs35c_s1, sext12_nat 0 (by decide), BitVec.add_zero]; rfl)
          (by simp only [s44, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS11 ≠ .x0 by decide),
                getReg_x0, bv64_zero_imm12 0 (by decide)])
          (hvin.of_memAgree hs44_out_v)
          (fun i hi => absurd hi (Nat.not_lt_zero i.val))
        rw [wotsRemSteps_zero_of_target d hhit] at hwots
        refine RunsP.bind (hwots.conseq (fun _ _ h => h) (by dsimp [VF_HT_WOTS_STEPS, WOTS_LEN]; omega)
          (by dsimp [VF_HT_WOTS_CYCS, WOTS_LEN]; omega)) ?_
        intro ends sw hsw
        rcases hsw with ⟨hsw_pc, hsw_gp, hsw_s2, hsw_reg, hsw_ends, hsw_agree⟩
        have hsw_sp : sw.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 16) := by
          rw [hsw_reg rSp (by simp), hs44_sp]
        -- `verifyPhase4[33..35]` (3 steps): restore s7, s8, sp += 16 -> `0x1324`!
        rw [show 3 + (15 + (9 + ((9 + 22 * 9) + (6 + k * VF_HT_ITER_STEPS)))) =
              ((((15 + (9 + ((9 + 22 * 9) + (6 + k * VF_HT_ITER_STEPS)))) + 1) + 1) + 1) by omega,
            show 3 + ((14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + (9 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + (6 + k * VF_HT_ITER_CYCS)))) =
              (((((14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + (9 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + (6 + k * VF_HT_ITER_CYCS)))) + 1) + 1) + 1) by omega]
        refine RunsP.step_ld codeAt_verify_p4 (k := 33) (addr := MEMORY_BYTES - 16) rfl hsw_pc (by decide)
          (by rw [hsw_sp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 16) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set sw1 := (sw.setReg rS7 (sw.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)))).setPC (sw.pc + 4)
        have hsw1_pc : sw1.pc = BitVec.ofNat 64 (0x1294 + 4 * 34) := by simp only [sw1, hsw_pc, pc_setPC, bv64_add_4_mul 0x1294 33 (by decide)]
        refine RunsP.step_ld codeAt_verify_p4 (k := 34) (addr := MEMORY_BYTES - 8) rfl hsw1_pc (by decide)
          (by simp only [sw1, MachineState.getReg_setPC, reg_ne_get (show rS7 ≠ rSp by decide),
                hsw_sp, sext12_nat 8 (by decide), bv64_add_ofNat (MEMORY_BYTES - 16) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
          (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
        set sw2 := (sw1.setReg rS8 (sw1.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)))).setPC (sw1.pc + 4)
        have hsw2_pc : sw2.pc = BitVec.ofNat 64 (0x1294 + 4 * 35) := by simp only [sw2, hsw1_pc, pc_setPC, bv64_add_4_mul 0x1294 34 (by decide)]
        refine RunsP.step_alu codeAt_verify_p4 (k := 35) rfl hsw2_pc (by decide) trivial (by decide) rfl ?_
        set sp5 := execInstrBr sw2 (.ADDI rSp rSp (imm12 16))
        have hsp5_pc : sp5.pc = BitVec.ofNat 64 (0x1324 + 4 * 0) := by
          simp only [sp5, execInstrBr, hsw2_pc, pc_setPC, bv64_add_4_mul 0x1294 35 (by decide)]
        have hsp5_reg : ∀ r, r ≠ rSp → r ≠ rS7 → r ≠ rS8 → sp5.getReg r = sw.getReg r := fun r h1 h2 h3 => by
          simp only [sp5, sw2, sw1, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
        have hsp5_mem : ∀ a, sp5.getMem a = sw.getMem a := fun a => by
          simp only [sp5, sw2, sw1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hsp5_sp : sp5.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
          simp only [sp5, sw2, sw1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide),
            reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
            hsw_sp, sext12_nat 16 (by decide), bv64_add_ofNat (MEMORY_BYTES - 16) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl
        have hsp5_s7 : sp5.getReg rS7 = nodeLo (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) := by
          simp only [sp5, sw2, sw1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS7 by decide),
            reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide)]
          rw [hsw_agree _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)]
                exact ⟨by unfold OutsideScratch Outside QBUF1_BASE MEMORY_BYTES; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩),
              hs44_stk0]
        have hsp5_s8 : sp5.getReg rS8 = nodeHi (wctrPackOfWords w550 w551 >>> (16 * (l + 1))) := by
          simp only [sp5, sw2, sw1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS8 by decide),
            reg_eq_get (show rS8 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg]
          rw [hsw_agree _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)]
                exact ⟨by unfold OutsideScratch Outside QBUF1_BASE MEMORY_BYTES; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩),
              hs44_stk1]
        have hsp5_gp : sp5.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hsp5_reg rGp (by decide) (by decide) (by decide), hsw_gp]
        have hsp5_s3 : sp5.getReg rS3 = BitVec.ofNat 64 tree := by
          rw [hsp5_reg rS3 (by decide) (by decide) (by decide), hsw_reg rS3 (by simp),
              hs44_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs37_reg rS3 (by decide), hs35_reg_s15 rS3 (by simp),
              hs15_reg rS3 (by decide) (by decide) (by decide) (by decide), hs9_s3]
        have hsp5_s4 : sp5.getReg rS4 = BitVec.ofNat 64 leaf := by
          rw [hsp5_reg rS4 (by decide) (by decide) (by decide), hsw_reg rS4 (by simp),
              hs44_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs37_reg rS4 (by decide), hs35_reg_s15 rS4 (by simp),
              hs15_reg rS4 (by decide) (by decide) (by decide) (by decide), hs9_s4]
        have hsp5_s5 : sp5.getReg rS5 = BitVec.ofNat 64 l := by
          rw [hsp5_reg rS5 (by decide) (by decide) (by decide), hsw_reg rS5 (by simp),
              hs44_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide),
              hs37_reg rS5 (by decide), hs35_reg_s15 rS5 (by simp),
              hs15_reg rS5 (by decide) (by decide) (by decide) (by decide),
              hs9_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5]
        -- `verifyPhase5[0..14]` (15 steps, `[14]` is 6-block `ECALL` `qWotsCompress`)
        set tail3S := 9 + ((9 + 22 * 9) + (6 + k * VF_HT_ITER_STEPS))
        set tail3C := 9 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + (6 + k * VF_HT_ITER_CYCS))
        rw [show 15 + tail3S = (((((((((((((((tail3S + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by omega,
            show (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + tail3C =
              (((((((((((((((tail3C + ORACLE_QUERY_RISCV_CYCLES * (qWotsCompress l tree leaf ends).blocks) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
                rw [show (qWotsCompress l tree leaf ends).blocks = 6 by rfl]; omega]
        refine RunsP.step_alu codeAt_verify_p5 (k := 0) rfl hsp5_pc (by decide) trivial (by decide) rfl ?_
        set v1 := execInstrBr sp5 (.SLLI rT1 rS5 8#6)
        have hv1_pc : v1.pc = BitVec.ofNat 64 (0x1324 + 4 * 1) := by simp only [v1, execInstrBr, hsp5_pc, pc_setPC, bv64_add_4_mul 0x1324 0 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 1) rfl hv1_pc (by decide) trivial (by decide) rfl ?_
        set v2 := execInstrBr v1 (.SLLI rT2 rS4 16#6)
        have hv2_pc : v2.pc = BitVec.ofNat 64 (0x1324 + 4 * 2) := by simp only [v2, execInstrBr, hv1_pc, pc_setPC, bv64_add_4_mul 0x1324 1 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 2) rfl hv2_pc (by decide) trivial (by decide) rfl ?_
        set v3 := execInstrBr v2 (.OR rT1 rT1 rT2)
        have hv3_pc : v3.pc = BitVec.ofNat 64 (0x1324 + 4 * 3) := by simp only [v3, execInstrBr, hv2_pc, pc_setPC, bv64_add_4_mul 0x1324 2 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 3) rfl hv3_pc (by decide) trivial (by decide) rfl ?_
        set v4 := execInstrBr v3 (.ORI rT1 rT1 (imm12 10))
        have hv4_pc : v4.pc = BitVec.ofNat 64 (0x1324 + 4 * 4) := by simp only [v4, execInstrBr, hv3_pc, pc_setPC, bv64_add_4_mul 0x1324 3 (by decide)]
        have hv4_t1 : v4.getReg rT1 = hdr0 10 l leaf 0 := by
          simp only [v4, v3, v2, v1, execInstrBr, MachineState.getReg_setPC,
            reg_eq_get (show rT1 ≠ .x0 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
            reg_ne_get (show rT2 ≠ rT1 by decide), reg_ne_get (show rT1 ≠ rS4 by decide),
            hsp5_s5, hsp5_s4, show (8#6 : BitVec 6).toNat = 8 by decide,
            show (16#6 : BitVec 6).toNat = 16 by decide, sext12_nat 10 (by decide)]
          exact hdr0_ll_or0 10 l leaf (by decide) hl256 (by omega)
        have hv4_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → v4.getReg r = sp5.getReg r := fun r h1 h2 => by
          simp only [v4, v3, v2, v1, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm]
        have hv4_gp : v4.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hv4_reg rGp (by decide) (by decide), hsp5_gp]
        have hv4_mem : ∀ a, v4.getMem a = sw.getMem a := fun a => by
          simp only [v4, v3, v2, v1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hsp5_mem]
        refine RunsP.step_sd codeAt_verify_p5 (k := 4) (addr := 0x2400) rfl hv4_pc (by decide)
          (by rw [hv4_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]) (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v5 := (v4.setMem 0x2400#64 (v4.getReg rT1)).setPC (v4.pc + 4)
        have hv5_pc : v5.pc = BitVec.ofNat 64 (0x1324 + 4 * 5) := by simp only [v5, hv4_pc, pc_setPC, bv64_add_4_mul 0x1324 4 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 5) (addr := 0x2408) rfl hv5_pc (by decide)
          (by simp only [v5, MachineState.getReg_setPC, getReg_setMem, hv4_gp, sext12_nat 1032 (by decide), bv64_add_ofNat GP_BASE 1032 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v6 := (v5.setMem 0x2408#64 (v5.getReg rS3)).setPC (v5.pc + 4)
        have hv6_pc : v6.pc = BitVec.ofNat 64 (0x1324 + 4 * 6) := by simp only [v6, hv5_pc, pc_setPC, bv64_add_4_mul 0x1324 5 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 6) (addr := 0x2560) rfl hv6_pc (by decide)
          (by simp only [v6, v5, MachineState.getReg_setPC, getReg_setMem, hv4_gp, sext12_nat 1376 (by decide), bv64_add_ofNat GP_BASE 1376 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v7 := (v6.setMem 0x2560#64 (v6.getReg rZero)).setPC (v6.pc + 4)
        have hv7_pc : v7.pc = BitVec.ofNat 64 (0x1324 + 4 * 7) := by simp only [v7, hv6_pc, pc_setPC, bv64_add_4_mul 0x1324 6 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 7) (addr := 0x2568) rfl hv7_pc (by decide)
          (by simp only [v7, v6, v5, MachineState.getReg_setPC, getReg_setMem, hv4_gp, sext12_nat 1384 (by decide), bv64_add_ofNat GP_BASE 1384 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v8 := (v7.setMem 0x2568#64 (v7.getReg rZero)).setPC (v7.pc + 4)
        have hv8_pc : v8.pc = BitVec.ofNat 64 (0x1324 + 4 * 8) := by simp only [v8, hv7_pc, pc_setPC, bv64_add_4_mul 0x1324 7 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 8) (addr := 0x2570) rfl hv8_pc (by decide)
          (by simp only [v8, v7, v6, v5, MachineState.getReg_setPC, getReg_setMem, hv4_gp, sext12_nat 1392 (by decide), bv64_add_ofNat GP_BASE 1392 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v9 := (v8.setMem 0x2570#64 (v8.getReg rZero)).setPC (v8.pc + 4)
        have hv9_pc : v9.pc = BitVec.ofNat 64 (0x1324 + 4 * 9) := by simp only [v9, hv8_pc, pc_setPC, bv64_add_4_mul 0x1324 8 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 9) (addr := 0x2578) rfl hv9_pc (by decide)
          (by simp only [v9, v8, v7, v6, v5, MachineState.getReg_setPC, getReg_setMem, hv4_gp, sext12_nat 1400 (by decide), bv64_add_ofNat GP_BASE 1400 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v10 := (v9.setMem 0x2578#64 (v9.getReg rZero)).setPC (v9.pc + 4)
        have hv10_pc : v10.pc = BitVec.ofNat 64 (0x1324 + 4 * 10) := by simp only [v10, hv9_pc, pc_setPC, bv64_add_4_mul 0x1324 9 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 10) rfl hv10_pc (by decide) trivial (by decide) rfl ?_
        set v11 := execInstrBr v10 (.ADDI rT0 rZero (imm12 0))
        have hv11_pc : v11.pc = BitVec.ofNat 64 (0x1324 + 4 * 11) := by simp only [v11, execInstrBr, hv10_pc, pc_setPC, bv64_add_4_mul 0x1324 10 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 11) rfl hv11_pc (by decide) trivial (by decide) rfl ?_
        set v12 := execInstrBr v11 (.ADDI rA0 rGp (imm12 1024))
        have hv12_pc : v12.pc = BitVec.ofNat 64 (0x1324 + 4 * 12) := by simp only [v12, execInstrBr, hv11_pc, pc_setPC, bv64_add_4_mul 0x1324 11 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 12) rfl hv12_pc (by decide) trivial (by decide) rfl ?_
        set v13 := execInstrBr v12 (.ADDI rA1 rZero (imm12 384))
        have hv13_pc : v13.pc = BitVec.ofNat 64 (0x1324 + 4 * 13) := by simp only [v13, execInstrBr, hv12_pc, pc_setPC, bv64_add_4_mul 0x1324 12 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 13) rfl hv13_pc (by decide) trivial (by decide) rfl ?_
        set v14 := execInstrBr v13 (.ADDI rA2 rGp (imm12 64))
        have hv14_pc : v14.pc = BitVec.ofNat 64 (0x1324 + 4 * 14) := by simp only [v14, execInstrBr, hv13_pc, pc_setPC, bv64_add_4_mul 0x1324 13 (by decide)]
        have hv14_t0 : v14.getReg rT0 = 0#64 := by
          simp only [v14, v13, v12, v11, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
            reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 0 (by decide)]
        have hv14_a0 : v14.getReg rA0 = BitVec.ofNat 64 0x2400 := by
          simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getReg_setPC,
            getReg_setMem, reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
            reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
            hv4_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]
        have hv14_a1 : v14.getReg rA1 = BitVec.ofNat 64 384 := by
          simp only [v14, v13, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 384 (by decide)]
        have hv14_a2 : v14.getReg rA2 = BitVec.ofNat 64 0x2040 := by
          simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getReg_setPC,
            getReg_setMem, reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
            reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
            hv4_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]
        have hv14_val : hashArgumentsValid v14 = true :=
          hashArgumentsValid_of_nat v14 0x2400 384 0x2040 hv14_a0 hv14_a1 hv14_a2 (by decide) (by decide) (by decide)
            hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hv14_mem_ne : ∀ a, a ≠ 0x2400#64 → a ≠ 0x2408#64 → a ≠ 0x2560#64 → a ≠ 0x2568#64 →
            a ≠ 0x2570#64 → a ≠ 0x2578#64 → v14.getMem a = sw.getMem a := fun a h1 h2 h3 h4 h5 h6 => by
          simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getMem_setPC,
            MachineState.getMem_setReg, MachineState.getMem_setMem_ne h6, MachineState.getMem_setMem_ne h5,
            MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
            MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hv4_mem]
        have hv14_in : hashInput v14 = qWotsCompress l tree leaf ends := by
          apply hashInput_qbuf6_wots v14 l tree leaf ends hv14_a0 hv14_a1
          · simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2578#64),
              MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2570#64),
              MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2568#64),
              MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2560#64),
              MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2408#64),
              MachineState.getMem_setMem_eq, hv4_t1]
          · simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getMem_setPC,
              MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2578#64),
              MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2570#64),
              MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2568#64),
              MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x2560#64),
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
              hv4_reg rS3 (by decide) (by decide), hsp5_s3]
          · intro j; have hj := j.isLt; dsimp [WOTS_LEN] at hj
            rw [hv14_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
                  (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
                  (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
                hv14_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
                  (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
                  (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))]
            exact hsw_ends j
          · simp only [v14, v13, v12, v11, v10, v9, v8, v7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2578#64),
              MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2570#64),
              MachineState.getMem_setMem_ne (by decide : 0x2560#64 ≠ 0x2568#64), MachineState.getMem_setMem_eq, getReg_x0]
          · simp only [v14, v13, v12, v11, v10, v9, v8, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2568#64 ≠ 0x2578#64),
              MachineState.getMem_setMem_ne (by decide : 0x2568#64 ≠ 0x2570#64), MachineState.getMem_setMem_eq, getReg_x0]
          · simp only [v14, v13, v12, v11, v10, v9, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne (by decide : 0x2570#64 ≠ 0x2578#64), MachineState.getMem_setMem_eq, getReg_x0]
          · simp only [v14, v13, v12, v11, v10, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_eq, getReg_x0]
        refine RunsP.hash_at codeAt_verify_p5 (k := 14) rfl hv14_pc (by decide) hv14_t0 hv14_val hv14_in fun ans2 => ?_
        set v15 := writeHash v14 ans2
        have hv15_pc : v15.pc = BitVec.ofNat 64 (0x1324 + 4 * 15) := by
          rw [pc_writeHash, hv14_pc, bv64_add_4_mul 0x1324 14 (by decide)]
        have hv15_reg : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
            v15.getReg r = sp5.getReg r := fun r h1 h2 h3 h4 h5 h6 => by
          rw [writeHash_getReg]
          simp only [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, execInstrBr, MachineState.getReg_setPC,
            getReg_setMem, reg_ne_get h6.symm, reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h1.symm,
            hv4_reg r h2 h3]
        have hv15_gp : v15.getReg rGp = BitVec.ofNat 64 GP_BASE := by
          rw [hv15_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp5_gp]
        have hv15_out_v : MemAgree OutsideVerifyScratch s v15 := by
          intro a ha
          have hwh := MemAgree.writeHash (P := OutsideVerifyScratch) (ans := ans2) hv14_a2
            hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            (fun h => by have := h.1; dsimp [Outside] at this; omega)
            (fun h => by have := h.1; dsimp [Outside] at this; omega)
            (fun h => by have := h.1; dsimp [Outside] at this; omega)
            (fun h => by have := h.1; dsimp [Outside] at this; omega)
          rw [hwh a ha]
          have hne : ∀ m : Nat, 0x2400 ≤ m → m < 0x2580 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
            have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
            have := ha.1; dsimp [Outside] at this; omega
          rw [hv14_mem_ne a (hne 0x2400 (by decide) (by decide)) (hne 0x2408 (by decide) (by decide))
                (hne 0x2560 (by decide) (by decide)) (hne 0x2568 (by decide) (by decide))
                (hne 0x2570 (by decide) (by decide)) (hne 0x2578 (by decide) (by decide)),
              hsw_agree a ⟨by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega,
                           by have := ha.1; dsimp [Outside] at this ⊢; omega⟩,
              hs44_out_v a ha]
        -- `verifyPhase5[15..23]` (9 steps) -> `subMerkleClimb` (`0x1490`)
        rw [show tail3S = (((((((((((9 + 22 * 9) + (6 + k * VF_HT_ITER_STEPS)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by dsimp [tail3S]; omega,
            show tail3C = (((((((((((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + (6 + k * VF_HT_ITER_CYCS)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by dsimp [tail3C]; omega]
        refine RunsP.step_ld codeAt_verify_p5 (k := 15) (addr := 0x2040) rfl hv15_pc (by decide)
          (by rw [hv15_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.1 ?_
        set v16 := (v15.setReg rS0 (v15.getMem 0x2040#64)).setPC (v15.pc + 4)
        have hv16_pc : v16.pc = BitVec.ofNat 64 (0x1324 + 4 * 16) := by simp only [v16, hv15_pc, pc_setPC, bv64_add_4_mul 0x1324 15 (by decide)]
        refine RunsP.step_ld codeAt_verify_p5 (k := 16) (addr := 0x2048) rfl hv16_pc (by decide)
          (by simp only [v16, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
                hv15_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.1 ?_
        set v17 := (v16.setReg rS1 (v16.getMem 0x2048#64)).setPC (v16.pc + 4)
        have hv17_pc : v17.pc = BitVec.ofNat 64 (0x1324 + 4 * 17) := by simp only [v17, hv16_pc, pc_setPC, bv64_add_4_mul 0x1324 16 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 17) rfl hv17_pc (by decide) trivial (by decide) rfl ?_
        set v18 := execInstrBr v17 (.SLLI rA3 rS5 8#6)
        have hv18_pc : v18.pc = BitVec.ofNat 64 (0x1324 + 4 * 18) := by simp only [v18, execInstrBr, hv17_pc, pc_setPC, bv64_add_4_mul 0x1324 17 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 18) rfl hv18_pc (by decide) trivial (by decide) rfl ?_
        set v19 := execInstrBr v18 (.ORI rA3 rA3 (imm12 11))
        have hv19_pc : v19.pc = BitVec.ofNat 64 (0x1324 + 4 * 19) := by simp only [v19, execInstrBr, hv18_pc, pc_setPC, bv64_add_4_mul 0x1324 18 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 19) rfl hv19_pc (by decide) trivial (by decide) rfl ?_
        set v20 := execInstrBr v19 (.ADDI rA4 rS3 (imm12 0))
        have hv20_pc : v20.pc = BitVec.ofNat 64 (0x1324 + 4 * 20) := by simp only [v20, execInstrBr, hv19_pc, pc_setPC, bv64_add_4_mul 0x1324 19 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 20) rfl hv20_pc (by decide) trivial (by decide) rfl ?_
        set v21 := execInstrBr v20 (.ADDI rA5 rS10 (imm12 0))
        have hv21_pc : v21.pc = BitVec.ofNat 64 (0x1324 + 4 * 21) := by simp only [v21, execInstrBr, hv20_pc, pc_setPC, bv64_add_4_mul 0x1324 20 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 21) rfl hv21_pc (by decide) trivial (by decide) rfl ?_
        set v22 := execInstrBr v21 (.ADDI rA6 rS4 (imm12 0))
        have hv22_pc : v22.pc = BitVec.ofNat 64 (0x1324 + 4 * 22) := by simp only [v22, execInstrBr, hv21_pc, pc_setPC, bv64_add_4_mul 0x1324 21 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 22) rfl hv22_pc (by decide) trivial (by decide) rfl ?_
        set v23 := execInstrBr v22 (.ADDI rA7 rZero (imm12 16))
        have hv23_pc : v23.pc = BitVec.ofNat 64 (0x1324 + 4 * 23) := by simp only [v23, execInstrBr, hv22_pc, pc_setPC, bv64_add_4_mul 0x1324 22 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 23) rfl hv23_pc (by decide)
          (supported_of_codeAt codeAt_verify_p5 (k := 23) rfl) (by decide) rfl ?_
        set v24_call := execInstrBr v23 (.JAL rRa (imm21 272))
        have hv24c_pc : v24_call.pc = BitVec.ofNat 64 0x1490 := by
          simp only [v24_call, execInstrBr, pc_setPC, hv23_pc]
          rw [bv64_add_sext21 (0x1324 + 4 * 23) 272 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hv24c_reg : ∀ r, r ≠ rRa → r ≠ rS0 → r ≠ rS1 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 → r ≠ rA7 →
            v24_call.getReg r = v15.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
          simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get h1.symm, reg_ne_get h8.symm, reg_ne_get h7.symm, reg_ne_get h6.symm,
            reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
        have hv24c_mem : ∀ a, v24_call.getMem a = v15.getMem a := fun a => by
          simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr,
            MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hmc := subMerkleClimb_runs (retPC := 0x1324 + 4 * 24) (tree := tree) (H := hp)
          (idx := leaf) (hShift := 16) (authPtr := 2112 + 480 * l + 336)
          (baseHdr := (BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 11)
          (node := hashLoNode ans2) (auth := sig.htAuth ⟨l, hl_lt⟩)
          codeAt_verify_merkleClimb (by decide) hhp_bd.1 (by omega) htr_lt (by omega)
          (by decide) (by decide) (by decide) (by omega)
          (fun j hj => by unfold OutsideScratch Outside QBUF1_BASE; dsimp [HT_LAYERS] at hl_lt; omega)
          (by dsimp [MEMORY_BYTES, HT_LAYERS] at hl_lt ⊢; omega)
          (qXmssNode_hdr_or_bridge l tree hl256 htr_lt) hv24c_pc
          (by rw [hv24c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv15_gp])
          (by simp only [v24_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
                hv23_pc, bv64_add_4_mul 0x1324 23 (by decide)])
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rA7 ≠ rA3 by decide),
                reg_ne_get (show rA6 ≠ rA3 by decide), reg_ne_get (show rA5 ≠ rA3 by decide),
                reg_ne_get (show rA4 ≠ rA3 by decide), reg_eq_get (show rA3 ≠ .x0 by decide),
                reg_ne_get (show rS1 ≠ rS5 by decide), reg_ne_get (show rS0 ≠ rS5 by decide),
                hv15_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp5_s5,
                show (8#6 : BitVec 6).toNat = 8 by decide, sext12_nat 11 (by decide)])
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rA7 ≠ rA4 by decide),
                reg_ne_get (show rA6 ≠ rA4 by decide), reg_ne_get (show rA5 ≠ rA4 by decide),
                reg_eq_get (show rA4 ≠ .x0 by decide), reg_ne_get (show rA3 ≠ rS3 by decide),
                reg_ne_get (show rS1 ≠ rS3 by decide), reg_ne_get (show rS0 ≠ rS3 by decide),
                hv15_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp5_s3,
                sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rA7 ≠ rA5 by decide),
                reg_ne_get (show rA6 ≠ rA5 by decide), reg_eq_get (show rA5 ≠ .x0 by decide),
                reg_ne_get (show rA4 ≠ rS10 by decide), reg_ne_get (show rA3 ≠ rS10 by decide),
                reg_ne_get (show rS1 ≠ rS10 by decide), reg_ne_get (show rS0 ≠ rS10 by decide),
                hv15_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hsp5_reg rS10 (by decide) (by decide) (by decide), hsw_reg rS10 (by simp),
                hs44_reg rS10 (by decide) (by decide) (by decide) (by decide) (by decide),
                hs37_reg rS10 (by decide), hs35_reg_s15 rS10 (by simp),
                hs15_reg rS10 (by decide) (by decide) (by decide) (by decide), hs9_s10,
                sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rA7 ≠ rA6 by decide),
                reg_eq_get (show rA6 ≠ .x0 by decide), reg_ne_get (show rA5 ≠ rS4 by decide),
                reg_ne_get (show rA4 ≠ rS4 by decide), reg_ne_get (show rA3 ≠ rS4 by decide),
                reg_ne_get (show rS1 ≠ rS4 by decide), reg_ne_get (show rS0 ≠ rS4 by decide),
                hv15_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsp5_s4,
                sext12_nat 0 (by decide), BitVec.add_zero])
          (by simp only [v24_call, v23, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rA7 by decide), reg_eq_get (show rA7 ≠ .x0 by decide),
                getReg_x0, bv64_zero_imm12 16 (by decide)])
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rS0 by decide), reg_ne_get (show rA7 ≠ rS0 by decide),
                reg_ne_get (show rA6 ≠ rS0 by decide), reg_ne_get (show rA5 ≠ rS0 by decide),
                reg_ne_get (show rA4 ≠ rS0 by decide), reg_ne_get (show rA3 ≠ rS0 by decide),
                reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide)]
              rw [writeHash_getMem_0 v14 ans2 0x2040 hv14_a2 hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
              exact wordOf256_0_eq_nodeLo ans2)
          (by simp only [v24_call, v23, v22, v21, v20, v19, v18, v17, v16, execInstrBr, MachineState.getReg_setPC,
                reg_ne_get (show rRa ≠ rS1 by decide), reg_ne_get (show rA7 ≠ rS1 by decide),
                reg_ne_get (show rA6 ≠ rS1 by decide), reg_ne_get (show rA5 ≠ rS1 by decide),
                reg_ne_get (show rA4 ≠ rS1 by decide), reg_ne_get (show rA3 ≠ rS1 by decide),
                reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg]
              rw [writeHash_getMem_1 v14 ans2 0x2040 hv14_a2 hbd_ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
              exact wordOf256_1_eq_nodeHi ans2)
          (by rw [hv24c_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hv15_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hsp5_reg rS2 (by decide) (by decide) (by decide), hsw_s2])
          (fun i => by
            have hi := i.isLt; dsimp [HT_LAYERS] at hl_lt
            have hlt1 : 2112 + 480 * l + 336 + 16 * i.val + 8 < 4500 := by
              have h4_eq : layerHp 4 = 7 := rfl
              have hi_lt : i.val < layerHp l := i.isLt
              by_cases h4 : l = 4
              · rw [h4, h4_eq] at hi_lt; omega
              · have h9 : layerHp l = 9 := by unfold layerHp; rw [if_neg h4]
                rw [h9] at hi_lt; omega
            rw [hv24c_mem, hv24c_mem,
                hv15_out_v _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩),
                hv15_out_v _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩)]
            exact hvin.sig_htAuth ⟨l, hl_lt⟩ i)
        refine RunsP.bind (hmc.conseq (fun _ _ h => h) (by omega)
          (by have := Nat.mul_le_mul_left (21 + ORACLE_QUERY_RISCV_CYCLES) hhp_bd.2; omega)) ?_
        intro nextRoot v24 hv24
        rcases hv24 with ⟨hv24_pc, hv24_s0, hv24_s1, hv24_s2, hv24_reg, hv24_agree⟩
        have hv24_reg_sp5 : ∀ r, r = rGp ∨ r = rSp ∨ r = rS3 ∨ r = rS5 ∨ r = rS7 ∨ r = rS8 →
            v24.getReg r = sp5.getReg r := by
          intro r hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rw [hv24_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hv24c_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hv15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        have hv24_gp : v24.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hv24_reg_sp5 rGp (by simp), hsp5_gp]
        -- `verifyPhase5[24..29]` (6 steps): store CUR, s9 = s3, s5 += 1, BNE s5, 5, -436
        rw [show 6 + k * VF_HT_ITER_STEPS = ((((((k * VF_HT_ITER_STEPS) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            show 6 + k * VF_HT_ITER_CYCS = ((((((k * VF_HT_ITER_CYCS) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
        refine RunsP.step_sd codeAt_verify_p5 (k := 24) (addr := 0x20A0) rfl hv24_pc (by decide)
          (by rw [hv24_gp, sext12_nat 160 (by decide), bv64_add_ofNat GP_BASE 160 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v25 := (v24.setMem 0x20A0#64 (v24.getReg rS0)).setPC (v24.pc + 4)
        have hv25_pc : v25.pc = BitVec.ofNat 64 (0x1324 + 4 * 25) := by simp only [v25, hv24_pc, pc_setPC, bv64_add_4_mul 0x1324 24 (by decide)]
        refine RunsP.step_sd codeAt_verify_p5 (k := 25) (addr := 0x20A8) rfl hv25_pc (by decide)
          (by simp only [v25, MachineState.getReg_setPC, getReg_setMem, hv24_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)])
          (by decide) hbd_ht.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set v26 := (v25.setMem 0x20A8#64 (v25.getReg rS1)).setPC (v25.pc + 4)
        have hv26_pc : v26.pc = BitVec.ofNat 64 (0x1324 + 4 * 26) := by simp only [v26, hv25_pc, pc_setPC, bv64_add_4_mul 0x1324 25 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 26) rfl hv26_pc (by decide) trivial (by decide) rfl ?_
        set v27 := execInstrBr v26 (.ADDI rS9 rS3 (imm12 0))
        have hv27_pc : v27.pc = BitVec.ofNat 64 (0x1324 + 4 * 27) := by simp only [v27, execInstrBr, hv26_pc, pc_setPC, bv64_add_4_mul 0x1324 26 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 27) rfl hv27_pc (by decide) trivial (by decide) rfl ?_
        set v28 := execInstrBr v27 (.ADDI rS5 rS5 (imm12 1))
        have hv28_pc : v28.pc = BitVec.ofNat 64 (0x1324 + 4 * 28) := by simp only [v28, execInstrBr, hv27_pc, pc_setPC, bv64_add_4_mul 0x1324 27 (by decide)]
        refine RunsP.step_alu codeAt_verify_p5 (k := 28) rfl hv28_pc (by decide) trivial (by decide) rfl ?_
        set v29 := execInstrBr v28 (.ADDI rT1 rZero (imm12 5))
        have hv29_pc : v29.pc = BitVec.ofNat 64 (0x1324 + 4 * 29) := by simp only [v29, execInstrBr, hv28_pc, pc_setPC, bv64_add_4_mul 0x1324 28 (by decide)]
        have hv29_s5 : v29.getReg rS5 = BitVec.ofNat 64 (l + 1) := by
          simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rT1 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide),
            reg_ne_get (show rS9 ≠ rS5 by decide), hv24_reg_sp5 rS5 (by simp), hsp5_s5,
            sext12_nat 1 (by decide), bv64_add_ofNat l 1 (by omega)]
        have hv29_t1 : v29.getReg rT1 = BitVec.ofNat 64 5 := by
          simp only [v29, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 5 (by decide)]
        have hv29_reg : ∀ r, r ≠ rT1 → r ≠ rS5 → r ≠ rS9 → v29.getReg r = v24.getReg r := fun r h1 h2 h3 => by
          simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
        have hv29_out_v : MemAgree OutsideVerifyScratch s v29 := by
          intro a ha
          have hne0 : a ≠ 0x20A0#64 := fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
            have := ha.1; dsimp [Outside] at this; omega
          have hne1 : a ≠ 0x20A8#64 := fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
            have := ha.1; dsimp [Outside] at this; omega
          simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0,
            hv24_agree a (by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega),
            hv24c_mem, hv15_out_v a ha]
        refine RunsP.step_alu codeAt_verify_p5 (k := 29) rfl hv29_pc (by decide)
          (supported_of_codeAt codeAt_verify_p5 (k := 29) rfl) (by decide) rfl ?_
        set v30 := execInstrBr v29 (.BNE rS5 rT1 (imm13 (-436)))
        cases k with
        | zero =>
          have hl4 : l + 1 = 5 := by dsimp [HT_LAYERS] at hsum; omega
          have hbne : (BitVec.ofNat 64 (l + 1) != BitVec.ofNat 64 5) = false := by rw [hl4]; decide
          have hv30_pc : v30.pc = BitVec.ofNat 64 (0x1324 + 4 * 30) := by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, Bool.false_eq_true, ↓reduceIte,
              pc_setPC, hv29_pc, bv64_add_4_mul 0x1324 29 (by decide)]
          have hv30_reg : ∀ r, v30.getReg r = v29.getReg r := fun r => by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
          have hv30_mem : ∀ a, v30.getMem a = v29.getMem a := fun a => by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
          simp only [verifyHtLoop, Nat.zero_mul]
          refine RunsP.ret ⟨hv30_pc, ?_, ?_, ?_⟩
          · rw [hv30_reg, hv29_reg rS0 (by decide) (by decide) (by decide), hv24_s0]
          · rw [hv30_reg, hv29_reg rS1 (by decide) (by decide) (by decide), hv24_s1]
          · intro a ha; rw [hv30_mem, hv29_out_v a ha]
        | succ k' =>
          have hl4 : l < 4 := by dsimp [HT_LAYERS] at hsum; omega
          have hhp9 : hp = 9 := by unfold hp layerHp; rw [if_neg (by omega)]
          have hbne : (BitVec.ofNat 64 (l + 1) != BitVec.ofNat 64 5) = true := by
            rw [bv64_bne_iff (l + 1) 5 (by omega) (by decide)]; simp; omega
          have hv30_pc : v30.pc = BitVec.ofNat 64 (0x11e4 + 4 * 0) := by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, ↓reduceIte, pc_setPC, hv29_pc]
            rw [bv64_add_sext13 (0x1324 + 4 * 29) (-436) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
          have hv30_reg : ∀ r, v30.getReg r = v29.getReg r := fun r => by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
          have hv30_mem : ∀ a, v30.getMem a = v29.getMem a := fun a => by
            simp only [v30, execInstrBr, hv29_s5, hv29_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
          have hv30_out : MemAgree OutsideVerifyScratch s v30 := fun a ha => (hv30_mem a).trans (hv29_out_v a ha)
          have hrec := ih (l + 1) (Nat.succ_pos k') (by omega) nextRoot v30 hv30_pc
            (by rw [hv30_reg, hv29_reg rGp (by decide) (by decide) (by decide), hv24_gp])
            (by rw [hv30_reg, hv29_reg rSp (by decide) (by decide) (by decide), hv24_reg_sp5 rSp (by simp), hsp5_sp])
            (by rw [hv30_reg, hv29_reg rS2 (by decide) (by decide) (by decide), hv24_s2]
                exact congrArg (BitVec.ofNat 64) (by omega))
            (by rw [hv30_reg, hv29_s5])
            (by rw [hv30_reg, hv29_reg rS7 (by decide) (by decide) (by decide), hv24_reg_sp5 rS7 (by simp), hsp5_s7])
            (by rw [hv30_reg, hv29_reg rS8 (by decide) (by decide) (by decide), hv24_reg_sp5 rS8 (by simp), hsp5_s8])
            (by rw [hv30_reg]
                simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                  reg_ne_get (show rT1 ≠ rS9 by decide), reg_ne_get (show rS5 ≠ rS9 by decide),
                  reg_eq_get (show rS9 ≠ .x0 by decide), hv24_reg_sp5 rS3 (by simp), hsp5_s3,
                  sext12_nat 0 (by decide), BitVec.add_zero]
                dsimp [tree]; rw [← htr_eq, hnext_pos hl4])
            (by rw [hv30_mem]
                simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                  MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x20A8#64),
                  MachineState.getMem_setMem_eq, hv24_s0])
            (by rw [hv30_mem]
                simp only [v29, v28, v27, v26, v25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
                  MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hv24_s1])
            (by rw [hv30_out 4480#64 (by exact ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩), hw0])
            (by rw [hv30_out 4488#64 (by exact ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩), hw1])
            (hvin.of_memAgree hv30_out)
          refine hrec.conseq_post fun res s' hs' => ?_
          cases res with
          | none => exact hs'
          | some topRoot => exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, hv30_out.trans hs'.2.2.2⟩
      · -- Sum != 830 -> BNE taken -> `v_fail` (`0x13b8`)! (2 steps ≤ tail2S)
        have hbne_spec : (wotsDigitSum d != WOTS_TARGET) = true := by
          simp [bne, beq_iff_eq, hhit]
        simp only [hbne_spec, ↓reduceIte]
        have hne830 : (BitVec.ofNat 64 (wotsDigitSum d) != BitVec.ofNat 64 830) = true := by
          rw [bv64_bne_iff (wotsDigitSum d) 830 hsum_le (by decide)]; simp; exact hhit
        refine RunsP.conseq (s1 := 2) (c1 := 2) ?_ (fun _ _ h => h)
          (by dsimp [tail2S]; omega) (by dsimp [tail2C]; omega)
        refine RunsP.step_alu codeAt_verify_p3 (k := 35) rfl hs35_pc (by decide) trivial (by decide) rfl ?_
        set s36 := execInstrBr s35 (.ADDI rT1 rZero (imm12 830))
        have hs36_pc : s36.pc = BitVec.ofNat 64 (0x11e4 + 4 * 36) := by simp only [s36, execInstrBr, hs35_pc, pc_setPC, bv64_add_4_mul 0x11e4 35 (by decide)]
        have hs36_a0 : s36.getReg rA0 = BitVec.ofNat 64 (wotsDigitSum d) := by
          simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rA0 by decide), hs35_a0]
        have hs36_t1 : s36.getReg rT1 = BitVec.ofNat 64 830 := by
          simp only [s36, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 830 (by decide)]
        refine RunsP.step_alu codeAt_verify_p3 (k := 36) rfl hs36_pc (by decide)
          (supported_of_codeAt codeAt_verify_p3 (k := 36) rfl) (by decide) rfl ?_
        refine RunsP.ret ?_
        simp only [execInstrBr, hs36_a0, hs36_t1, hne830, ↓reduceIte, pc_setPC, hs36_pc]
        rw [bv64_add_sext13 (0x11e4 + 4 * 36) 324 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    -- [0..8] branch on `l == 4` -> `hfrom9`!
    set from9S := 6 + 17 + 6 + 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6 + k * VF_HT_ITER_STEPS
    set from9C := 6 + 17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 +
      (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6 + k * VF_HT_ITER_CYCS
    have h5_add : ∀ n : Nat, 5 + n = ((((n + 1) + 1) + 1) + 1) + 1 := fun n => by omega
    have h6_add : ∀ n : Nat, 6 + n = (((((n + 1) + 1) + 1) + 1) + 1) + 1 := fun n => by omega
    by_cases hl4 : l = 4
    · -- `l = 4` (`hp = 7`): `[0], [1] (taken -> [6]), [6..8]` (5 steps ≤ 6)
      have hhp7 : hp = 7 := by unfold hp layerHp; rw [if_pos hl4]
      refine RunsP.conseq (s1 := 5 + from9S) (c1 := 5 + from9C) ?_ (fun _ _ h => h)
        (by rw [show (k + 1) * VF_HT_ITER_STEPS = k * VF_HT_ITER_STEPS + VF_HT_ITER_STEPS by rw [Nat.add_mul, Nat.one_mul]]
            dsimp [from9S, VF_HT_ITER_STEPS]; omega)
        (by rw [show (k + 1) * VF_HT_ITER_CYCS = k * VF_HT_ITER_CYCS + VF_HT_ITER_CYCS by rw [Nat.add_mul, Nat.one_mul]]
            dsimp [from9C, VF_HT_ITER_CYCS]; omega)
      rw [h5_add from9S, h5_add from9C]
      refine RunsP.step_alu codeAt_verify_p3 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
      set s1 := execInstrBr s (.ADDI rT1 rZero (imm12 4))
      have hs1_pc : s1.pc = BitVec.ofNat 64 (0x11e4 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x11e4 0 (by decide)]
      have hs1_s5 : s1.getReg rS5 = 4#64 := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS5 by decide), hs5, hl4]
      have hs1_t1 : s1.getReg rT1 = 4#64 := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 4 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 1) rfl hs1_pc (by decide)
        (supported_of_codeAt codeAt_verify_p3 (k := 1) rfl) (by decide) rfl ?_
      set s6 := execInstrBr s1 (.BEQ rS5 rT1 (imm13 20))
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x11e4 + 4 * 6) := by
        simp only [s6, execInstrBr, hs1_s5, hs1_t1, show (4#64 == 4#64) = true by decide, ↓reduceIte, pc_setPC, hs1_pc]
        rw [bv64_add_sext13 (0x11e4 + 4 * 1) 20 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      refine RunsP.step_alu codeAt_verify_p3 (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
      set s7 := execInstrBr s6 (.ADDI rS10 rZero (imm12 7))
      have hs7_pc : s7.pc = BitVec.ofNat 64 (0x11e4 + 4 * 7) := by simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x11e4 6 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
      set s8 := execInstrBr s7 (.SRLI rS3 rS9 7#6)
      have hs8_pc : s8.pc = BitVec.ofNat 64 (0x11e4 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x11e4 7 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 8) rfl hs8_pc (by decide) trivial (by decide) rfl ?_
      set s9 := execInstrBr s8 (.ANDI rS4 rS9 (imm12 127))
      have hs9_pc : s9.pc = BitVec.ofNat 64 (0x11e4 + 4 * 9) := by simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul 0x11e4 8 (by decide)]
      have hs6_reg : ∀ r, r ≠ rT1 → s6.getReg r = s.getReg r := fun r hr => by
        simp only [s6, execInstrBr, hs1_s5, hs1_t1, show (4#64 == 4#64) = true by decide, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      refine hfrom9 s9 hs9_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS4 ≠ rS10 by decide), reg_ne_get (show rS3 ≠ rS10 by decide),
          reg_eq_get (show rS10 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 7 (by decide), hhp7]
      · simp only [s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS4 ≠ rS3 by decide), reg_eq_get (show rS3 ≠ .x0 by decide),
          reg_ne_get (show rS10 ≠ rS9 by decide), hs6_reg rS9 (by decide), hs9,
          show (7#6 : BitVec 6).toNat = 7 by decide, bv64_shr_ofNat (pos >>> (9 * l)) 7 hcur_lt,
          ← Nat.shiftRight_eq_div_pow]
        dsimp [tree]; rw [← htr_eq]; unfold layerHp; rw [if_pos hl4]
      · simp only [s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rS4 ≠ .x0 by decide), reg_ne_get (show rS3 ≠ rS9 by decide),
          reg_ne_get (show rS10 ≠ rS9 by decide), hs6_reg rS9 (by decide), hs9, sext12_nat 127 (by decide)]
        have h1 := bv64_andi_pow2_sub1 (pos >>> (9 * l)) 7 hcur_lt (by decide) (by decide)
        dsimp [leaf]; rw [← hlf_eq]; unfold layerHp; rw [if_pos hl4]; simpa using h1
      · intro r h1 h2 h3 h4
        simp only [s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h4.symm, hs6_reg r h1]
      · intro a
        simp only [s9, s8, s7, s6, execInstrBr, hs1_s5, hs1_t1, show (4#64 == 4#64) = true by decide,
          ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · -- `l < 4` (`hp = 9`): `[0..5]` (6 steps)
      have hhp9 : hp = 9 := by unfold hp layerHp; rw [if_neg hl4]
      have hiterS : VF_HT_ITER_STEPS = 6 + (6 + 17 + 6 + 3 + 237 + 9 + VF_HT_WOTS_STEPS + 3 + 15 + 9 + (9 + 22 * 9) + 6) := rfl
      have hiterC : VF_HT_ITER_CYCS = 6 + (6 + 17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 3 + 237 + 9 + VF_HT_WOTS_CYCS + 3 +
          (14 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 9 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * 9) + 6) := rfl
      have h6S : (k + 1) * VF_HT_ITER_STEPS = 6 + from9S := by
        rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterS]
        dsimp only [from9S]; ac_rfl
      have h6C : (k + 1) * VF_HT_ITER_CYCS = 6 + from9C := by
        rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterC]
        dsimp only [from9C]; ac_rfl
      rw [h6S, h6C, h6_add from9S, h6_add from9C]
      refine RunsP.step_alu codeAt_verify_p3 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
      set s1 := execInstrBr s (.ADDI rT1 rZero (imm12 4))
      have hs1_pc : s1.pc = BitVec.ofNat 64 (0x11e4 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x11e4 0 (by decide)]
      have hs1_s5 : s1.getReg rS5 = BitVec.ofNat 64 l := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS5 by decide), hs5]
      have hs1_t1 : s1.getReg rT1 = BitVec.ofNat 64 4 := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 4 (by decide)]
      have hbeq : (BitVec.ofNat 64 l == BitVec.ofNat 64 4) = false := by
        rw [bv64_beq_iff l 4 (by omega) (by decide)]; simp [hl4]
      refine RunsP.step_alu codeAt_verify_p3 (k := 1) rfl hs1_pc (by decide)
        (supported_of_codeAt codeAt_verify_p3 (k := 1) rfl) (by decide) rfl ?_
      set s2 := execInstrBr s1 (.BEQ rS5 rT1 (imm13 20))
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x11e4 + 4 * 2) := by
        simp only [s2, execInstrBr, hs1_s5, hs1_t1, hbeq, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs1_pc, bv64_add_4_mul 0x11e4 1 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
      set s3 := execInstrBr s2 (.ADDI rS10 rZero (imm12 9))
      have hs3_pc : s3.pc = BitVec.ofNat 64 (0x11e4 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x11e4 2 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 3) rfl hs3_pc (by decide) trivial (by decide) rfl ?_
      set s4 := execInstrBr s3 (.SRLI rS3 rS9 9#6)
      have hs4_pc : s4.pc = BitVec.ofNat 64 (0x11e4 + 4 * 4) := by simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul 0x11e4 3 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
      set s5 := execInstrBr s4 (.ANDI rS4 rS9 (imm12 511))
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x11e4 + 4 * 5) := by simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x11e4 4 (by decide)]
      refine RunsP.step_alu codeAt_verify_p3 (k := 5) rfl hs5_pc (by decide)
        (supported_of_codeAt codeAt_verify_p3 (k := 5) rfl) (by decide) rfl ?_
      set s9 := execInstrBr s5 (.JAL rZero (imm21 16))
      have hs9_pc : s9.pc = BitVec.ofNat 64 (0x11e4 + 4 * 9) := by
        simp only [s9, execInstrBr, pc_setPC, hs5_pc]
        rw [bv64_add_sext21 (0x11e4 + 4 * 5) 16 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs2_reg : ∀ r, r ≠ rT1 → s2.getReg r = s.getReg r := fun r hr => by
        simp only [s2, execInstrBr, hs1_s5, hs1_t1, hbeq, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      refine hfrom9 s9 hs9_pc ?_ ?_ ?_ ?_ ?_
      · simp only [s9, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS4 ≠ rS10 by decide), reg_ne_get (show rS3 ≠ rS10 by decide),
          reg_eq_get (show rS10 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 9 (by decide), hhp9]
      · simp only [s9, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS4 ≠ rS3 by decide), reg_eq_get (show rS3 ≠ .x0 by decide),
          reg_ne_get (show rS10 ≠ rS9 by decide), hs2_reg rS9 (by decide), hs9,
          show (9#6 : BitVec 6).toNat = 9 by decide, bv64_shr_ofNat (pos >>> (9 * l)) 9 hcur_lt,
          ← Nat.shiftRight_eq_div_pow]
        dsimp [tree]; rw [← htr_eq]; unfold layerHp; rw [if_neg hl4]
      · simp only [s9, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_eq_get (show rS4 ≠ .x0 by decide), reg_ne_get (show rS3 ≠ rS9 by decide),
          reg_ne_get (show rS10 ≠ rS9 by decide), hs2_reg rS9 (by decide), hs9, sext12_nat 511 (by decide)]
        have h1 := bv64_andi_pow2_sub1 (pos >>> (9 * l)) 9 hcur_lt (by decide) (by decide)
        dsimp [leaf]; rw [← hlf_eq]; unfold layerHp; rw [if_neg hl4]; simpa using h1
      · intro r h1 h2 h3 h4
        simp only [s9, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h4.symm, hs2_reg r h1]
      · intro a
        simp only [s9, s5, s4, s3, s2, execInstrBr, hs1_s5, hs1_t1, hbeq, Bool.false_eq_true,
          ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

/-! ### 2. Top-Level `verify_runs` and `verify_refines` -/

def VERIFY_MAX_STEPS : Nat :=
  17 + 6 + 20 + 6 + 19 + 9 * VF_FORS_ITER_STEPS + 24 + 5 * VF_HT_ITER_STEPS + 6
def VERIFY_MAX_CYCS  : Nat :=
  17 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 20 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 19 +
  9 * VF_FORS_ITER_CYCS + (23 + 3 * ORACLE_QUERY_RISCV_CYCLES) + 5 * VF_HT_ITER_CYCS + 6

/-- Declared verification cycle ceiling (`≤ 4414 * 200 = 882800`). -/
def VERIFY_CYCLE_BOUND : Nat := VERIFY_MAX_CYCS + 1

theorem verify_cycle_bound_le : VERIFY_CYCLE_BOUND ≤ SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE := by
  dsimp [VERIFY_CYCLE_BOUND, VERIFY_MAX_CYCS, VF_FORS_ITER_CYCS, VF_HT_ITER_CYCS,
    VF_HT_WOTS_CYCS, FORS_HEIGHT, ORACLE_QUERY_RISCV_CYCLES, SIG_BYTES, VERIFICATION_CYCLES_PER_BYTE]
  omega

/-- Helper for `verifyPhase2[41..64]` (`qForsCompress` + wctr unpack -> `0x11e4`). -/
private theorem verify_phase2_tail (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES)
    (tree0 leaf0 : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512)
    (forsRoots : Fin FORS_TREES → Node) (s : MachineState)
    (hpc : s.pc = BitVec.ofNat 64 (0x10e0 + 4 * 41))
    (hgp : s.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hs3 : s.getReg rS3 = BitVec.ofNat 64 tree0)
    (hs4 : s.getReg rS4 = BitVec.ofNat 64 leaf0)
    (hs11 : s.getReg rS11 = BitVec.ofNat 64 4480)
    (hfr : ∀ i : Fin FORS_TREES,
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (forsRoots i) ∧
      s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (forsRoots i)) :
    RunsP verifyImage s (queryH (qForsCompress tree0 leaf0 forsRoots))
      (fun ans s' =>
        s'.pc = BitVec.ofNat 64 (0x11e4 + 4 * 0) ∧
        s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
        s'.getReg rS5 = 0#64 ∧
        s'.getReg rS7 = nodeLo (wctrPackOfWords (s.getMem 4480#64) (s.getMem 4488#64)) ∧
        s'.getReg rS8 = nodeHi (wctrPackOfWords (s.getMem 4480#64) (s.getMem 4488#64)) ∧
        s'.getMem 0x20A0#64 = nodeLo (hashLoNode ans) ∧
        s'.getMem 0x20A8#64 = nodeHi (hashLoNode ans) ∧
        (∀ r, r = rSp ∨ r = rS2 ∨ r = rS9 → s'.getReg r = s.getReg r) ∧
        MemAgree OutsideVerifyScratch s s')
      24 (23 + 3 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hbd : 0x2400 + 8 ≤ MEMORY_BYTES ∧ 0x2408 + 8 ≤ MEMORY_BYTES ∧
      0x24A0 + 8 ≤ MEMORY_BYTES ∧ 0x24A8 + 8 ≤ MEMORY_BYTES ∧
      0x24B0 + 8 ≤ MEMORY_BYTES ∧ 0x24B8 + 8 ≤ MEMORY_BYTES ∧
      0x2400 + 192 ≤ MEMORY_BYTES ∧ 0x2040 + 32 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
      0x20A0 + 8 ≤ MEMORY_BYTES ∧ 0x20A8 + 8 ≤ MEMORY_BYTES ∧
      4480 + 8 ≤ MEMORY_BYTES ∧ 4488 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  rw [show (24 : Nat) = (((((((((((((11 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by decide,
      show 23 + 3 * ORACLE_QUERY_RISCV_CYCLES =
        (((((((((((((11 + ORACLE_QUERY_RISCV_CYCLES * (qForsCompress tree0 leaf0 forsRoots).blocks) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
          rw [show (qForsCompress tree0 leaf0 forsRoots).blocks = 3 by rfl]; omega]
  -- [41..52] setup QBUF6 for `qForsCompress`
  refine RunsP.step_alu codeAt_verify_p2 (k := 41) rfl hpc (by decide) trivial (by decide) rfl ?_
  set s42 := execInstrBr s (.SLLI rT1 rS4 16#6)
  have hs42_pc : s42.pc = BitVec.ofNat 64 (0x10e0 + 4 * 42) := by simp only [s42, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x10e0 41 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
  set s43 := execInstrBr s42 (.ORI rT1 rT1 (imm12 8))
  have hs43_pc : s43.pc = BitVec.ofNat 64 (0x10e0 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x10e0 42 (by decide)]
  have hs43_t1 : s43.getReg rT1 = hdr0 8 0 leaf0 0 := by
    simp only [s43, s42, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      hs4, show (16#6 : BitVec 6).toNat = 16 by decide, sext12_nat 8 (by decide)]
    exact hdr0_forsCompress_eq leaf0 hl0
  have hs43_reg : ∀ r, r ≠ rT1 → s43.getReg r = s.getReg r := fun r hr => by
    simp only [s43, s42, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
  have hs43_gp : s43.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs43_reg rGp (by decide), hgp]
  have hs43_mem : ∀ a, s43.getMem a = s.getMem a := fun a => by
    simp only [s43, s42, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine RunsP.step_sd codeAt_verify_p2 (k := 43) (addr := 0x2400) rfl hs43_pc (by decide)
    (by rw [hs43_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]) (by decide) hbd.1 ?_
  set s44 := (s43.setMem 0x2400#64 (s43.getReg rT1)).setPC (s43.pc + 4)
  have hs44_pc : s44.pc = BitVec.ofNat 64 (0x10e0 + 4 * 44) := by simp only [s44, hs43_pc, pc_setPC, bv64_add_4_mul 0x10e0 43 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 44) (addr := 0x2408) rfl hs44_pc (by decide)
    (by simp only [s44, MachineState.getReg_setPC, getReg_setMem, hs43_gp, sext12_nat 1032 (by decide), bv64_add_ofNat GP_BASE 1032 (by decide)])
    (by decide) hbd.2.1 ?_
  set s45 := (s44.setMem 0x2408#64 (s44.getReg rS3)).setPC (s44.pc + 4)
  have hs45_pc : s45.pc = BitVec.ofNat 64 (0x10e0 + 4 * 45) := by simp only [s45, hs44_pc, pc_setPC, bv64_add_4_mul 0x10e0 44 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 45) (addr := 0x24A0) rfl hs45_pc (by decide)
    (by simp only [s45, s44, MachineState.getReg_setPC, getReg_setMem, hs43_gp, sext12_nat 1184 (by decide), bv64_add_ofNat GP_BASE 1184 (by decide)])
    (by decide) hbd.2.2.1 ?_
  set s46 := (s45.setMem 0x24A0#64 (s45.getReg rZero)).setPC (s45.pc + 4)
  have hs46_pc : s46.pc = BitVec.ofNat 64 (0x10e0 + 4 * 46) := by simp only [s46, hs45_pc, pc_setPC, bv64_add_4_mul 0x10e0 45 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 46) (addr := 0x24A8) rfl hs46_pc (by decide)
    (by simp only [s46, s45, s44, MachineState.getReg_setPC, getReg_setMem, hs43_gp, sext12_nat 1192 (by decide), bv64_add_ofNat GP_BASE 1192 (by decide)])
    (by decide) hbd.2.2.2.1 ?_
  set s47 := (s46.setMem 0x24A8#64 (s46.getReg rZero)).setPC (s46.pc + 4)
  have hs47_pc : s47.pc = BitVec.ofNat 64 (0x10e0 + 4 * 47) := by simp only [s47, hs46_pc, pc_setPC, bv64_add_4_mul 0x10e0 46 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 47) (addr := 0x24B0) rfl hs47_pc (by decide)
    (by simp only [s47, s46, s45, s44, MachineState.getReg_setPC, getReg_setMem, hs43_gp, sext12_nat 1200 (by decide), bv64_add_ofNat GP_BASE 1200 (by decide)])
    (by decide) hbd.2.2.2.2.1 ?_
  set s48 := (s47.setMem 0x24B0#64 (s47.getReg rZero)).setPC (s47.pc + 4)
  have hs48_pc : s48.pc = BitVec.ofNat 64 (0x10e0 + 4 * 48) := by simp only [s48, hs47_pc, pc_setPC, bv64_add_4_mul 0x10e0 47 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 48) (addr := 0x24B8) rfl hs48_pc (by decide)
    (by simp only [s48, s47, s46, s45, s44, MachineState.getReg_setPC, getReg_setMem, hs43_gp, sext12_nat 1208 (by decide), bv64_add_ofNat GP_BASE 1208 (by decide)])
    (by decide) hbd.2.2.2.2.2.1 ?_
  set s49 := (s48.setMem 0x24B8#64 (s48.getReg rZero)).setPC (s48.pc + 4)
  have hs49_pc : s49.pc = BitVec.ofNat 64 (0x10e0 + 4 * 49) := by simp only [s49, hs48_pc, pc_setPC, bv64_add_4_mul 0x10e0 48 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 49) rfl hs49_pc (by decide) trivial (by decide) rfl ?_
  set s50 := execInstrBr s49 (.ADDI rT0 rZero (imm12 0))
  have hs50_pc : s50.pc = BitVec.ofNat 64 (0x10e0 + 4 * 50) := by simp only [s50, execInstrBr, hs49_pc, pc_setPC, bv64_add_4_mul 0x10e0 49 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 50) rfl hs50_pc (by decide) trivial (by decide) rfl ?_
  set s51 := execInstrBr s50 (.ADDI rA0 rGp (imm12 1024))
  have hs51_pc : s51.pc = BitVec.ofNat 64 (0x10e0 + 4 * 51) := by simp only [s51, execInstrBr, hs50_pc, pc_setPC, bv64_add_4_mul 0x10e0 50 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 51) rfl hs51_pc (by decide) trivial (by decide) rfl ?_
  set s52 := execInstrBr s51 (.ADDI rA1 rZero (imm12 192))
  have hs52_pc : s52.pc = BitVec.ofNat 64 (0x10e0 + 4 * 52) := by simp only [s52, execInstrBr, hs51_pc, pc_setPC, bv64_add_4_mul 0x10e0 51 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 52) rfl hs52_pc (by decide) trivial (by decide) rfl ?_
  set s53 := execInstrBr s52 (.ADDI rA2 rGp (imm12 64))
  have hs53_pc : s53.pc = BitVec.ofNat 64 (0x10e0 + 4 * 53) := by simp only [s53, execInstrBr, hs52_pc, pc_setPC, bv64_add_4_mul 0x10e0 52 (by decide)]
  have hs53_t0 : s53.getReg rT0 = 0#64 := by
    simp only [s53, s52, s51, s50, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rT0 by decide), reg_ne_get (show rA1 ≠ rT0 by decide),
      reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  have hs53_a0 : s53.getReg rA0 = BitVec.ofNat 64 0x2400 := by
    simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rA2 ≠ rA0 by decide), reg_ne_get (show rA1 ≠ rA0 by decide),
      reg_eq_get (show rA0 ≠ .x0 by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs43_gp, sext12_nat 1024 (by decide), bv64_add_ofNat GP_BASE 1024 (by decide)]
  have hs53_a1 : s53.getReg rA1 = BitVec.ofNat 64 192 := by
    simp only [s53, s52, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA2 ≠ rA1 by decide), reg_eq_get (show rA1 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 192 (by decide)]
  have hs53_a2 : s53.getReg rA2 = BitVec.ofNat 64 0x2040 := by
    simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_eq_get (show rA2 ≠ .x0 by decide), reg_ne_get (show rA1 ≠ rGp by decide),
      reg_ne_get (show rA0 ≠ rGp by decide), reg_ne_get (show rT0 ≠ rGp by decide),
      hs43_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]
  have hs53_val : hashArgumentsValid s53 = true :=
    hashArgumentsValid_of_nat s53 0x2400 192 0x2040 hs53_a0 hs53_a1 hs53_a2 (by decide) (by decide) (by decide)
      hbd.2.2.2.2.2.2.1 (by decide) hbd.2.2.2.2.2.2.2.1
  have hs53_mem_ne : ∀ a, a ≠ 0x2400#64 → a ≠ 0x2408#64 → a ≠ 0x24A0#64 → a ≠ 0x24A8#64 →
      a ≠ 0x24B0#64 → a ≠ 0x24B8#64 → s53.getMem a = s.getMem a := fun a h1 h2 h3 h4 h5 h6 => by
    simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne h6, MachineState.getMem_setMem_ne h5,
      MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hs43_mem]
  have hs53_in : hashInput s53 = qForsCompress tree0 leaf0 forsRoots := by
    apply hashInput_qbuf6_fors s53 tree0 leaf0 forsRoots hs53_a0 hs53_a1
    · simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24A8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x24A0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2400#64 ≠ 0x2408#64), MachineState.getMem_setMem_eq, hs43_t1]
    · simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24A8#64),
        MachineState.getMem_setMem_ne (by decide : 0x2408#64 ≠ 0x24A0#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs43_reg rS3 (by decide), hs3]
    · intro i; have hi := i.isLt; dsimp [FORS_TREES] at hi
      rw [hs53_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide)),
          hs53_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))
            (bv64_ne_ofNat (by omega) (by omega) (by decide)) (bv64_ne_ofNat (by omega) (by omega) (by decide))]
      exact hfr i
    · simp only [s53, s52, s51, s50, s49, s48, s47, s46, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24B0#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A0#64 ≠ 0x24A8#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s53, s52, s51, s50, s49, s48, s47, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24A8#64 ≠ 0x24B8#64),
        MachineState.getMem_setMem_ne (by decide : 0x24A8#64 ≠ 0x24B0#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s53, s52, s51, s50, s49, s48, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x24B0#64 ≠ 0x24B8#64), MachineState.getMem_setMem_eq, getReg_x0]
    · simp only [s53, s52, s51, s50, s49, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, getReg_x0]
  rw [← bind_pure (queryH (qForsCompress tree0 leaf0 forsRoots))]
  refine RunsP.hash_at codeAt_verify_p2 (k := 53) rfl hs53_pc (by decide) hs53_t0 hs53_val hs53_in fun ans => ?_
  set s54 := writeHash s53 ans
  have hs54_pc : s54.pc = BitVec.ofNat 64 (0x10e0 + 4 * 54) := by
    rw [pc_writeHash, hs53_pc, bv64_add_4_mul 0x10e0 53 (by decide)]
  have hs54_reg : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → s54.getReg r = s.getReg r := fun r h1 h2 h3 h4 h5 => by
    rw [writeHash_getReg]
    simp only [s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h1.symm, hs43_reg r h2]
  have hs54_gp : s54.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs54_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
  have hs54_s11 : s54.getReg rS11 = BitVec.ofNat 64 4480 := by
    rw [hs54_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide), hs11]
  have hs54_out_v : MemAgree OutsideVerifyScratch s s54 := by
    intro a ha
    have hwh := MemAgree.writeHash (P := OutsideVerifyScratch) (ans := ans) hs53_a2 hbd.2.2.2.2.2.2.2.1
      (fun h => by have := h.1; dsimp [Outside] at this; omega)
      (fun h => by have := h.1; dsimp [Outside] at this; omega)
      (fun h => by have := h.1; dsimp [Outside] at this; omega)
      (fun h => by have := h.1; dsimp [Outside] at this; omega)
    rw [hwh a ha]
    have hne : ∀ m : Nat, 0x2400 ≤ m → m < 0x2500 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have := ha.1; dsimp [Outside] at this; omega
    exact hs53_mem_ne a (hne 0x2400 (by decide) (by decide)) (hne 0x2408 (by decide) (by decide))
      (hne 0x24A0 (by decide) (by decide)) (hne 0x24A8 (by decide) (by decide))
      (hne 0x24B0 (by decide) (by decide)) (hne 0x24B8 (by decide) (by decide))
  -- [54..64] (11 steps): copy HOUT -> CUR, load tail 4480/4488, unpack wctrs -> (s7, s8), s5=0
  refine RunsP.step_ld codeAt_verify_p2 (k := 54) (addr := 0x2040) rfl hs54_pc (by decide)
    (by rw [hs54_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s55 := (s54.setReg rT1 (s54.getMem 0x2040#64)).setPC (s54.pc + 4)
  have hs55_pc : s55.pc = BitVec.ofNat 64 (0x10e0 + 4 * 55) := by simp only [s55, hs54_pc, pc_setPC, bv64_add_4_mul 0x10e0 54 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 55) (addr := 0x20A0) rfl hs55_pc (by decide)
    (by simp only [s55, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rGp by decide),
          hs54_gp, sext12_nat 160 (by decide), bv64_add_ofNat GP_BASE 160 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s56 := (s55.setMem 0x20A0#64 (s55.getReg rT1)).setPC (s55.pc + 4)
  have hs56_pc : s56.pc = BitVec.ofNat 64 (0x10e0 + 4 * 56) := by simp only [s56, hs55_pc, pc_setPC, bv64_add_4_mul 0x10e0 55 (by decide)]
  refine RunsP.step_ld codeAt_verify_p2 (k := 56) (addr := 0x2048) rfl hs56_pc (by decide)
    (by simp only [s56, s55, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs54_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s57 := (s56.setReg rT1 (s56.getMem 0x2048#64)).setPC (s56.pc + 4)
  have hs57_pc : s57.pc = BitVec.ofNat 64 (0x10e0 + 4 * 57) := by simp only [s57, hs56_pc, pc_setPC, bv64_add_4_mul 0x10e0 56 (by decide)]
  refine RunsP.step_sd codeAt_verify_p2 (k := 57) (addr := 0x20A8) rfl hs57_pc (by decide)
    (by simp only [s57, s56, s55, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs54_gp, sext12_nat 168 (by decide), bv64_add_ofNat GP_BASE 168 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s58 := (s57.setMem 0x20A8#64 (s57.getReg rT1)).setPC (s57.pc + 4)
  have hs58_pc : s58.pc = BitVec.ofNat 64 (0x10e0 + 4 * 58) := by simp only [s58, hs57_pc, pc_setPC, bv64_add_4_mul 0x10e0 57 (by decide)]
  refine RunsP.step_ld codeAt_verify_p2 (k := 58) (addr := 4480) rfl hs58_pc (by decide)
    (by simp only [s58, s57, s56, s55, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rS11 by decide),
          hs54_s11, sext12_nat 0 (by decide), bv64_add_ofNat 4480 0 (by decide), Nat.add_zero]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s59 := (s58.setReg rT1 (s58.getMem 4480#64)).setPC (s58.pc + 4)
  have hs59_pc : s59.pc = BitVec.ofNat 64 (0x10e0 + 4 * 59) := by simp only [s59, hs58_pc, pc_setPC, bv64_add_4_mul 0x10e0 58 (by decide)]
  refine RunsP.step_ld codeAt_verify_p2 (k := 59) (addr := 4488) rfl hs59_pc (by decide)
    (by simp only [s59, s58, s57, s56, s55, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rS11 by decide),
          hs54_s11, sext12_nat 8 (by decide), bv64_add_ofNat 4480 8 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  set s60 := (s59.setReg rT2 (s59.getMem 4488#64)).setPC (s59.pc + 4)
  have hs60_pc : s60.pc = BitVec.ofNat 64 (0x10e0 + 4 * 60) := by simp only [s60, hs59_pc, pc_setPC, bv64_add_4_mul 0x10e0 59 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 60) rfl hs60_pc (by decide) trivial (by decide) rfl ?_
  set s61 := execInstrBr s60 (.SRLI rS7 rT1 32#6)
  have hs61_pc : s61.pc = BitVec.ofNat 64 (0x10e0 + 4 * 61) := by simp only [s61, execInstrBr, hs60_pc, pc_setPC, bv64_add_4_mul 0x10e0 60 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 61) rfl hs61_pc (by decide) trivial (by decide) rfl ?_
  set s62 := execInstrBr s61 (.SLLI rT3 rT2 32#6)
  have hs62_pc : s62.pc = BitVec.ofNat 64 (0x10e0 + 4 * 62) := by simp only [s62, execInstrBr, hs61_pc, pc_setPC, bv64_add_4_mul 0x10e0 61 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 62) rfl hs62_pc (by decide) trivial (by decide) rfl ?_
  set s63 := execInstrBr s62 (.OR rS7 rS7 rT3)
  have hs63_pc : s63.pc = BitVec.ofNat 64 (0x10e0 + 4 * 63) := by simp only [s63, execInstrBr, hs62_pc, pc_setPC, bv64_add_4_mul 0x10e0 62 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 63) rfl hs63_pc (by decide) trivial (by decide) rfl ?_
  set s64 := execInstrBr s63 (.SRLI rS8 rT2 32#6)
  have hs64_pc : s64.pc = BitVec.ofNat 64 (0x10e0 + 4 * 64) := by simp only [s64, execInstrBr, hs63_pc, pc_setPC, bv64_add_4_mul 0x10e0 63 (by decide)]
  refine RunsP.step_alu codeAt_verify_p2 (k := 64) rfl hs64_pc (by decide) trivial (by decide) rfl ?_
  set s65 := execInstrBr s64 (.ADDI rS5 rZero (imm12 0))
  have hs65_pc : s65.pc = BitVec.ofNat 64 (0x11e4 + 4 * 0) := by
    simp only [s65, execInstrBr, hs64_pc, pc_setPC, bv64_add_4_mul 0x10e0 64 (by decide)]
  have hs60_t1 : s60.getReg rT1 = s.getMem 4480#64 := by
    simp only [s60, s59, s58, s57, s56, s55, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rT2 ≠ rT1 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 4480#64 ≠ 0x20A8#64),
      MachineState.getMem_setMem_ne (by decide : 4480#64 ≠ 0x20A0#64)]
    exact hs54_out_v 4480#64 ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩
  have hs60_t2 : s60.getReg rT2 = s.getMem 4488#64 := by
    simp only [s60, s59, s58, s57, s56, s55, MachineState.getReg_setPC, getReg_setMem,
      reg_eq_get (show rT2 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (by decide : 4488#64 ≠ 0x20A8#64),
      MachineState.getMem_setMem_ne (by decide : 4488#64 ≠ 0x20A0#64)]
    exact hs54_out_v 4488#64 ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩
  refine RunsP.ret ⟨hs65_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getReg_setPC,
      getReg_setMem, reg_ne_get (show rS5 ≠ rGp by decide), reg_ne_get (show rS8 ≠ rGp by decide),
      reg_ne_get (show rS7 ≠ rGp by decide), reg_ne_get (show rT3 ≠ rGp by decide),
      reg_ne_get (show rT2 ≠ rGp by decide), reg_ne_get (show rT1 ≠ rGp by decide), hs54_gp]
  · simp only [s65, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS5 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 0 (by decide)]
  · simp only [s65, s64, s63, s62, s61, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rS5 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
      reg_eq_get (show rS7 ≠ .x0 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
      reg_ne_get (show rT3 ≠ rS7 by decide), reg_ne_get (show rS7 ≠ rT2 by decide),
      hs60_t1, hs60_t2, show (32#6 : BitVec 6).toNat = 32 by decide, wctrPackOfWords, nodeLo_mkNode]
  · simp only [s65, s64, s63, s62, s61, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rS5 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
      reg_ne_get (show rS7 ≠ rT2 by decide), reg_ne_get (show rT3 ≠ rT2 by decide),
      hs60_t2, show (32#6 : BitVec 6).toNat = 32 by decide, wctrPackOfWords, nodeHi_mkNode]
  · simp only [s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne (by decide : 0x20A0#64 ≠ 0x20A8#64),
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide)]
    rw [writeHash_getMem_0 s53 ans 0x2040 hs53_a2 hbd.2.2.2.2.2.2.2.1]; exact wordOf256_0_eq_nodeLo ans
  · simp only [s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC,
      reg_eq_get (show rT1 ≠ .x0 by decide), MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x20A0#64)]
    rw [writeHash_getMem_1 s53 ans 0x2040 hs53_a2 hbd.2.2.2.2.2.2.2.1]; exact wordOf256_1_eq_nodeHi ans
  · have hs65_reg_ne : ∀ r, r ≠ rS5 → r ≠ rS8 → r ≠ rS7 → r ≠ rT3 → r ≠ rT2 → r ≠ rT1 →
        s65.getReg r = s54.getReg r := fun r h1 h2 h3 h4 h5 h6 => by
      simp only [s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getReg_setPC,
        getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm,
        reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm]
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      rw [hs65_reg_ne _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs54_reg _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro a ha
    have hne0 : a ≠ 0x20A0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
      have := ha.1; dsimp [Outside] at this; omega
    have hne1 : a ≠ 0x20A8#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
      have := ha.1; dsimp [Outside] at this; omega
    simp only [s65, s64, s63, s62, s61, s60, s59, s58, s57, s56, s55, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0,
      hs54_out_v a ha]

set_option maxHeartbeats 1200000 in
theorem verify_runs (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES) :
    RunsP verifyImage (initialState submission .verify (msg, pk, sigBytes))
      (verifySpec msg pk (decodeSig sigBytes))
      (fun ok s' =>
        fetch verifyImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧
        (s'.getReg .x10 = 0#64 ↔ ok = true))
      VERIFY_MAX_STEPS VERIFY_MAX_CYCS := by
  obtain ⟨hs0_pc, hs0_sp, hvin0⟩ := initialState_verify msg pk sigBytes
  set s0 := initialState submission .verify (msg, pk, sigBytes)
  set sig := decodeSig sigBytes
  have hbd : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
      0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
      0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
      0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
      0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
      0x2050 + 8 ≤ MEMORY_BYTES ∧ 0x2058 + 8 ≤ MEMORY_BYTES ∧
      32 + 8 ≤ MEMORY_BYTES ∧ 40 + 8 ≤ MEMORY_BYTES ∧ 48 + 8 ≤ MEMORY_BYTES ∧ 56 + 8 ≤ MEMORY_BYTES ∧
      64 + 8 ≤ MEMORY_BYTES ∧ 72 + 8 ≤ MEMORY_BYTES ∧ 80 + 8 ≤ MEMORY_BYTES ∧ 88 + 8 ≤ MEMORY_BYTES ∧
      4480 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
  -- Unfold `verifySpec` into clean `bind` sequence
  unfold verifySpec
  -- `[0..16]` (17 steps): `qPrehash pk msg` -> `JAL subHash1`
  set rem1S := 20 + 6 + 19 + 9 * VF_FORS_ITER_STEPS + 24 + 5 * VF_HT_ITER_STEPS + 6
  set rem1C := 20 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 19 + 9 * VF_FORS_ITER_CYCS +
    (23 + 3 * ORACLE_QUERY_RISCV_CYCLES) + 5 * VF_HT_ITER_CYCS + 6
  rw [show VERIFY_MAX_STEPS =
        (((((((((((((((((6 + rem1S) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [VERIFY_MAX_STEPS, rem1S]; omega,
      show VERIFY_MAX_CYCS =
        ((((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + rem1C) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [VERIFY_MAX_CYCS, rem1C]; omega]
  refine RunsP.step_alu codeAt_verify_p1 (k := 0) rfl hs0_pc (by decide) trivial (by decide) rfl ?_
  set s1 := execInstrBr s0 (.LUI rGp 2#20)
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1000 + 4 * 1) := by simp only [s1, execInstrBr, hs0_pc, pc_setPC]; rfl
  have hs1_gp : s1.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rGp ≠ .x0 by decide)]; exact lui_val 2 (by decide)
  refine RunsP.step_alu codeAt_verify_p1 (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rT1 rZero (imm12 3))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1000 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1000 1 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 2) (addr := 0x2000) rfl hs2_pc (by decide)
    (by simp only [s2, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
    (by decide) hbd.1 ?_
  set s3 := (s2.setMem 0x2000#64 (s2.getReg rT1)).setPC (s2.pc + 4)
  have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1000 + 4 * 3) := by simp only [s3, hs2_pc, pc_setPC, bv64_add_4_mul 0x1000 2 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 3) (addr := 0x2008) rfl hs3_pc (by decide)
    (by simp only [s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
    (by decide) hbd.2.1 ?_
  set s4 := (s3.setMem 0x2008#64 (s3.getReg rZero)).setPC (s3.pc + 4)
  have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1000 + 4 * 4) := by simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul 0x1000 3 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 4) (addr := 64) rfl hs4_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s5 := (s4.setReg rT1 (s4.getMem 64#64)).setPC (s4.pc + 4)
  have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * 5) := by simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul 0x1000 4 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 5) (addr := 0x2010) rfl hs5_pc (by decide)
    (by simp only [s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
    (by decide) hbd.2.2.1 ?_
  set s6 := (s5.setMem 0x2010#64 (s5.getReg rT1)).setPC (s5.pc + 4)
  have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul 0x1000 5 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 6) (addr := 72) rfl hs6_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s7 := (s6.setReg rT1 (s6.getMem 72#64)).setPC (s6.pc + 4)
  have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * 7) := by simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul 0x1000 6 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 7) (addr := 0x2018) rfl hs7_pc (by decide)
    (by simp only [s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
    (by decide) hbd.2.2.2.1 ?_
  set s8 := (s7.setMem 0x2018#64 (s7.getReg rT1)).setPC (s7.pc + 4)
  have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by simp only [s8, hs7_pc, pc_setPC, bv64_add_4_mul 0x1000 7 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 8) (addr := 32) rfl hs8_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 32 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s9 := (s8.setReg rT1 (s8.getMem 32#64)).setPC (s8.pc + 4)
  have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1000 + 4 * 9) := by simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul 0x1000 8 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 9) (addr := 0x2020) rfl hs9_pc (by decide)
    (by simp only [s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
    (by decide) hbd.2.2.2.2.1 ?_
  set s10 := (s9.setMem 0x2020#64 (s9.getReg rT1)).setPC (s9.pc + 4)
  have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 10) := by simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x1000 9 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 10) (addr := 40) rfl hs10_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 40 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s11 := (s10.setReg rT1 (s10.getMem 40#64)).setPC (s10.pc + 4)
  have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1000 + 4 * 11) := by simp only [s11, hs10_pc, pc_setPC, bv64_add_4_mul 0x1000 10 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 11) (addr := 0x2028) rfl hs11_pc (by decide)
    (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
    (by decide) hbd.2.2.2.2.2.1 ?_
  set s12 := (s11.setMem 0x2028#64 (s11.getReg rT1)).setPC (s11.pc + 4)
  have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1000 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x1000 11 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 12) (addr := 48) rfl hs12_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 48 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s13 := (s12.setReg rT1 (s12.getMem 48#64)).setPC (s12.pc + 4)
  have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1000 + 4 * 13) := by simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul 0x1000 12 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 13) (addr := 0x2030) rfl hs13_pc (by decide)
    (by simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
    (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s14 := (s13.setMem 0x2030#64 (s13.getReg rT1)).setPC (s13.pc + 4)
  have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) := by simp only [s14, hs13_pc, pc_setPC, bv64_add_4_mul 0x1000 13 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 14) (addr := 56) rfl hs14_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 56 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s15 := (s14.setReg rT1 (s14.getMem 56#64)).setPC (s14.pc + 4)
  have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1000 + 4 * 15) := by simp only [s15, hs14_pc, pc_setPC, bv64_add_4_mul 0x1000 14 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 15) (addr := 0x2038) rfl hs15_pc (by decide)
    (by simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
    (by decide) hbd.2.2.2.2.2.2.2.1 ?_
  set s16 := (s15.setMem 0x2038#64 (s15.getReg rT1)).setPC (s15.pc + 4)
  have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1000 + 4 * 16) := by simp only [s16, hs15_pc, pc_setPC, bv64_add_4_mul 0x1000 15 (by decide)]
  refine RunsP.step_alu codeAt_verify_p1 (k := 16) rfl hs16_pc (by decide)
    (supported_of_codeAt codeAt_verify_p1 (k := 16) rfl) (by decide) rfl ?_
  set s17_call := execInstrBr s16 (.JAL rRa (imm21 900))
  have hs17c_pc : s17_call.pc = BitVec.ofNat 64 0x13c4 := by
    simp only [s17_call, execInstrBr, pc_setPC, hs16_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 16) 900 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs17c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rGp → s17_call.getReg r = s0.getReg r := fun r h1 h2 h3 => by
    simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
  have hs17c_gp : s17_call.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rRa ≠ rGp by decide),
      reg_ne_get (show rT1 ≠ rGp by decide), hs1_gp]
  have hs17c_out : MemAgree OutsideScratch s0 s17_call := by
    intro a ha
    have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold OutsideScratch Outside QBUF1_BASE at ha; omega
    simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide))]
  have hs17c_q : qbuf1Query s17_call = qPrehash pk msg := by
    unfold qbuf1Query qPrehash
    have hw0 : s17_call.getMem 0x2000#64 = hdr0 3 0 0 0 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        getReg_x0, bv64_zero_imm12 3 (by decide)]; rfl
    have hw1 : s17_call.getMem 0x2008#64 = 0#64 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_eq, getReg_x0]
    have hw2 : s17_call.getMem 0x2010#64 = nodeLo pk := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 64#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 64#64 ≠ 0x2000#64), hvin0.pk0]
    have hw3 : s17_call.getMem 0x2018#64 = nodeHi pk := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 72#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 72#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 72#64 ≠ 0x2000#64), hvin0.pk1]
    have hw4 : s17_call.getMem 0x2020#64 = wordOf256 msg 0 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 32#64 ≠ 0x2000#64), hvin0.msg0]
    have hw5 : s17_call.getMem 0x2028#64 = wordOf256 msg 1 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 40#64 ≠ 0x2000#64), hvin0.msg1]
    have hw6 : s17_call.getMem 0x2030#64 = wordOf256 msg 2 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 48#64 ≠ 0x2000#64), hvin0.msg2]
    have hw7 : s17_call.getMem 0x2038#64 = wordOf256 msg 3 := by
      simp only [s17_call, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 56#64 ≠ 0x2000#64), hvin0.msg3]
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; rfl
  refine RunsP.bind (subHash1_runs (retPC := 0x1000 + 4 * 17) codeAt_verify_hash1 (by decide) hs17c_pc
    hs17c_gp
    (by simp only [s17_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs16_pc, bv64_add_4_mul 0x1000 16 (by decide)])
    (by decide) (by decide) hs17c_q) ?_
  intro mHash s17 hs17
  rcases hs17 with ⟨hs17_pc, hs17_h0, hs17_h1, hs17_h2, hs17_h3, hs17_reg, hs17_agree⟩
  have hs17_gp : s17.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs17_reg rGp (by decide) (by decide) (by decide) (by decide), hs17c_gp]
  have hs17_out : MemAgree OutsideScratch s0 s17 := hs17c_out.trans (hs17_agree.mono fun a ha => by
    unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega)
  have hvin17 : VerifyInputsMem msg pk sigBytes s17 := hvin0.of_memAgree (hs17_out.mono fun a ha => by
    have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega)
  -- `[17..36]` (20 steps): `qMsgDigest gCtr r mHash` -> `JAL subHash1`
  set rem2S := 19 + 9 * VF_FORS_ITER_STEPS + 24 + 5 * VF_HT_ITER_STEPS + 6
  set rem2C := 19 + 9 * VF_FORS_ITER_CYCS + (23 + 3 * ORACLE_QUERY_RISCV_CYCLES) + 5 * VF_HT_ITER_CYCS + 6
  rw [show rem1S =
        ((((((((((((((((((((6 + rem2S) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [rem1S, rem2S]; omega,
      show rem1C =
        (((((((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + rem2C) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
          dsimp [rem1C, rem2C]; omega]
  refine RunsP.step_alu codeAt_verify_p1 (k := 17) rfl hs17_pc (by decide) trivial (by decide) rfl ?_
  set s18 := execInstrBr s17 (.LUI rS11 1#20)
  have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1000 + 4 * 18) := by simp only [s18, execInstrBr, hs17_pc, pc_setPC, bv64_add_4_mul 0x1000 17 (by decide)]
  refine RunsP.step_alu codeAt_verify_p1 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
  set s19 := execInstrBr s18 (.ADDI rS11 rS11 (imm12 384))
  have hs19_pc : s19.pc = BitVec.ofNat 64 (0x1000 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x1000 18 (by decide)]
  have hs19_s11 : s19.getReg rS11 = BitVec.ofNat 64 4480 := by
    simp only [s19, s18, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS11 ≠ .x0 by decide),
      lui_val 1 (by decide), sext12_nat 384 (by decide), bv64_add_ofNat (1 * 4096) 384 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 19) (addr := 4480) rfl hs19_pc (by decide)
    (by rw [hs19_s11, sext12_nat 0 (by decide), bv64_add_ofNat 4480 0 (by decide), Nat.add_zero])
    (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  set s20 := (s19.setReg rT1 (s19.getMem 4480#64)).setPC (s19.pc + 4)
  have hs20_pc : s20.pc = BitVec.ofNat 64 (0x1000 + 4 * 20) := by simp only [s20, hs19_pc, pc_setPC, bv64_add_4_mul 0x1000 19 (by decide)]
  refine RunsP.step_alu codeAt_verify_p1 (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
  set s21 := execInstrBr s20 (.SLLI rT2 rT1 32#6)
  have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1000 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x1000 20 (by decide)]
  refine RunsP.step_alu codeAt_verify_p1 (k := 21) rfl hs21_pc (by decide) trivial (by decide) rfl ?_
  set s22 := execInstrBr s21 (.ORI rT2 rT2 (imm12 4))
  have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1000 + 4 * 22) := by simp only [s22, execInstrBr, hs21_pc, pc_setPC, bv64_add_4_mul 0x1000 21 (by decide)]
  have hs22_t2 : s22.getReg rT2 = hdr0 4 0 0 sig.gCtr.toNat := by
    simp only [s22, s21, s20, s19, s18, execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC,
      MachineState.getMem_setReg, reg_eq_get (show rT2 ≠ .x0 by decide), reg_eq_get (show rT1 ≠ .x0 by decide),
      show (32#6 : BitVec 6).toNat = 32 by decide, sext12_nat 4 (by decide)]
    exact hvin17.gCtr_hdr
  have hs22_reg : ∀ r, r ≠ rS11 → r ≠ rT1 → r ≠ rT2 → s22.getReg r = s17.getReg r := fun r h1 h2 h3 => by
    simp only [s22, s21, s20, s19, s18, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
  have hs22_gp : s22.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs22_reg rGp (by decide) (by decide) (by decide), hs17_gp]
  have hs22_mem : ∀ a, s22.getMem a = s17.getMem a := fun a => by
    simp only [s22, s21, s20, s19, s18, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine RunsP.step_sd codeAt_verify_p1 (k := 22) (addr := 0x2000) rfl hs22_pc (by decide)
    (by rw [hs22_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
  set s23 := (s22.setMem 0x2000#64 (s22.getReg rT2)).setPC (s22.pc + 4)
  have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1000 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x1000 22 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 23) (addr := 0x2008) rfl hs23_pc (by decide)
    (by simp only [s23, MachineState.getReg_setPC, getReg_setMem, hs22_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
    (by decide) hbd.2.1 ?_
  set s24 := (s23.setMem 0x2008#64 (s23.getReg rZero)).setPC (s23.pc + 4)
  have hs24_pc : s24.pc = BitVec.ofNat 64 (0x1000 + 4 * 24) := by simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul 0x1000 23 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 24) (addr := 80) rfl hs24_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 80 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s25 := (s24.setReg rT2 (s24.getMem 80#64)).setPC (s24.pc + 4)
  have hs25_pc : s25.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x1000 24 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 25) (addr := 0x2010) rfl hs25_pc (by decide)
    (by simp only [s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s26 := (s25.setMem 0x2010#64 (s25.getReg rT2)).setPC (s25.pc + 4)
  have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1000 + 4 * 26) := by simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul 0x1000 25 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 26) (addr := 88) rfl hs26_pc (by decide)
    (by rw [getReg_x0, bv64_zero_imm12 88 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s27 := (s26.setReg rT2 (s26.getMem 88#64)).setPC (s26.pc + 4)
  have hs27_pc : s27.pc = BitVec.ofNat 64 (0x1000 + 4 * 27) := by simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul 0x1000 26 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 27) (addr := 0x2018) rfl hs27_pc (by decide)
    (by simp only [s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s28 := (s27.setMem 0x2018#64 (s27.getReg rT2)).setPC (s27.pc + 4)
  have hs28_pc : s28.pc = BitVec.ofNat 64 (0x1000 + 4 * 28) := by simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul 0x1000 27 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 28) (addr := 0x2040) rfl hs28_pc (by decide)
    (by simp only [s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s29 := (s28.setReg rT2 (s28.getMem 0x2040#64)).setPC (s28.pc + 4)
  have hs29_pc : s29.pc = BitVec.ofNat 64 (0x1000 + 4 * 29) := by simp only [s29, hs28_pc, pc_setPC, bv64_add_4_mul 0x1000 28 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 29) (addr := 0x2020) rfl hs29_pc (by decide)
    (by simp only [s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
  set s30 := (s29.setMem 0x2020#64 (s29.getReg rT2)).setPC (s29.pc + 4)
  have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1000 + 4 * 30) := by simp only [s30, hs29_pc, pc_setPC, bv64_add_4_mul 0x1000 29 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 30) (addr := 0x2048) rfl hs30_pc (by decide)
    (by simp only [s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s31 := (s30.setReg rT2 (s30.getMem 0x2048#64)).setPC (s30.pc + 4)
  have hs31_pc : s31.pc = BitVec.ofNat 64 (0x1000 + 4 * 31) := by simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul 0x1000 30 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 31) (addr := 0x2028) rfl hs31_pc (by decide)
    (by simp only [s31, s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s32 := (s31.setMem 0x2028#64 (s31.getReg rT2)).setPC (s31.pc + 4)
  have hs32_pc : s32.pc = BitVec.ofNat 64 (0x1000 + 4 * 32) := by simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul 0x1000 31 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 32) (addr := 0x2050) rfl hs32_pc (by decide)
    (by simp only [s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s33 := (s32.setReg rT2 (s32.getMem 0x2050#64)).setPC (s32.pc + 4)
  have hs33_pc : s33.pc = BitVec.ofNat 64 (0x1000 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x1000 32 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 33) (addr := 0x2030) rfl hs33_pc (by decide)
    (by simp only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s34 := (s33.setMem 0x2030#64 (s33.getReg rT2)).setPC (s33.pc + 4)
  have hs34_pc : s34.pc = BitVec.ofNat 64 (0x1000 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x1000 33 (by decide)]
  refine RunsP.step_ld codeAt_verify_p1 (k := 34) (addr := 0x2058) rfl hs34_pc (by decide)
    (by simp only [s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 88 (by decide), bv64_add_ofNat GP_BASE 88 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  set s35 := (s34.setReg rT2 (s34.getMem 0x2058#64)).setPC (s34.pc + 4)
  have hs35_pc : s35.pc = BitVec.ofNat 64 (0x1000 + 4 * 35) := by simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul 0x1000 34 (by decide)]
  refine RunsP.step_sd codeAt_verify_p1 (k := 35) (addr := 0x2038) rfl hs35_pc (by decide)
    (by simp only [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
          hs22_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.1 ?_
  set s36 := (s35.setMem 0x2038#64 (s35.getReg rT2)).setPC (s35.pc + 4)
  have hs36_pc : s36.pc = BitVec.ofNat 64 (0x1000 + 4 * 36) := by simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul 0x1000 35 (by decide)]
  refine RunsP.step_alu codeAt_verify_p1 (k := 36) rfl hs36_pc (by decide)
    (supported_of_codeAt codeAt_verify_p1 (k := 36) rfl) (by decide) rfl ?_
  set s37_call := execInstrBr s36 (.JAL rRa (imm21 820))
  have hs37c_pc : s37_call.pc = BitVec.ofNat 64 0x13c4 := by
    simp only [s37_call, execInstrBr, pc_setPC, hs36_pc]
    rw [bv64_add_sext21 (0x1000 + 4 * 36) 820 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs37c_reg : ∀ r, r ≠ rRa → r ≠ rT2 → s37_call.getReg r = s22.getReg r := fun r h1 h2 => by
    simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
      MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm]
  have hs37c_out : MemAgree OutsideScratch s17 s37_call := by
    intro a ha
    have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold OutsideScratch Outside QBUF1_BASE at ha; omega
    simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide)), hs22_mem]
  have hr_eq := hvin17.sig_r
  have hs37c_q : qbuf1Query s37_call = qMsgDigest sig.gCtr.toNat sig.r mHash := by
    unfold qbuf1Query qMsgDigest
    have hw0 : s37_call.getMem 0x2000#64 = hdr0 4 0 0 sig.gCtr.toNat := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_eq, hs22_t2]
    have hw1 : s37_call.getMem 0x2008#64 = 0#64 := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_eq, getReg_x0]
    have hw2 : s37_call.getMem 0x2010#64 = nodeLo sig.r := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 80#64 ≠ 0x2000#64), hs22_mem]
      exact hr_eq.1
    have hw3 : s37_call.getMem 0x2018#64 = nodeHi sig.r := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 88#64 ≠ 0x2000#64), hs22_mem]
      exact hr_eq.2
    have hw4 : s37_call.getMem 0x2020#64 = wordOf256 mHash 0 := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 0x2040#64 ≠ 0x2000#64), hs22_mem, hs17_h0]
    have hw5 : s37_call.getMem 0x2028#64 = wordOf256 mHash 1 := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 0x2048#64 ≠ 0x2000#64), hs22_mem, hs17_h1]
    have hw6 : s37_call.getMem 0x2030#64 = wordOf256 mHash 2 := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 0x2050#64 ≠ 0x2000#64), hs22_mem, hs17_h2]
    have hw7 : s37_call.getMem 0x2038#64 = wordOf256 mHash 3 := by
      simp only [s37_call, s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2008#64),
        MachineState.getMem_setMem_ne (by decide : 0x2058#64 ≠ 0x2000#64), hs22_mem, hs17_h3]
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; rfl
  refine RunsP.bind (subHash1_runs (retPC := 0x1000 + 4 * 37) codeAt_verify_hash1 (by decide) hs37c_pc
    (by rw [hs37c_reg rGp (by decide) (by decide), hs22_gp])
    (by simp only [s37_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs36_pc, bv64_add_4_mul 0x1000 36 (by decide)])
    (by decide) (by decide) hs37c_q) ?_
  intro dig s37 hs37
  rcases hs37 with ⟨hs37_pc, hs37_h0, hs37_h1, hs37_h2, _, hs37_reg, hs37_agree⟩
  have hs37_gp : s37.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs37_reg rGp (by decide) (by decide) (by decide) (by decide), hs37c_reg rGp (by decide) (by decide), hs22_gp]
  have hs37_sp : s37.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
    rw [hs37_reg rSp (by decide) (by decide) (by decide) (by decide), hs37c_reg rSp (by decide) (by decide),
        hs22_reg rSp (by decide) (by decide) (by decide),
        hs17_reg rSp (by decide) (by decide) (by decide) (by decide),
        hs17c_reg rSp (by decide) (by decide) (by decide), hs0_sp]
  have hs37_s11 : s37.getReg rS11 = BitVec.ofNat 64 4480 := by
    rw [hs37_reg rS11 (by decide) (by decide) (by decide) (by decide), hs37c_reg rS11 (by decide) (by decide)]
    simp only [s22, s21, s20, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rT2 ≠ rS11 by decide), reg_ne_get (show rT1 ≠ rS11 by decide), hs19_s11]
  have hs37_out : MemAgree OutsideScratch s0 s37 := hs17_out.trans (hs37c_out.trans (hs37_agree.mono fun a ha => by
    unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega))
  have hvin37 : VerifyInputsMem msg pk sigBytes s37 := hvin0.of_memAgree (hs37_out.mono fun a ha => by
    have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega)
  -- `[37..39]` check `powOk dig`
  by_cases hpow : powOk dig = true
  · -- PoW valid! `[37..55]` (19 steps) -> `verify_fors_loop` -> `verify_phase2_tail` -> `verify_ht_loop` -> PK compare!
    simp only [hpow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hsh47 : (wordOf256 dig 0 <<< 47) = 0#64 := (powOk_iff_shl47 dig).mp hpow
    rw [show rem2S =
          (((((((((((((((((((9 * VF_FORS_ITER_STEPS + (24 + (5 * VF_HT_ITER_STEPS + 6))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
            dsimp [rem2S]; omega,
        show rem2C =
          (((((((((((((((((((9 * VF_FORS_ITER_CYCS + ((23 + 3 * ORACLE_QUERY_RISCV_CYCLES) + (5 * VF_HT_ITER_CYCS + 6))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by
            dsimp [rem2C]; omega]
    refine RunsP.step_ld codeAt_verify_p1 (k := 37) (addr := 0x2040) rfl hs37_pc (by decide)
      (by rw [hs37_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
    set s38 := (s37.setReg rT1 (s37.getMem 0x2040#64)).setPC (s37.pc + 4)
    have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1000 + 4 * 38) := by simp only [s38, hs37_pc, pc_setPC, bv64_add_4_mul 0x1000 37 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 38) rfl hs38_pc (by decide) trivial (by decide) rfl ?_
    set s39 := execInstrBr s38 (.SLLI rT2 rT1 47#6)
    have hs39_pc : s39.pc = BitVec.ofNat 64 (0x1000 + 4 * 39) := by simp only [s39, execInstrBr, hs38_pc, pc_setPC, bv64_add_4_mul 0x1000 38 (by decide)]
    have hs39_t1 : s39.getReg rT1 = wordOf256 dig 0 := by
      simp only [s39, s38, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hs37_h0]
    have hs39_t2 : s39.getReg rT2 = 0#64 := by
      simp only [s39, s38, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hs37_h0, show (47#6 : BitVec 6).toNat = 47 by decide, hsh47]
    refine RunsP.step_alu codeAt_verify_p1 (k := 39) rfl hs39_pc (by decide)
      (supported_of_codeAt codeAt_verify_p1 (k := 39) rfl) (by decide) rfl ?_
    set s40 := execInstrBr s39 (.BNE rT2 rZero (imm13 796))
    have hs40_pc : s40.pc = BitVec.ofNat 64 (0x1000 + 4 * 40) := by
      simp only [s40, execInstrBr, hs39_t2, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, pc_setPC, hs39_pc, bv64_add_4_mul 0x1000 39 (by decide)]
    have hs40_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → s40.getReg r = s37.getReg r := fun r h1 h2 => by
      simp only [s40, execInstrBr, hs39_t2, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      simp only [s39, s38, execInstrBr, MachineState.getReg_setPC, reg_ne_get h2.symm, reg_ne_get h1.symm]
    have hs40_t1 : s40.getReg rT1 = wordOf256 dig 0 := by
      simp only [s40, execInstrBr, hs39_t2, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC, hs39_t1]
    have hs40_mem : ∀ a, s40.getMem a = s37.getMem a := fun a => by
      simp only [s40, execInstrBr, hs39_t2, getReg_x0, show (0#64 != 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      simp only [s39, s38, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs40_gp : s40.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs40_reg rGp (by decide) (by decide), hs37_gp]
    -- `[40..55]` (16 steps)
    refine RunsP.step_alu codeAt_verify_p1 (k := 40) rfl hs40_pc (by decide) trivial (by decide) rfl ?_
    set s41 := execInstrBr s40 (.SRLI rS9 rT1 17#6)
    have hs41_pc : s41.pc = BitVec.ofNat 64 (0x1000 + 4 * 41) := by simp only [s41, execInstrBr, hs40_pc, pc_setPC, bv64_add_4_mul 0x1000 40 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 41) rfl hs41_pc (by decide) trivial (by decide) rfl ?_
    set s42 := execInstrBr s41 (.SLLI rS9 rS9 21#6)
    have hs42_pc : s42.pc = BitVec.ofNat 64 (0x1000 + 4 * 42) := by simp only [s42, execInstrBr, hs41_pc, pc_setPC, bv64_add_4_mul 0x1000 41 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
    set s43 := execInstrBr s42 (.SRLI rS9 rS9 21#6)
    have hs43_pc : s43.pc = BitVec.ofNat 64 (0x1000 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x1000 42 (by decide)]
    refine RunsP.step_ld codeAt_verify_p1 (k := 43) (addr := 0x2048) rfl hs43_pc (by decide)
      (by simp only [s43, s42, s41, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS9 ≠ rGp by decide),
            hs40_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
    set s44 := (s43.setReg rT2 (s43.getMem 0x2048#64)).setPC (s43.pc + 4)
    have hs44_pc : s44.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by simp only [s44, hs43_pc, pc_setPC, bv64_add_4_mul 0x1000 43 (by decide)]
    refine RunsP.step_ld codeAt_verify_p1 (k := 44) (addr := 0x2050) rfl hs44_pc (by decide)
      (by simp only [s44, s43, s42, s41, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT2 ≠ rGp by decide),
            reg_ne_get (show rS9 ≠ rGp by decide), hs40_gp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)])
      (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s45 := (s44.setReg rT3 (s44.getMem 0x2050#64)).setPC (s44.pc + 4)
    have hs45_pc : s45.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by simp only [s45, hs44_pc, pc_setPC, bv64_add_4_mul 0x1000 44 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 45) rfl hs45_pc (by decide) trivial (by decide) rfl ?_
    set s46 := execInstrBr s45 (.SRLI rS7 rT1 60#6)
    have hs46_pc : s46.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) := by simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul 0x1000 45 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 46) rfl hs46_pc (by decide) trivial (by decide) rfl ?_
    set s47 := execInstrBr s46 (.SLLI rT4 rT2 4#6)
    have hs47_pc : s47.pc = BitVec.ofNat 64 (0x1000 + 4 * 47) := by simp only [s47, execInstrBr, hs46_pc, pc_setPC, bv64_add_4_mul 0x1000 46 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 47) rfl hs47_pc (by decide) trivial (by decide) rfl ?_
    set s48 := execInstrBr s47 (.OR rS7 rS7 rT4)
    have hs48_pc : s48.pc = BitVec.ofNat 64 (0x1000 + 4 * 48) := by simp only [s48, execInstrBr, hs47_pc, pc_setPC, bv64_add_4_mul 0x1000 47 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 48) rfl hs48_pc (by decide) trivial (by decide) rfl ?_
    set s49 := execInstrBr s48 (.SRLI rS8 rT2 60#6)
    have hs49_pc : s49.pc = BitVec.ofNat 64 (0x1000 + 4 * 49) := by simp only [s49, execInstrBr, hs48_pc, pc_setPC, bv64_add_4_mul 0x1000 48 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 49) rfl hs49_pc (by decide) trivial (by decide) rfl ?_
    set s50 := execInstrBr s49 (.SLLI rT4 rT3 4#6)
    have hs50_pc : s50.pc = BitVec.ofNat 64 (0x1000 + 4 * 50) := by simp only [s50, execInstrBr, hs49_pc, pc_setPC, bv64_add_4_mul 0x1000 49 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 50) rfl hs50_pc (by decide) trivial (by decide) rfl ?_
    set s51 := execInstrBr s50 (.OR rS8 rS8 rT4)
    have hs51_pc : s51.pc = BitVec.ofNat 64 (0x1000 + 4 * 51) := by simp only [s51, execInstrBr, hs50_pc, pc_setPC, bv64_add_4_mul 0x1000 50 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 51) rfl hs51_pc (by decide) trivial (by decide) rfl ?_
    set s52 := execInstrBr s51 (.SRLI rS3 rS9 9#6)
    have hs52_pc : s52.pc = BitVec.ofNat 64 (0x1000 + 4 * 52) := by simp only [s52, execInstrBr, hs51_pc, pc_setPC, bv64_add_4_mul 0x1000 51 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 52) rfl hs52_pc (by decide) trivial (by decide) rfl ?_
    set s53 := execInstrBr s52 (.ANDI rS4 rS9 (imm12 511))
    have hs53_pc : s53.pc = BitVec.ofNat 64 (0x1000 + 4 * 53) := by simp only [s53, execInstrBr, hs52_pc, pc_setPC, bv64_add_4_mul 0x1000 52 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 53) rfl hs53_pc (by decide) trivial (by decide) rfl ?_
    set s54 := execInstrBr s53 (.ADDI rS5 rZero (imm12 0))
    have hs54_pc : s54.pc = BitVec.ofNat 64 (0x1000 + 4 * 54) := by simp only [s54, execInstrBr, hs53_pc, pc_setPC, bv64_add_4_mul 0x1000 53 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 54) rfl hs54_pc (by decide) trivial (by decide) rfl ?_
    set s55 := execInstrBr s54 (.ADDI rS6 rGp (imm12 1040))
    have hs55_pc : s55.pc = BitVec.ofNat 64 (0x1000 + 4 * 55) := by simp only [s55, execInstrBr, hs54_pc, pc_setPC, bv64_add_4_mul 0x1000 54 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 55) rfl hs55_pc (by decide) trivial (by decide) rfl ?_
    set s56 := execInstrBr s55 (.ADDI rS2 rZero (imm12 96))
    have hs56_pc : s56.pc = BitVec.ofNat 64 (0x10e0 + 4 * 0) := by
      simp only [s56, execInstrBr, hs55_pc, pc_setPC, bv64_add_4_mul 0x1000 55 (by decide)]
    set pos := digestPos dig
    have hpos_lt : pos < 2 ^ HT_HEIGHT := by unfold pos digestPos; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    set tree0 := layerTree pos 0
    set leaf0 := layerLeaf pos 0
    have hpos_64 : pos < 2 ^ 64 := lt_trans hpos_lt (by unfold HT_HEIGHT; decide)
    have htr0_lt : tree0 < 2 ^ 64 := by
      unfold tree0 layerTree; simp; rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hpos_64
    have hlf0_lt : leaf0 < 512 := by unfold leaf0 layerLeaf; simp; exact Nat.mod_lt _ (by decide)
    have hs43_s9 : s43.getReg rS9 = BitVec.ofNat 64 pos := by
      simp only [s43, s42, s41, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS9 ≠ .x0 by decide),
        hs40_t1, show (17#6 : BitVec 6).toNat = 17 by decide, show (21#6 : BitVec 6).toNat = 21 by decide]
      exact (digestPos_eq_shifts dig).symm
    have hs56_mem : ∀ a, s56.getMem a = s37.getMem a := fun a => by
      simp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs40_mem]
    have hs56_reg_ne : ∀ r, r ≠ rS2 → r ≠ rS6 → r ≠ rS5 → r ≠ rS4 → r ≠ rS3 → r ≠ rS8 →
        r ≠ rT4 → r ≠ rS7 → r ≠ rT3 → r ≠ rT2 → r ≠ rS9 → s56.getReg r = s40.getReg r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
        simp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41, execInstrBr,
          MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm,
          reg_ne_get h4.symm, reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm,
          reg_ne_get h8.symm, reg_ne_get h9.symm, reg_ne_get h10.symm, reg_ne_get h11.symm]
    have hs56_reg : ∀ r, r = rGp ∨ r = rSp ∨ r = rS11 → s56.getReg r = s37.getReg r := by
      intro r hr; rcases hr with rfl | rfl | rfl <;>
        rw [hs56_reg_ne _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
            hs40_reg _ (by decide) (by decide)]
    have hs56_s9 : s56.getReg rS9 = BitVec.ofNat 64 pos := by
      simp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, execInstrBr,
        MachineState.getReg_setPC, reg_ne_get (show rS2 ≠ rS9 by decide), reg_ne_get (show rS6 ≠ rS9 by decide),
        reg_ne_get (show rS5 ≠ rS9 by decide), reg_ne_get (show rS4 ≠ rS9 by decide), reg_ne_get (show rS3 ≠ rS9 by decide),
        reg_ne_get (show rS8 ≠ rS9 by decide), reg_ne_get (show rT4 ≠ rS9 by decide), reg_ne_get (show rS7 ≠ rS9 by decide),
        reg_ne_get (show rT3 ≠ rS9 by decide), reg_ne_get (show rT2 ≠ rS9 by decide), hs43_s9]
    have hfi := forsInit_eq dig
    -- Run `verify_fors_loop` (9 trees)
    have hfl := verify_fors_loop msg pk sigBytes dig tree0 leaf0 htr0_lt hlf0_lt FORS_TREES 0
      (by decide) (by decide) (fun _ => 0) s56 hs56_pc
      (by rw [hs56_reg rGp (by simp), hs37_gp])
      (by simp only [s56, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS2 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 96 (by decide)])
      (by simp only [s56, s55, s54, s53, s52, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS2 ≠ rS3 by decide), reg_ne_get (show rS6 ≠ rS3 by decide),
            reg_ne_get (show rS5 ≠ rS3 by decide), reg_ne_get (show rS4 ≠ rS3 by decide),
            reg_eq_get (show rS3 ≠ .x0 by decide),
            s51, s50, s49, s48, s47, s46, s45, s44,
            reg_ne_get (show rS8 ≠ rS9 by decide), reg_ne_get (show rT4 ≠ rS9 by decide),
            reg_ne_get (show rS7 ≠ rS9 by decide), reg_ne_get (show rT3 ≠ rS9 by decide),
            reg_ne_get (show rT2 ≠ rS9 by decide), hs43_s9,
            show (9#6 : BitVec 6).toNat = 9 by decide, bv64_shr_ofNat pos 9 hpos_64, ← Nat.shiftRight_eq_div_pow]
          rfl)
      (by simp only [s56, s55, s54, s53, s52, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS2 ≠ rS4 by decide), reg_ne_get (show rS6 ≠ rS4 by decide),
            reg_ne_get (show rS5 ≠ rS4 by decide), reg_eq_get (show rS4 ≠ .x0 by decide),
            reg_ne_get (show rS3 ≠ rS9 by decide), s51, s50, s49, s48, s47, s46, s45, s44,
            reg_ne_get (show rS8 ≠ rS9 by decide), reg_ne_get (show rT4 ≠ rS9 by decide),
            reg_ne_get (show rS7 ≠ rS9 by decide), reg_ne_get (show rT3 ≠ rS9 by decide),
            reg_ne_get (show rT2 ≠ rS9 by decide), hs43_s9, sext12_nat 511 (by decide)]
          have h1 := bv64_andi_pow2_sub1 pos 9 hpos_64 (by decide) (by decide)
          simpa [leaf0, layerLeaf, layerShift, layerHp] using h1)
      (by simp only [s56, s55, s54, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS2 ≠ rS5 by decide), reg_ne_get (show rS6 ≠ rS5 by decide),
            reg_eq_get (show rS5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
      (by simp only [s56, s55, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS2 ≠ rS6 by decide), reg_eq_get (show rS6 ≠ .x0 by decide),
            s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41,
            reg_ne_get (show rS5 ≠ rGp by decide), reg_ne_get (show rS4 ≠ rGp by decide),
            reg_ne_get (show rS3 ≠ rGp by decide), reg_ne_get (show rS8 ≠ rGp by decide),
            reg_ne_get (show rT4 ≠ rGp by decide), reg_ne_get (show rS7 ≠ rGp by decide),
            reg_ne_get (show rT3 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            reg_ne_get (show rS9 ≠ rGp by decide), hs40_gp,
            sext12_nat 1040 (by decide), bv64_add_ofNat GP_BASE 1040 (by decide)])
      (by simp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rS2 ≠ rS7 by decide), reg_ne_get (show rS6 ≠ rS7 by decide),
            reg_ne_get (show rS5 ≠ rS7 by decide), reg_ne_get (show rS4 ≠ rS7 by decide),
            reg_ne_get (show rS3 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
            reg_ne_get (show rT4 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
            reg_eq_get (show rT4 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rT2 by decide),
            reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
            reg_ne_get (show rT3 ≠ rT1 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
            reg_ne_get (show rS9 ≠ rT1 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
            hs40_mem, hs40_t1, hs37_h1, show (60#6 : BitVec 6).toNat = 60 by decide,
            show (4#6 : BitVec 6).toNat = 4 by decide, Nat.mul_zero, BitVec.ushiftRight_zero]
          exact hfi.1)
      (by simp only [s56, s55, s54, s53, s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rS2 ≠ rS8 by decide), reg_ne_get (show rS6 ≠ rS8 by decide),
            reg_ne_get (show rS5 ≠ rS8 by decide), reg_ne_get (show rS4 ≠ rS8 by decide),
            reg_ne_get (show rS3 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
            reg_eq_get (show rT4 ≠ .x0 by decide), reg_ne_get (show rT4 ≠ rS8 by decide),
            reg_ne_get (show rS8 ≠ rT3 by decide), reg_ne_get (show rS7 ≠ rT3 by decide),
            reg_ne_get (show rT4 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
            reg_ne_get (show rS7 ≠ rT2 by decide), reg_ne_get (show rT4 ≠ rT2 by decide),
            reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
            MachineState.getMem_setPC, MachineState.getMem_setReg, hs40_mem, hs37_h1, hs37_h2,
            show (60#6 : BitVec 6).toNat = 60 by decide, show (4#6 : BitVec 6).toNat = 4 by decide,
            Nat.mul_zero, BitVec.ushiftRight_zero]
          exact hfi.2)
      (hvin37.of_memAgree (fun a _ => hs56_mem a))
      (fun i hi => absurd hi (Nat.not_lt_zero i.val))
    refine RunsP.bind hfl ?_
    intro forsRoots sf hsf
    rcases hsf with ⟨hsf_pc, hsf_gp, hsf_s2, hsf_s3, hsf_s4, hsf_reg, hsf_fr, hsf_out⟩
    -- Run `verify_phase2_tail` (`qForsCompress` + wctr unpack)
    simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    have hp2t := verify_phase2_tail msg pk sigBytes tree0 leaf0 htr0_lt hlf0_lt forsRoots sf hsf_pc
      hsf_gp hsf_s3 hsf_s4 (by rw [hsf_reg rS11 (by simp), hs56_reg rS11 (by simp), hs37_s11]) hsf_fr
    refine RunsP.bind hp2t ?_
    intro ansF sp3 hsp3
    rcases hsp3 with ⟨hsp3_pc, hsp3_gp, hsp3_s5, hsp3_s7, hsp3_s8, hsp3_c0, hsp3_c1, hsp3_reg, hsp3_out⟩
    have hsp3_out0 : MemAgree OutsideVerifyScratch s0 sp3 :=
      (hs37_out.mono fun a ha => by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega).trans
        (MemAgree.trans (fun a _ => hs56_mem a) (hsf_out.trans hsp3_out))
    have hvin3 : VerifyInputsMem msg pk sigBytes sp3 := hvin0.of_memAgree hsp3_out0
    -- Run `verify_ht_loop` (5 layers)
    have hht := verify_ht_loop msg pk sigBytes pos hpos_lt (sf.getMem 4480#64) (sf.getMem 4488#64)
      HT_LAYERS 0 (by decide) (by decide) (hashLoNode ansF) sp3 hsp3_pc hsp3_gp
      (by rw [hsp3_reg rSp (by simp), hsf_reg rSp (by simp), hs56_reg rSp (by simp), hs37_sp])
      (by rw [hsp3_reg rS2 (by simp), hsf_s2])
      hsp3_s5 (by simpa using hsp3_s7) (by simpa using hsp3_s8)
      (by rw [hsp3_reg rS9 (by simp), hsf_reg rS9 (by simp), hs56_s9]; simp)
      hsp3_c0 hsp3_c1
      (hsp3_out 4480#64 ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩)
      (hsp3_out 4488#64 ⟨by dsimp [Outside]; decide, by dsimp [Outside, MEMORY_BYTES]; omega⟩)
      hvin3
    refine RunsP.bind hht ?_
    intro htRes sv hsv
    cases htRes with
    | none =>
      exact (verify_fail_runs hsv).conseq (fun _ _ h => h) (by omega) (by omega)
    | some topRoot =>
      rcases hsv with ⟨hsv_pc, hsv_s0, hsv_s1, hsv_out⟩
      have hvin_v : VerifyInputsMem msg pk sigBytes sv := hvin3.of_memAgree hsv_out
      -- `[30] LD t1, zero, 64; [31] BNE s0, t1, 24; [32] LD t1, zero, 72; [33] BNE s1, t1, 16; [34..36] halt 0`
      by_cases hlo : nodeLo topRoot = nodeLo pk
      · by_cases hhi : nodeHi topRoot = nodeHi pk
        · have heq : topRoot = pk := (node_eq_iff_lo_hi topRoot pk).mpr ⟨hlo, hhi⟩
          simp only [heq, decide_true]
          refine RunsP.step_ld codeAt_verify_p5 (k := 30) (addr := 64) rfl hsv_pc (by decide)
            (by rw [getReg_x0, bv64_zero_imm12 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
          set sv1 := (sv.setReg rT1 (sv.getMem 64#64)).setPC (sv.pc + 4)
          have hsv1_pc : sv1.pc = BitVec.ofNat 64 (0x1324 + 4 * 31) := by simp only [sv1, hsv_pc, pc_setPC, bv64_add_4_mul 0x1324 30 (by decide)]
          have hsv1_s0 : sv1.getReg rS0 = nodeLo pk := by
            simp only [sv1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS0 by decide), hsv_s0, hlo]
          have hsv1_t1 : sv1.getReg rT1 = nodeLo pk := by
            simp only [sv1, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hvin_v.pk0]
          refine RunsP.step_alu codeAt_verify_p5 (k := 31) rfl hsv1_pc (by decide)
            (supported_of_codeAt codeAt_verify_p5 (k := 31) rfl) (by decide) rfl ?_
          set sv2 := execInstrBr sv1 (.BNE rS0 rT1 (imm13 24))
          have hsv2_pc : sv2.pc = BitVec.ofNat 64 (0x1324 + 4 * 32) := by
            simp only [sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, pc_setPC, hsv1_pc, bv64_add_4_mul 0x1324 31 (by decide)]
          refine RunsP.step_ld codeAt_verify_p5 (k := 32) (addr := 72) rfl hsv2_pc (by decide)
            (by rw [getReg_x0, bv64_zero_imm12 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
          set sv3 := (sv2.setReg rT1 (sv2.getMem 72#64)).setPC (sv2.pc + 4)
          have hsv3_pc : sv3.pc = BitVec.ofNat 64 (0x1324 + 4 * 33) := by simp only [sv3, hsv2_pc, pc_setPC, bv64_add_4_mul 0x1324 32 (by decide)]
          have hsv3_s1 : sv3.getReg rS1 = nodeHi pk := by
            simp only [sv3, sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS1 by decide)]
            simp only [sv1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS1 by decide), hsv_s1, hhi]
          have hsv3_t1 : sv3.getReg rT1 = nodeHi pk := by
            simp only [sv3, sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), MachineState.getMem_setPC]
            simp only [sv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hvin_v.pk1]
          refine RunsP.step_alu codeAt_verify_p5 (k := 33) rfl hsv3_pc (by decide)
            (supported_of_codeAt codeAt_verify_p5 (k := 33) rfl) (by decide) rfl ?_
          set sv4 := execInstrBr sv3 (.BNE rS1 rT1 (imm13 16))
          have hsv4_pc : sv4.pc = BitVec.ofNat 64 (0x1324 + 4 * 34) := by
            simp only [sv4, execInstrBr, hsv3_s1, hsv3_t1, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, pc_setPC, hsv3_pc, bv64_add_4_mul 0x1324 33 (by decide)]
          refine RunsP.step_alu codeAt_verify_p5 (k := 34) rfl hsv4_pc (by decide) trivial (by decide) rfl ?_
          set sv5 := execInstrBr sv4 (.ADDI rT0 rZero (imm12 1))
          have hsv5_pc : sv5.pc = BitVec.ofNat 64 (0x1324 + 4 * 35) := by simp only [sv5, execInstrBr, hsv4_pc, pc_setPC, bv64_add_4_mul 0x1324 34 (by decide)]
          refine RunsP.step_alu codeAt_verify_p5 (k := 35) rfl hsv5_pc (by decide) trivial (by decide) rfl ?_
          set sv6 := execInstrBr sv5 (.ADDI rA0 rZero (imm12 0))
          have hsv6_pc : sv6.pc = BitVec.ofNat 64 (0x1324 + 4 * 36) := by simp only [sv6, execInstrBr, hsv5_pc, pc_setPC, bv64_add_4_mul 0x1324 35 (by decide)]
          refine RunsP.ret ⟨fetch_of_codeAt_opt codeAt_verify_p5 (k := 36) rfl hsv6_pc (by decide), ?_, ?_⟩
          · simp only [sv6, sv5, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA0 ≠ rT0 by decide),
              reg_eq_get (show rT0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)]
          · simp only [sv6, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rA0 ≠ .x0 by decide),
              getReg_x0, bv64_zero_imm12 0 (by decide)]
        · have hne : topRoot ≠ pk := fun h => hhi ((node_eq_iff_lo_hi topRoot pk).mp h).2
          simp only [hne, decide_false]
          refine RunsP.step_ld codeAt_verify_p5 (k := 30) (addr := 64) rfl hsv_pc (by decide)
            (by rw [getReg_x0, bv64_zero_imm12 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
          set sv1 := (sv.setReg rT1 (sv.getMem 64#64)).setPC (sv.pc + 4)
          have hsv1_pc : sv1.pc = BitVec.ofNat 64 (0x1324 + 4 * 31) := by simp only [sv1, hsv_pc, pc_setPC, bv64_add_4_mul 0x1324 30 (by decide)]
          have hsv1_s0 : sv1.getReg rS0 = nodeLo pk := by
            simp only [sv1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS0 by decide), hsv_s0, hlo]
          have hsv1_t1 : sv1.getReg rT1 = nodeLo pk := by
            simp only [sv1, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hvin_v.pk0]
          refine RunsP.step_alu codeAt_verify_p5 (k := 31) rfl hsv1_pc (by decide)
            (supported_of_codeAt codeAt_verify_p5 (k := 31) rfl) (by decide) rfl ?_
          set sv2 := execInstrBr sv1 (.BNE rS0 rT1 (imm13 24))
          have hsv2_pc : sv2.pc = BitVec.ofNat 64 (0x1324 + 4 * 32) := by
            simp only [sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, pc_setPC, hsv1_pc, bv64_add_4_mul 0x1324 31 (by decide)]
          refine RunsP.step_ld codeAt_verify_p5 (k := 32) (addr := 72) rfl hsv2_pc (by decide)
            (by rw [getReg_x0, bv64_zero_imm12 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
          set sv3 := (sv2.setReg rT1 (sv2.getMem 72#64)).setPC (sv2.pc + 4)
          have hsv3_pc : sv3.pc = BitVec.ofNat 64 (0x1324 + 4 * 33) := by simp only [sv3, hsv2_pc, pc_setPC, bv64_add_4_mul 0x1324 32 (by decide)]
          have hsv3_s1 : sv3.getReg rS1 = nodeHi topRoot := by
            simp only [sv3, sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS1 by decide)]
            simp only [sv1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS1 by decide), hsv_s1]
          have hsv3_t1 : sv3.getReg rT1 = nodeHi pk := by
            simp only [sv3, sv2, execInstrBr, hsv1_s0, hsv1_t1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), MachineState.getMem_setPC]
            simp only [sv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hvin_v.pk1]
          have hbne_hi : (nodeHi topRoot != nodeHi pk) = true := by simp [bne, beq_iff_eq, hhi]
          refine RunsP.step_alu codeAt_verify_p5 (k := 33) rfl hsv3_pc (by decide)
            (supported_of_codeAt codeAt_verify_p5 (k := 33) rfl) (by decide) rfl ?_
          refine verify_fail_runs ?_
          simp only [execInstrBr, hsv3_s1, hsv3_t1, hbne_hi, ↓reduceIte, pc_setPC, hsv3_pc]
          rw [bv64_add_sext13 (0x1324 + 4 * 33) 16 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      · have hne : topRoot ≠ pk := fun h => hlo ((node_eq_iff_lo_hi topRoot pk).mp h).1
        simp only [hne, decide_false]
        refine RunsP.conseq (s1 := 4) (c1 := 4) ?_ (fun _ _ h => h) (by decide) (by decide)
        refine RunsP.step_ld codeAt_verify_p5 (k := 30) (addr := 64) rfl hsv_pc (by decide)
          (by rw [getReg_x0, bv64_zero_imm12 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set sv1 := (sv.setReg rT1 (sv.getMem 64#64)).setPC (sv.pc + 4)
        have hsv1_pc : sv1.pc = BitVec.ofNat 64 (0x1324 + 4 * 31) := by simp only [sv1, hsv_pc, pc_setPC, bv64_add_4_mul 0x1324 30 (by decide)]
        have hsv1_s0 : sv1.getReg rS0 = nodeLo topRoot := by
          simp only [sv1, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS0 by decide), hsv_s0]
        have hsv1_t1 : sv1.getReg rT1 = nodeLo pk := by
          simp only [sv1, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hvin_v.pk0]
        have hbne_lo : (nodeLo topRoot != nodeLo pk) = true := by simp [bne, beq_iff_eq, hlo]
        refine RunsP.step_alu codeAt_verify_p5 (k := 31) rfl hsv1_pc (by decide)
          (supported_of_codeAt codeAt_verify_p5 (k := 31) rfl) (by decide) rfl ?_
        refine verify_fail_runs ?_
        simp only [execInstrBr, hsv1_s0, hsv1_t1, hbne_lo, ↓reduceIte, pc_setPC, hsv1_pc]
        rw [bv64_add_sext13 (0x1324 + 4 * 31) 24 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  · -- PoW failed! BNE taken -> `v_fail` (`5` steps ≤ `rem2S`)!
    have hpow_f : powOk dig = false := Bool.eq_false_iff.mpr hpow
    simp only [hpow_f, Bool.not_false, ↓reduceIte]
    have hsh47_ne : (wordOf256 dig 0 <<< 47) ≠ 0#64 := fun h => hpow ((powOk_iff_shl47 dig).mpr h)
    have hbne47 : ((wordOf256 dig 0 <<< 47) != 0#64) = true := by simp [bne, beq_iff_eq, hsh47_ne]
    refine RunsP.conseq (s1 := 5) (c1 := 5) ?_ (fun _ _ h => h)
      (by dsimp [rem2S]; omega) (by dsimp [rem2C]; omega)
    refine RunsP.step_ld codeAt_verify_p1 (k := 37) (addr := 0x2040) rfl hs37_pc (by decide)
      (by rw [hs37_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
    set s38 := (s37.setReg rT1 (s37.getMem 0x2040#64)).setPC (s37.pc + 4)
    have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1000 + 4 * 38) := by simp only [s38, hs37_pc, pc_setPC, bv64_add_4_mul 0x1000 37 (by decide)]
    refine RunsP.step_alu codeAt_verify_p1 (k := 38) rfl hs38_pc (by decide) trivial (by decide) rfl ?_
    set s39 := execInstrBr s38 (.SLLI rT2 rT1 47#6)
    have hs39_pc : s39.pc = BitVec.ofNat 64 (0x1000 + 4 * 39) := by simp only [s39, execInstrBr, hs38_pc, pc_setPC, bv64_add_4_mul 0x1000 38 (by decide)]
    have hs39_t2 : s39.getReg rT2 = wordOf256 dig 0 <<< 47 := by
      simp only [s39, s38, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hs37_h0, show (47#6 : BitVec 6).toNat = 47 by decide]
    refine RunsP.step_alu codeAt_verify_p1 (k := 39) rfl hs39_pc (by decide)
      (supported_of_codeAt codeAt_verify_p1 (k := 39) rfl) (by decide) rfl ?_
    refine verify_fail_runs ?_
    simp only [execInstrBr, hs39_t2, getReg_x0, hbne47, ↓reduceIte, pc_setPC, hs39_pc]
    rw [bv64_add_sext13 (0x1000 + 4 * 39) 796 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl

theorem verify_refines (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES) :
    ((fun r => r.output) <$> submission.run .verify (msg, pk, sigBytes) =
      (fun ok => if ok then some () else none) <$> verifySpec msg pk (decodeSig sigBytes)) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .verify (msg, pk, sigBytes))).compressions =
      evalBlocks hash (verifySpec msg pk (decodeSig sigBytes))) ∧
    (∀ hash, (evalWithAnswerFn hash (submission.run .verify (msg, pk, sigBytes))).cycles ≤
      VERIFY_CYCLE_BOUND) := by
  have hlt_steps : VERIFY_MAX_STEPS + 1 ≤ CYCLE_LIMIT := by
    dsimp [VERIFY_MAX_STEPS, VF_FORS_ITER_STEPS, VF_HT_ITER_STEPS, VF_HT_WOTS_STEPS,
      FORS_HEIGHT, CYCLE_LIMIT]; omega
  exact RunsP.halt (sub := submission) (p := .verify) (input := (msg, pk, sigBytes))
    (outFn := fun ok => if ok then some () else none)
    (verify_runs msg pk sigBytes) hlt_steps (fun ok s' ⟨hf, hx5, hiff⟩ =>
      ⟨hf, hx5,
       fun h0 => by rw [if_pos (hiff.mp h0)]; rfl,
       fun hne => by
         have hf' : ok = false := by cases ok with | false => rfl | true => exact absurd (hiff.mpr rfl) hne
         simp [hf']⟩)

end ShrincsGolfCandidate.RiscvVerifyProof
