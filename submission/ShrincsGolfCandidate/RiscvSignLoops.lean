import ShrincsGolfCandidate.RiscvPrograms
import ShrincsGolfCandidate.RiscvKeygenProof
import ShrincsGolfCandidate.RiscvVerifyLoops

/-!
# RV64I Sign Loop Specifications (`RiscvSignLoops`)

Proves the foundational definitions and inner loops of `signImage`:
1. `SignInputsMem`, `OutsideSignScratch`, `initialState_sign`
2. `sign_fail_runs` (`signPhase6[36..38]`, halts with exit code `1`)
3. `sign_top_leaves_loop` (`signPhase1[8..16]`, matches `Spec.signTopLeavesLoop`)
4. `sign_pow_loop` (`signPhase2[18..27]`, matches `Spec.grindPowLoop`)
5. `sign_fors_pair_loop` (`signPhase3b[0..57]`, matches `Spec.forsPairsLoop`)
6. `sign_fors_tree_loop` (`signPhase3a` + `signPhase3b` + `signPhase4[0..17]`, matches `Spec.forsTreesLoop`)
7. `sign_xmss_leaves_loop` (`signPhase5[27..37]`, matches `Spec.xmssLeavesLoop`)
8. `sign_copy_top_loop` (`signPhase6[20..25]`, copies `TOP_LEAVES` to `MERKLE_BUF`)
-/

namespace ShrincsGolfCandidate.RiscvSignLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
open ShrincsGolfCandidate.RiscvAsm ShrincsGolfCandidate.RiscvHoare
open ShrincsGolfCandidate.RiscvStep ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2
open ShrincsGolfCandidate.RiscvPrograms ShrincsGolfCandidate.RiscvKeygenProof
open ShrincsGolfCandidate.RiscvVerifyLoops

/-! ### 1. Sign Input Memory Predicate & `initialState_sign` -/

/-- All sign inputs (`SK` at `0..31`, `MSG` at `32..63`) in memory. -/
structure SignInputsMem (sk : SecretKey) (msg : Message) (s : MachineState) : Prop where
  sk0  : s.getMem 0#64  = wordOf256 sk 0
  sk1  : s.getMem 8#64  = wordOf256 sk 1
  sk2  : s.getMem 16#64 = wordOf256 sk 2
  sk3  : s.getMem 24#64 = wordOf256 sk 3
  msg0 : s.getMem 32#64 = wordOf256 msg 0
  msg1 : s.getMem 40#64 = wordOf256 msg 1
  msg2 : s.getMem 48#64 = wordOf256 msg 2
  msg3 : s.getMem 56#64 = wordOf256 msg 3

/-- Addresses outside all temporary scratch areas of `sign`:
`QBUF1/HOUT` `[0x2000, 0x2060)`, `QBUF6` `[0x2400, 0x2580)`, `MERKLE_BUF` `[0x10000, 0x30000)`,
and stack `[MEMORY_BYTES - 256, MEMORY_BYTES)`.
Notice that `[0, 0x2000)` (`SK`, `MSG`, `SIG`), `TAIL` (`0x2080`), `CUR` (`0x20A0`), `PK_TMP` (`0x20B0`),
and `TOP_LEAVES` (`0x4000..0x4800`) ALL satisfy `OutsideSignScratch`! -/
def OutsideSignScratch (a : Nat) : Prop :=
  OutsideScratch a ∧ Outside 0x2400 0x2580 a ∧
  Outside MERKLE_BUF_BASE (MERKLE_BUF_BASE + 0x20000) a ∧
  Outside (MEMORY_BYTES - 256) MEMORY_BYTES a

theorem outsideSignScratch_of_lt_0x2000 {a : Nat} (ha : a < 0x2000) : OutsideSignScratch a :=
  ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
   by dsimp [Outside]; omega,
   by dsimp [Outside, MERKLE_BUF_BASE]; omega,
   by dsimp [Outside, MEMORY_BYTES]; omega⟩

theorem SignInputsMem.of_memAgree {sk : SecretKey} {msg : Message} {s1 s2 : MachineState}
    {P : Nat → Prop} (h : SignInputsMem sk msg s1) (hag : MemAgree P s1 s2)
    (hP : ∀ a, a < 64 → P a) : SignInputsMem sk msg s2 where
  sk0  := (hag 0#64  (hP 0  (by decide))).trans h.sk0
  sk1  := (hag 8#64  (hP 8  (by decide))).trans h.sk1
  sk2  := (hag 16#64 (hP 16 (by decide))).trans h.sk2
  sk3  := (hag 24#64 (hP 24 (by decide))).trans h.sk3
  msg0 := (hag 32#64 (hP 32 (by decide))).trans h.msg0
  msg1 := (hag 40#64 (hP 40 (by decide))).trans h.msg1
  msg2 := (hag 48#64 (hP 48 (by decide))).trans h.msg2
  msg3 := (hag 56#64 (hP 56 (by decide))).trans h.msg3

theorem initialState_sign (sk : SecretKey) (msg : Message) :
    let s0 := initialState submission .sign (sk, msg)
    s0.pc = 0x1000#64 ∧
    s0.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
    SignInputsMem sk msg s0 := by
  dsimp only [initialState, submission, candidateLayout, candidateSizes, inputBuffers, List.foldl]
  rw [dataBase_sign]
  have hnil : Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 MEMORY_BYTES) signImage.data =
      Riscv.initialMachine := by simp [signImage, assemble]
  rw [hnil]
  set sA := Riscv.initialMachine.writeBytesAsWords 0#64 (bytes sk)
  set sB := sA.writeBytesAsWords 32#64 (bytes msg)
  have hlen_msg : (bytes msg).length = 32 := by simp [bytes]
  have hB_out : ∀ a : Nat, a < 32 → sB.getMem (BitVec.ofNat 64 a) = sA.getMem (BitVec.ofNat 64 a) := fun a ha =>
    writeBytesAsWords_getMem_out sA 32 (bytes msg) (BitVec.ofNat 64 a)
      (by rw [hlen_msg]; decide)
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  refine ⟨by simp [sB, sA, Riscv.initialMachine], by simp [MachineState.getReg_setReg_eq], ?_⟩
  refine {
    sk0 := by
      simp only [MachineState.getMem_setReg]; rw [hB_out 0 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 0 (by decide) (by decide)
    sk1 := by
      simp only [MachineState.getMem_setReg]; rw [hB_out 8 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 1 (by decide) (by decide)
    sk2 := by
      simp only [MachineState.getMem_setReg]; rw [hB_out 16 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 2 (by decide) (by decide)
    sk3 := by
      simp only [MachineState.getMem_setReg]; rw [hB_out 24 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 0 sk 3 (by decide) (by decide)
    msg0 := by
      simp only [MachineState.getMem_setReg]
      simpa [wordOf256] using writeBytesAsWords_bytes_full sA 32 msg 0 (by decide) (by decide)
    msg1 := by
      simp only [MachineState.getMem_setReg]
      simpa [wordOf256] using writeBytesAsWords_bytes_full sA 32 msg 1 (by decide) (by decide)
    msg2 := by
      simp only [MachineState.getMem_setReg]
      simpa [wordOf256] using writeBytesAsWords_bytes_full sA 32 msg 2 (by decide) (by decide)
    msg3 := by
      simp only [MachineState.getMem_setReg]
      simpa [wordOf256] using writeBytesAsWords_bytes_full sA 32 msg 3 (by decide) (by decide)
  }

/-! ### 2. Header Bridges for Sign -/

theorem hdr0_pow_eq (ctr : Nat) (hctr : ctr < 2 ^ 32) :
    ((BitVec.ofNat 64 ctr <<< 32) ||| BitVec.ofNat 64 4) = hdr0 4 0 0 ctr := by
  rw [hdr0_eq_or 4 0 0 ctr (by decide) (by decide) (by decide) hctr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  exact Bool.or_comm _ _

theorem hdr0_prfFors_eq (leaf0 t p : Nat) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hp : p < 2 ^ 32) :
    ((BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| BitVec.ofNat 64 1) ||| (BitVec.ofNat 64 p <<< 32) =
      hdr0 1 0 (t * 512 + leaf0) p := by
  have hf2 : t * 512 + leaf0 < 65536 := by dsimp [FORS_TREES] at ht; omega
  rw [hdr0_eq_or 1 0 (t * 512 + leaf0) p (by decide) (by decide) hf2 hp]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  ac_rfl

theorem hdr0_forsLeaf_even_eq (leaf0 t p : Nat) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hp : p < 4096) :
    ((BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| (BitVec.ofNat 64 p <<< 33)) ||| BitVec.ofNat 64 6 =
      hdr0 6 0 (t * 512 + leaf0) (2 * p) := by
  have hsh : (BitVec.ofNat 64 p <<< 33) = (BitVec.ofNat 64 (2 * p) <<< 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * p < 2 ^ 64 by omega), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  rw [hsh]
  have hf2 : t * 512 + leaf0 < 65536 := by dsimp [FORS_TREES] at ht; omega
  rw [hdr0_eq_or 6 0 (t * 512 + leaf0) (2 * p) (by decide) (by decide) hf2 (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  ac_rfl

theorem hdr0_forsLeaf_odd_eq (leaf0 t p : Nat) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hp : p < 4096) :
    ((BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| (BitVec.ofNat 64 (2 * p + 1) <<< 32)) ||| BitVec.ofNat 64 6 =
      hdr0 6 0 (t * 512 + leaf0) (2 * p + 1) := by
  have hf2 : t * 512 + leaf0 < 65536 := by dsimp [FORS_TREES] at ht; omega
  rw [hdr0_eq_or 6 0 (t * 512 + leaf0) (2 * p + 1) (by decide) (by decide) hf2 (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  ac_rfl

/-! ### 3. `sign_fail_runs` (`signPhase6[36..38]`, base `0x1424`) -/

theorem sign_fail_runs {α : Type} {s : MachineState}
    (hpc : s.pc = BitVec.ofNat 64 (0x1424 + 4 * 36)) :
    RunsP signImage s (pure (none : Option α))
      (fun res s' => res = none ∧ fetch signImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 1#64) 2 2 := by
  rw [show (2 : Nat) = ((0 + 1) + 1) by omega]
  refine RunsP.step_alu codeAt_sign_p6 (k := 36) rfl hpc (by decide) trivial (by decide) rfl ?_
  set s1 := execInstrBr s (.ADDI rT0 rZero (imm12 1))
  have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1424 + 4 * 37) := by
    simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1424 36 (by decide)]
  refine RunsP.step_alu codeAt_sign_p6 (k := 37) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
  set s2 := execInstrBr s1 (.ADDI rA0 rZero (imm12 1))
  have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1424 + 4 * 38) := by
    simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x1424 37 (by decide)]
  refine RunsP.ret ⟨rfl, fetch_of_codeAt_opt codeAt_sign_p6 (k := 38) rfl hs2_pc (by decide), ?_, ?_⟩
  · simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA0 ≠ rT0 by decide),
      reg_eq_get (show rT0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)]
  · simp only [s2, execInstrBr, MachineState.getReg_setPC,
      reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)]

/-! ### 4. `sign_top_leaves_loop` (`signPhase1[8..16]`, base `0x1000`) -/

def SIGN_TOP_LEAF_STEPS : Nat := 1 + WLG_MAX_STEPS + 8
def SIGN_TOP_LEAF_CYCS  : Nat := 1 + WLG_MAX_CYCS + 8

set_option maxHeartbeats 800000 in
theorem sign_top_leaves_loop (sk : SecretKey) (msg : Message) :
    ∀ (rem idx : Nat) (_hrem : 0 < rem) (_hsum : idx + rem = 2 ^ 7)
      (leaves : Fin (2 ^ 7) → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg rS3 = BitVec.ofNat 64 4 →
      s.getReg rS4 = BitVec.ofNat 64 0 →
      s.getReg rS5 = BitVec.ofNat 64 idx →
      s.getReg rS6 = BitVec.ofNat 64 0 →
      s.getReg rS7 = BitVec.ofNat 64 (0x4000 + 16 * idx) →
      s.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
      s.getReg rS9 = BitVec.ofNat 64 128 →
      SignInputsMem sk msg s →
      (∀ i : Fin (2 ^ 7), i.val < idx →
        s.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val)) = nodeLo (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val + 8)) = nodeHi (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (leaves i)) →
      RunsP signImage s
        (signTopLeavesLoop sk rem idx leaves)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
          SignInputsMem sk msg s' ∧
          (∀ i : Fin (2 ^ 7),
            s'.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val)) = nodeLo (res i) ∧
            s'.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val + 8)) = nodeHi (res i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res i)))
        (rem * SIGN_TOP_LEAF_STEPS) (rem * SIGN_TOP_LEAF_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro idx _ hsum leaves s hpc hgp hsp hs3 hs4 hs5 hs6 hs7 hs8 hs9 hsin hleaves
    have hi_lt : idx < 2 ^ 7 := by omega
    have hbd : 0x4000 + 16 * idx + 8 ≤ MEMORY_BYTES ∧ 0x4000 + 16 * idx + 8 + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 16 * idx + 8 ≤ MEMORY_BYTES ∧ MERKLE_BUF_BASE + 16 * idx + 8 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega
    have hspec :
        signTopLeavesLoop sk (k + 1) idx leaves =
        (wotsLeafGen 4 0 idx sk (fun _ => 0) >>= fun wres =>
          signTopLeavesLoop sk k (idx + 1) (Function.update leaves ⟨idx, hi_lt⟩ wres.1)) := by
      conv_lhs => unfold signTopLeavesLoop
      rw [dif_pos hi_lt]
    rw [hspec]
    rw [show (k + 1) * SIGN_TOP_LEAF_STEPS = (WLG_MAX_STEPS + (8 + k * SIGN_TOP_LEAF_STEPS)) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_TOP_LEAF_STEPS]; omega,
        show (k + 1) * SIGN_TOP_LEAF_CYCS = (WLG_MAX_CYCS + (8 + k * SIGN_TOP_LEAF_CYCS)) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_TOP_LEAF_CYCS]; omega]
    refine RunsP.step_alu codeAt_sign_p1 (k := 8) rfl hpc (by decide)
      (supported_of_codeAt codeAt_sign_p1 (k := 8) rfl) (by decide) rfl ?_
    set s9_call := execInstrBr s (.JAL rRa (imm21 1388))
    have hs9c_pc : s9_call.pc = BitVec.ofNat 64 0x158c := by
      simp only [s9_call, execInstrBr, pc_setPC, hpc]
      rw [bv64_add_sext21 (0x1000 + 4 * 8) 1388 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs9c_reg : ∀ r, r ≠ rRa → s9_call.getReg r = s.getReg r := fun r hr => by
      simp only [s9_call, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
    have hs9c_mem : ∀ a, s9_call.getMem a = s.getMem a := fun a => by
      simp only [s9_call, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hwlg := subWotsLeafGen_runs (retPC := 0x1000 + 4 * 9) (layer := 4) (tree := 0) (leaf := idx)
      (sp0 := MEMORY_BYTES) (capPtr := 0) (d := 0)
      codeAt_sign_wotsLeafGen codeAt_sign_hash1 codeAt_sign_wotsChain
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) (le_refl _) (by decide) (Or.inl rfl)
      hs9c_pc (by rw [hs9c_reg rGp (by decide), hgp])
      (by simp only [s9_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hpc, bv64_add_4_mul 0x1000 8 (by decide)])
      (by rw [hs9c_reg rSp (by decide), hsp])
      (by rw [hs9c_reg rS3 (by decide), hs3])
      (by rw [hs9c_reg rS4 (by decide), hs4])
      (by rw [hs9c_reg rS5 (by decide), hs5])
      (by rw [hs9c_reg rS6 (by decide), hs6])
      (fun h => absurd rfl h) (fun h => absurd rfl h)
      (by rw [hs9c_mem]; exact hsin.sk0) (by rw [hs9c_mem]; exact hsin.sk1)
      (by rw [hs9c_mem]; exact hsin.sk2) (by rw [hs9c_mem]; exact hsin.sk3)
    simp only [↓reduceIte] at hwlg
    refine RunsP.bind hwlg ?_
    intro wres s9 hs9
    rcases hs9 with ⟨hs9_pc, hs9_s0, hs9_s1, _, hs9_reg, hs9_agree⟩
    have hs9_reg_s : ∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 →
        s9.getReg r = s.getReg r := fun r hr => by
      rw [hs9_reg r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hs9c_reg _ (by decide)
    have hs9_s7 : s9.getReg rS7 = BitVec.ofNat 64 (0x4000 + 16 * idx) := by rw [hs9_reg_s rS7 (by simp), hs7]
    have hs9_s8 : s9.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) := by rw [hs9_reg_s rS8 (by simp), hs8]
    rw [show 8 + k * SIGN_TOP_LEAF_STEPS =
          ((((((((k * SIGN_TOP_LEAF_STEPS) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 8 + k * SIGN_TOP_LEAF_CYCS =
          ((((((((k * SIGN_TOP_LEAF_CYCS) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_sd codeAt_sign_p1 (k := 9) (addr := 0x4000 + 16 * idx) rfl hs9_pc (by decide)
      (by rw [hs9_s7, sext12_nat 0 (by decide), bv64_add_ofNat (0x4000 + 16 * idx) 0 (by omega), Nat.add_zero])
      (by omega) hbd.1 ?_
    set s10 := (s9.setMem (BitVec.ofNat 64 (0x4000 + 16 * idx)) (s9.getReg rS0)).setPC (s9.pc + 4)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1000 + 4 * 10) := by simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x1000 9 (by decide)]
    refine RunsP.step_sd codeAt_sign_p1 (k := 10) (addr := 0x4000 + 16 * idx + 8) rfl hs10_pc (by decide)
      (by simp only [s10, MachineState.getReg_setPC, getReg_setMem, hs9_s7, sext12_nat 8 (by decide),
            bv64_add_ofNat (0x4000 + 16 * idx) 8 (by omega)])
      (by omega) hbd.2.1 ?_
    set s11 := (s10.setMem (BitVec.ofNat 64 (0x4000 + 16 * idx + 8)) (s10.getReg rS1)).setPC (s10.pc + 4)
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1000 + 4 * 11) := by simp only [s11, hs10_pc, pc_setPC, bv64_add_4_mul 0x1000 10 (by decide)]
    refine RunsP.step_sd codeAt_sign_p1 (k := 11) (addr := MERKLE_BUF_BASE + 16 * idx) rfl hs11_pc (by decide)
      (by simp only [s11, s10, MachineState.getReg_setPC, getReg_setMem, hs9_s8, sext12_nat 0 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
      (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.1 ?_
    set s12 := (s11.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) (s11.getReg rS0)).setPC (s11.pc + 4)
    have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1000 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x1000 11 (by decide)]
    refine RunsP.step_sd codeAt_sign_p1 (k := 12) (addr := MERKLE_BUF_BASE + 16 * idx + 8) rfl hs12_pc (by decide)
      (by simp only [s12, s11, s10, MachineState.getReg_setPC, getReg_setMem, hs9_s8, sext12_nat 8 (by decide),
            bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
      (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.2 ?_
    set s13 := (s12.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) (s12.getReg rS1)).setPC (s12.pc + 4)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1000 + 4 * 13) := by simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul 0x1000 12 (by decide)]
    refine RunsP.step_alu codeAt_sign_p1 (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
    set s14 := execInstrBr s13 (.ADDI rS7 rS7 (imm12 16))
    have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1000 + 4 * 14) := by simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x1000 13 (by decide)]
    refine RunsP.step_alu codeAt_sign_p1 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
    set s15 := execInstrBr s14 (.ADDI rS8 rS8 (imm12 16))
    have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1000 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x1000 14 (by decide)]
    refine RunsP.step_alu codeAt_sign_p1 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
    set s16 := execInstrBr s15 (.ADDI rS5 rS5 (imm12 1))
    have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1000 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x1000 15 (by decide)]
    have hs16_s5 : s16.getReg rS5 = BitVec.ofNat 64 (idx + 1) := by
      simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rS5 ≠ .x0 by decide), reg_ne_get (show rS8 ≠ rS5 by decide),
        reg_ne_get (show rS7 ≠ rS5 by decide), hs9_reg_s rS5 (by simp), hs5,
        sext12_nat 1 (by decide), bv64_add_ofNat idx 1 (by omega)]
    have hs16_s9 : s16.getReg rS9 = BitVec.ofNat 64 128 := by
      simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rS5 ≠ rS9 by decide), reg_ne_get (show rS8 ≠ rS9 by decide),
        reg_ne_get (show rS7 ≠ rS9 by decide), hs9_reg_s rS9 (by simp), hs9]
    have hs16_reg : ∀ r, r ≠ rS5 → r ≠ rS8 → r ≠ rS7 → s16.getReg r = s9.getReg r := fun r h1 h2 h3 => by
      simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
    have hs16_mem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (0x4000 + 16 * idx) →
        a ≠ BitVec.ofNat 64 (0x4000 + 16 * idx + 8) →
        a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
        a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) →
        s16.getMem a = s9.getMem a := fun a h1 h2 h3 h4 => by
      simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
        MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
    have hs16_in : MemAgree (fun a => a < 64) s s16 := fun a ha => by
      have hne : ∀ m : Nat, 0x4000 ≤ m → m < 0x30000 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [hs16_mem_ne a (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega))
            (hne _ (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
            (hne _ (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))]
      rw [hs9_agree a ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
            by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega, Or.inl rfl⟩, hs9c_mem]
    have hleaves_next : ∀ i : Fin (2 ^ 7), i.val < idx + 1 →
        s16.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val)) = nodeLo (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) ∧
        s16.getMem (BitVec.ofNat 64 (0x4000 + 16 * i.val + 8)) = nodeHi (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) ∧
        s16.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) ∧
        s16.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) := by
      intro i hi
      by_cases heq : i.val = idx
      · have hf : i = ⟨idx, hi_lt⟩ := Fin.ext heq; subst hf; simp only [Function.update_self]
        have hne_1 : BitVec.ofNat 64 (0x4000 + 16 * idx) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
          bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)
        have hne_2 : BitVec.ofNat 64 (0x4000 + 16 * idx) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) :=
          bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)
        have hne_3 : BitVec.ofNat 64 (0x4000 + 16 * idx) ≠ BitVec.ofNat 64 (0x4000 + 16 * idx + 8) :=
          bv64_ne_ofNat (by omega) (by omega) (by omega)
        have hne_4 : BitVec.ofNat 64 (0x4000 + 16 * idx + 8) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
          bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)
        have hne_5 : BitVec.ofNat 64 (0x4000 + 16 * idx + 8) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) :=
          bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)
        have hne_6 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
          bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne_1, MachineState.getMem_setMem_ne hne_2,
            MachineState.getMem_setMem_ne hne_3, MachineState.getMem_setMem_eq, hs9_s0]
        · simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne_4, MachineState.getMem_setMem_ne hne_5,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs9_s1]
        · simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne_6, MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs9_s0]
        · simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs9_s1]
      · have hne : i ≠ ⟨idx, hi_lt⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hilt : i.val < idx := by omega
        have hprev := hleaves i hilt
        have hwlg_out : ∀ m : Nat, (0x4000 ≤ m ∧ m < 0x4800) ∨ (MERKLE_BUF_BASE ≤ m ∧ m < MERKLE_BUF_BASE + 0x800) →
            s9.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m hm => by
          rw [hs9_agree _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE] at hm; omega)]
                refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [MERKLE_BUF_BASE] at hm; omega,
                        by dsimp [Outside, MERKLE_BUF_BASE] at hm ⊢; omega,
                        by dsimp [Outside, MEMORY_BYTES, MERKLE_BUF_BASE] at hm ⊢; omega, Or.inl rfl⟩), hs9c_mem]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs16_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by omega)) (bv64_ne_ofNat (by omega) (by omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hwlg_out _ (Or.inl (by omega))]; exact hprev.1
        · rw [hs16_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by omega)) (bv64_ne_ofNat (by omega) (by omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hwlg_out _ (Or.inl (by omega))]; exact hprev.2.1
        · rw [hs16_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hwlg_out _ (Or.inr (by omega))]; exact hprev.2.2.1
        · rw [hs16_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
                (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
              hwlg_out _ (Or.inr (by omega))]; exact hprev.2.2.2
    refine RunsP.step_alu codeAt_sign_p1 (k := 16) rfl hs16_pc (by decide)
      (supported_of_codeAt codeAt_sign_p1 (k := 16) rfl) (by decide) rfl ?_
    set s17 := execInstrBr s16 (.BNE rS5 rS9 (imm13 (-32)))
    cases k with
    | zero =>
      have h128 : idx + 1 = 128 := by omega
      have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 128) = false := by rw [h128]; decide
      have hs17_pc : s17.pc = BitVec.ofNat 64 (0x1000 + 4 * 17) := by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs16_pc, bv64_add_4_mul 0x1000 16 (by decide)]
      have hs17_reg : ∀ r, s17.getReg r = s16.getReg r := fun r => by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs17_mem : ∀ a, s17.getMem a = s16.getMem a := fun a => by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      simp only [signTopLeavesLoop, Nat.zero_mul]
      refine RunsP.ret ⟨hs17_pc,
        by rw [hs17_reg, hs16_reg rGp (by decide) (by decide) (by decide), hs9_reg_s rGp (by simp), hgp],
        by rw [hs17_reg, hs16_reg rSp (by decide) (by decide) (by decide), hs9_reg_s rSp (by simp), hsp],
        hsin.of_memAgree (fun a ha => (hs17_mem a).trans (hs16_in a ha)) (fun _ h => h),
        fun i => by rw [hs17_mem, hs17_mem, hs17_mem, hs17_mem]; exact hleaves_next i (by have := i.isLt; omega)⟩
    | succ k' =>
      have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 128) = true := by
        rw [bv64_bne_iff (idx + 1) 128 (by omega) (by decide)]; simp; omega
      have hs17_pc : s17.pc = BitVec.ofNat 64 (0x1000 + 4 * 8) := by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, ↓reduceIte, pc_setPC, hs16_pc]
        rw [bv64_add_sext13 (0x1000 + 4 * 16) (-32) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs17_reg : ∀ r, s17.getReg r = s16.getReg r := fun r => by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs17_mem : ∀ a, s17.getMem a = s16.getMem a := fun a => by
        simp only [s17, execInstrBr, hs16_s5, hs16_s9, hbne, ↓reduceIte, MachineState.getMem_setPC]
      exact ih (idx + 1) (Nat.succ_pos k') (by omega) (Function.update leaves ⟨idx, hi_lt⟩ wres.1) s17 hs17_pc
        (by rw [hs17_reg, hs16_reg rGp (by decide) (by decide) (by decide), hs9_reg_s rGp (by simp), hgp])
        (by rw [hs17_reg, hs16_reg rSp (by decide) (by decide) (by decide), hs9_reg_s rSp (by simp), hsp])
        (by rw [hs17_reg, hs16_reg rS3 (by decide) (by decide) (by decide), hs9_reg_s rS3 (by simp), hs3])
        (by rw [hs17_reg, hs16_reg rS4 (by decide) (by decide) (by decide), hs9_reg_s rS4 (by simp), hs4])
        (by rw [hs17_reg, hs16_s5])
        (by rw [hs17_reg, hs16_reg rS6 (by decide) (by decide) (by decide), hs9_reg_s rS6 (by simp), hs6])
        (by rw [hs17_reg]
            simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rS5 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
              reg_eq_get (show rS7 ≠ .x0 by decide), hs9_s7, sext12_nat 16 (by decide),
              bv64_add_ofNat (0x4000 + 16 * idx) 16 (by omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs17_reg]
            simp only [s16, s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rS5 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
              reg_ne_get (show rS7 ≠ rS8 by decide), hs9_s8, sext12_nat 16 (by decide),
              bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 16 (by dsimp [MERKLE_BUF_BASE]; omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs17_reg, hs16_s9])
        (hsin.of_memAgree (fun a ha => (hs17_mem a).trans (hs16_in a ha)) (fun _ h => h))
        (fun i hi => by rw [hs17_mem, hs17_mem, hs17_mem, hs17_mem]; exact hleaves_next i hi)

/-! ### 5. `sign_pow_loop` (`signPhase2[18..27]`, base `0x10d0`) -/

def SIGN_POW_ITER_STEPS : Nat := 9
def SIGN_POW_ITER_CYCS  : Nat := 8 + ORACLE_QUERY_RISCV_CYCLES

set_option maxHeartbeats 800000 in
theorem sign_pow_loop (r : Node) (mHash : BitVec 256) :
    ∀ (rem ctr : Nat) (_hrem : 0 < rem) (_hsum : ctr + rem = POW_MAX_CTR) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x10d0 + 4 * 18) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rT0 = 0#64 →
      s.getReg rA0 = BitVec.ofNat 64 0x2000 →
      s.getReg rA1 = BitVec.ofNat 64 64 →
      s.getReg rA2 = BitVec.ofNat 64 0x2040 →
      s.getReg rS9 = BitVec.ofNat 64 ctr →
      s.getReg rS10 = BitVec.ofNat 64 POW_MAX_CTR →
      s.getMem 0x2008#64 = 0#64 →
      s.getMem 0x2010#64 = nodeLo r →
      s.getMem 0x2018#64 = nodeHi r →
      s.getMem 0x2020#64 = wordOf256 mHash 0 →
      s.getMem 0x2028#64 = wordOf256 mHash 1 →
      s.getMem 0x2030#64 = wordOf256 mHash 2 →
      s.getMem 0x2038#64 = wordOf256 mHash 3 →
      RunsP signImage s
        (grindPowLoop r mHash rem ctr)
        (fun res s' =>
          match res with
          | none => fetch signImage s' = some (.base .ECALL) ∧ s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 1#64
          | some (gCtr, dig) =>
            s'.pc = BitVec.ofNat 64 (0x10d0 + 4 * 28) ∧
            s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
            s'.getReg rS9 = BitVec.ofNat 64 gCtr.toNat ∧
            s'.getMem 0x2040#64 = wordOf256 dig 0 ∧
            s'.getMem 0x2048#64 = wordOf256 dig 1 ∧
            s'.getMem 0x2050#64 = wordOf256 dig 2 ∧
            s'.getMem 0x2058#64 = wordOf256 dig 3 ∧
            (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rS9 → s'.getReg r = s.getReg r) ∧
            MemAgree OutsideScratch s s')
        (rem * SIGN_POW_ITER_STEPS + 4) (rem * SIGN_POW_ITER_CYCS + 4) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro ctr _ hsum s hpc hgp ht0 ha0 ha1 ha2 hs9 hs10 hm1 hm2 hm3 hm4 hm5 hm6 hm7
    have hctr_lt : ctr < POW_MAX_CTR := by omega
    have hctr32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold POW_MAX_CTR; decide)
    have hbd : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2000 + 64 ≤ MEMORY_BYTES ∧
        0x2040 + 32 ≤ MEMORY_BYTES ∧ 0x2040 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES]; omega
    conv_lhs => unfold grindPowLoop
    have hS : (k + 1) * SIGN_POW_ITER_STEPS + 4 = ((((k * SIGN_POW_ITER_STEPS + 4) + 5) + 1) + 1) + 1 + 1 := by
      have h1 : (k + 1) * SIGN_POW_ITER_STEPS = k * SIGN_POW_ITER_STEPS + 9 := by
        rw [Nat.add_mul, Nat.one_mul]; rfl
      omega
    have hC : (k + 1) * SIGN_POW_ITER_CYCS + 4 = ((((k * SIGN_POW_ITER_CYCS + 4) + 5) + ORACLE_QUERY_RISCV_CYCLES) + 1) + 1 + 1 := by
      have h1 : (k + 1) * SIGN_POW_ITER_CYCS = k * SIGN_POW_ITER_CYCS + (8 + ORACLE_QUERY_RISCV_CYCLES) := by
        rw [Nat.add_mul, Nat.one_mul]; rfl
      omega
    rw [hS, hC]
    -- [18..20] SLLI t1, s9, 32; ORI t1, t1, 4; SD gp, t1, 0
    refine RunsP.step_alu codeAt_sign_p2 (k := 18) rfl hpc (by decide) trivial (by decide) rfl ?_
    set s19 := execInstrBr s (.SLLI rT1 rS9 32#6)
    have hs19_pc : s19.pc = BitVec.ofNat 64 (0x10d0 + 4 * 19) := by simp only [s19, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x10d0 18 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
    set s20 := execInstrBr s19 (.ORI rT1 rT1 (imm12 4))
    have hs20_pc : s20.pc = BitVec.ofNat 64 (0x10d0 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x10d0 19 (by decide)]
    have hs20_t1 : s20.getReg rT1 = hdr0 4 0 0 ctr := by
      simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        hs9, show (32#6 : BitVec 6).toNat = 32 by decide, sext12_nat 4 (by decide)]
      exact hdr0_pow_eq ctr hctr32
    have hs20_reg : ∀ r, r ≠ rT1 → s20.getReg r = s.getReg r := fun r hr => by
      simp only [s20, s19, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
    have hs20_mem : ∀ a, s20.getMem a = s.getMem a := fun a => by
      simp only [s20, s19, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine RunsP.step_sd codeAt_sign_p2 (k := 20) (addr := 0x2000) rfl hs20_pc (by decide)
      (by rw [hs20_reg rGp (by decide), hgp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)])
      (by decide) hbd.1 ?_
    set s21 := (s20.setMem 0x2000#64 (s20.getReg rT1)).setPC (s20.pc + 4)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (0x10d0 + 4 * 21) := by simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul 0x10d0 20 (by decide)]
    have hs21_reg : ∀ r, r ≠ rT1 → s21.getReg r = s.getReg r := fun r hr => by
      simp only [s21, MachineState.getReg_setPC, getReg_setMem, hs20_reg r hr]
    have hs21_mem_ne : ∀ a : Word, a ≠ 0x2000#64 → s21.getMem a = s.getMem a := fun a hne => by
      simp only [s21, MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne, hs20_mem]
    have hs21_a0 : s21.getReg rA0 = BitVec.ofNat 64 0x2000 := by rw [hs21_reg rA0 (by decide), ha0]
    have hs21_a1 : s21.getReg rA1 = BitVec.ofNat 64 64 := by rw [hs21_reg rA1 (by decide), ha1]
    have hs21_a2 : s21.getReg rA2 = BitVec.ofNat 64 0x2040 := by rw [hs21_reg rA2 (by decide), ha2]
    have hs21_val : hashArgumentsValid s21 = true :=
      hashArgumentsValid_of_nat s21 0x2000 64 0x2040 hs21_a0 hs21_a1 hs21_a2 (by decide) (by decide) (by decide)
        hbd.2.1 (by decide) hbd.2.2.1
    have hs21_in : hashInput s21 = qMsgDigest ctr r mHash := by
      have hm0 : s21.getMem 0x2000#64 = hdr0 4 0 0 ctr := by
        simp only [s21, MachineState.getMem_setPC, MachineState.getMem_setMem_eq, hs20_t1]
      rw [hashInput_qbuf1 s21 hs21_a0 hs21_a1]
      unfold qMsgDigest
      rw [hm0, hs21_mem_ne _ (by decide), hs21_mem_ne _ (by decide), hs21_mem_ne _ (by decide),
          hs21_mem_ne _ (by decide), hs21_mem_ne _ (by decide), hs21_mem_ne _ (by decide),
          hs21_mem_ne _ (by decide), hm1, hm2, hm3, hm4, hm5, hm6, hm7]; rfl
    refine RunsP.hash_at codeAt_sign_p2 (k := 21) rfl hs21_pc (by decide)
      (by rw [hs21_reg rT0 (by decide), ht0]) hs21_val hs21_in fun dig => ?_
    set s22 := writeHash s21 dig
    have hs22_pc : s22.pc = BitVec.ofNat 64 (0x10d0 + 4 * 22) := by
      rw [pc_writeHash, hs21_pc, bv64_add_4_mul 0x10d0 21 (by decide)]
    have hs22_reg : ∀ r, r ≠ rT1 → s22.getReg r = s.getReg r := fun r hr => by
      rw [writeHash_getReg, hs21_reg r hr]
    have hs22_h0 : s22.getMem 0x2040#64 = wordOf256 dig 0 := writeHash_getMem_0 s21 dig 0x2040 hs21_a2 hbd.2.2.1
    have hs22_h1 : s22.getMem 0x2048#64 = wordOf256 dig 1 := writeHash_getMem_1 s21 dig 0x2040 hs21_a2 hbd.2.2.1
    have hs22_h2 : s22.getMem 0x2050#64 = wordOf256 dig 2 := writeHash_getMem_2 s21 dig 0x2040 hs21_a2 hbd.2.2.1
    have hs22_h3 : s22.getMem 0x2058#64 = wordOf256 dig 3 := writeHash_getMem_3 s21 dig 0x2040 hs21_a2 hbd.2.2.1
    have hs22_out : MemAgree OutsideScratch s s22 := by
      intro a ha
      have hwh := MemAgree.writeHash (P := OutsideScratch) (ans := dig) hs21_a2 hbd.2.2.1
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
        (fun h => by unfold OutsideScratch Outside QBUF1_BASE at h; omega)
      rw [hwh a ha]
      exact hs21_mem_ne a (fun he => by
        have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at this
        unfold OutsideScratch Outside QBUF1_BASE at ha; omega)
    -- [22..24] LD t1, gp, 64; SLLI t2, t1, 47; BEQ t2, x0, +16
    rw [show (k * SIGN_POW_ITER_STEPS + 4) + 5 = (((k * SIGN_POW_ITER_STEPS + 4 + 2) + 1) + 1) + 1 by omega,
        show (k * SIGN_POW_ITER_CYCS + 4) + 5 = (((k * SIGN_POW_ITER_CYCS + 4 + 2) + 1) + 1) + 1 by omega]
    refine RunsP.step_ld codeAt_sign_p2 (k := 22) (addr := 0x2040) rfl hs22_pc (by decide)
      (by rw [hs22_reg rGp (by decide), hgp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd.2.2.2 ?_
    set s23 := (s22.setReg rT1 (s22.getMem 0x2040#64)).setPC (s22.pc + 4)
    have hs23_pc : s23.pc = BitVec.ofNat 64 (0x10d0 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x10d0 22 (by decide)]
    refine RunsP.step_alu codeAt_sign_p2 (k := 23) rfl hs23_pc (by decide) trivial (by decide) rfl ?_
    set s24 := execInstrBr s23 (.SLLI rT2 rT1 47#6)
    have hs24_pc : s24.pc = BitVec.ofNat 64 (0x10d0 + 4 * 24) := by simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul 0x10d0 23 (by decide)]
    have hs24_t2 : s24.getReg rT2 = (wordOf256 dig 0 <<< 47) := by
      simp only [s24, s23, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hs22_h0, show (47#6 : BitVec 6).toNat = 47 by decide]
    have hs24_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → s24.getReg r = s.getReg r := fun r h1 h2 => by
      simp only [s24, s23, execInstrBr, MachineState.getReg_setPC, reg_ne_get h2.symm, reg_ne_get h1.symm, hs22_reg r h1]
    have hs24_mem : ∀ a, s24.getMem a = s22.getMem a := fun a => by
      simp only [s24, s23, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine RunsP.step_alu codeAt_sign_p2 (k := 24) rfl hs24_pc (by decide)
      (supported_of_codeAt codeAt_sign_p2 (k := 24) rfl) (by decide) rfl ?_
    set s25 := execInstrBr s24 (.BEQ rT2 rZero (imm13 16))
    by_cases hpow : powOk dig = true
    · -- Found! Jump to `0x10d0 + 4 * 28`!
      simp only [hpow, ↓reduceIte]
      have hsh0 : (wordOf256 dig 0 <<< 47) = 0#64 := (powOk_iff_shl47 dig).mp hpow
      have hs25_pc : s25.pc = BitVec.ofNat 64 (0x10d0 + 4 * 28) := by
        simp only [s25, execInstrBr, hs24_t2, hsh0, getReg_x0, beq_self_eq_true, ↓reduceIte, pc_setPC, hs24_pc]
        rw [bv64_add_sext13 (0x10d0 + 4 * 24) 16 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs25_reg : ∀ r, s25.getReg r = s24.getReg r := fun r => by
        simp only [s25, execInstrBr, hs24_t2, hsh0, getReg_x0, beq_self_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs25_mem : ∀ a, s25.getMem a = s22.getMem a := fun a => by
        simp only [s25, execInstrBr, hs24_t2, hsh0, getReg_x0, beq_self_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs24_mem]
      refine (RunsP.ret (img := signImage) (s := s25) (a := some (BitVec.ofNat 32 ctr, dig)) ?_).conseq
        (fun _ _ h => h) (by omega) (by omega)
      refine ⟨hs25_pc,
        by rw [hs25_reg, hs24_reg rGp (by decide) (by decide), hgp],
        by rw [hs25_reg, hs24_reg rS9 (by decide) (by decide), hs9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr32],
        by rw [hs25_mem, hs22_h0], by rw [hs25_mem, hs22_h1], by rw [hs25_mem, hs22_h2], by rw [hs25_mem, hs22_h3],
        fun r h1 h2 _ => by rw [hs25_reg, hs24_reg r h1 h2],
        fun a ha => (hs25_mem a).trans (hs22_out a ha)⟩
    · -- Miss! `[25] ADDI s9, s9, 1; [26] BNE s9, s10, -32`
      simp only [hpow, ↓reduceIte]
      have hshne : (wordOf256 dig 0 <<< 47) ≠ 0#64 := fun he => hpow ((powOk_iff_shl47 dig).mpr he)
      have hbeq : ((wordOf256 dig 0 <<< 47) == 0#64) = false := beq_false_of_ne hshne
      have hs25_pc : s25.pc = BitVec.ofNat 64 (0x10d0 + 4 * 25) := by
        simp only [s25, execInstrBr, hs24_t2, getReg_x0, hbeq, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs24_pc, bv64_add_4_mul 0x10d0 24 (by decide)]
      have hs25_reg : ∀ r, s25.getReg r = s24.getReg r := fun r => by
        simp only [s25, execInstrBr, hs24_t2, getReg_x0, hbeq, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs25_mem : ∀ a, s25.getMem a = s22.getMem a := fun a => by
        simp only [s25, execInstrBr, hs24_t2, getReg_x0, hbeq, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs24_mem]
      rw [show k * SIGN_POW_ITER_STEPS + 4 + 2 = ((k * SIGN_POW_ITER_STEPS + 4) + 1) + 1 by omega,
          show k * SIGN_POW_ITER_CYCS + 4 + 2 = ((k * SIGN_POW_ITER_CYCS + 4) + 1) + 1 by omega]
      refine RunsP.step_alu codeAt_sign_p2 (k := 25) rfl hs25_pc (by decide) trivial (by decide) rfl ?_
      set s26 := execInstrBr s25 (.ADDI rS9 rS9 (imm12 1))
      have hs26_pc : s26.pc = BitVec.ofNat 64 (0x10d0 + 4 * 26) := by simp only [s26, execInstrBr, hs25_pc, pc_setPC, bv64_add_4_mul 0x10d0 25 (by decide)]
      have hs26_s9 : s26.getReg rS9 = BitVec.ofNat 64 (ctr + 1) := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS9 ≠ .x0 by decide),
          hs25_reg, hs24_reg rS9 (by decide) (by decide), hs9, sext12_nat 1 (by decide),
          bv64_add_ofNat ctr 1 (by dsimp [POW_MAX_CTR] at hctr_lt; omega)]
      have hs26_s10 : s26.getReg rS10 = BitVec.ofNat 64 POW_MAX_CTR := by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS9 ≠ rS10 by decide),
          hs25_reg, hs24_reg rS10 (by decide) (by decide), hs10]
      have hs26_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rS9 → s26.getReg r = s.getReg r := fun r h1 h2 h3 => by
        simp only [s26, execInstrBr, MachineState.getReg_setPC, reg_ne_get h3.symm, hs25_reg, hs24_reg r h1 h2]
      have hs26_mem : ∀ a, s26.getMem a = s22.getMem a := fun a => by
        simp only [s26, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs25_mem]
      refine RunsP.step_alu codeAt_sign_p2 (k := 26) rfl hs26_pc (by decide)
        (supported_of_codeAt codeAt_sign_p2 (k := 26) rfl) (by decide) rfl ?_
      set s27 := execInstrBr s26 (.BNE rS9 rS10 (imm13 (-32)))
      cases k with
      | zero =>
        have hmax : ctr + 1 = POW_MAX_CTR := by omega
        have hbne : (BitVec.ofNat 64 (ctr + 1) != BitVec.ofNat 64 POW_MAX_CTR) = false := by rw [hmax]; decide
        have hs27_pc : s27.pc = BitVec.ofNat 64 (0x10d0 + 4 * 27) := by
          simp only [s27, execInstrBr, hs26_s9, hs26_s10, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs26_pc, bv64_add_4_mul 0x10d0 26 (by decide)]
        simp only [grindPowLoop, Nat.zero_mul, Nat.zero_add]
        rw [show (4 : Nat) = 3 + 1 by omega]
        refine RunsP.step_alu codeAt_sign_p2 (k := 27) rfl hs27_pc (by decide)
          (supported_of_codeAt codeAt_sign_p2 (k := 27) rfl) (by decide) rfl ?_
        set sfail := execInstrBr s27 (.JAL rZero (imm21 888))
        have hsfail_pc : sfail.pc = BitVec.ofNat 64 (0x1424 + 4 * 36) := by
          simp only [sfail, execInstrBr, pc_setPC, hs27_pc]
          rw [bv64_add_sext21 (0x10d0 + 4 * 27) 888 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        exact ((sign_fail_runs hsfail_pc).conseq_post fun res _ h => by rcases h with ⟨rfl, h⟩; exact h).conseq (fun _ _ h => h) (by omega) (by omega)
      | succ k' =>
        have hbne : (BitVec.ofNat 64 (ctr + 1) != BitVec.ofNat 64 POW_MAX_CTR) = true := by
          rw [bv64_bne_iff (ctr + 1) POW_MAX_CTR (by dsimp [POW_MAX_CTR] at hsum; omega) (by decide)]
          simp; omega
        have hs27_pc : s27.pc = BitVec.ofNat 64 (0x10d0 + 4 * 18) := by
          simp only [s27, execInstrBr, hs26_s9, hs26_s10, hbne, ↓reduceIte, pc_setPC, hs26_pc]
          rw [bv64_add_sext13 (0x10d0 + 4 * 26) (-32) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs27_reg : ∀ r, s27.getReg r = s26.getReg r := fun r => by
          simp only [s27, execInstrBr, hs26_s9, hs26_s10, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs27_mem : ∀ a, s27.getMem a = s22.getMem a := fun a => by
          simp only [s27, execInstrBr, hs26_s9, hs26_s10, hbne, ↓reduceIte, MachineState.getMem_setPC, hs26_mem]
        have hq_pres : ∀ m : Nat, 0x2008 ≤ m → m < 0x2040 → s27.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := by
          intro m h1 h2
          rw [hs27_mem]
          have hwh := MemAgree.writeHash (P := fun a => a < 0x2040) (ans := dig) hs21_a2 hbd.2.2.1
            (by omega) (by omega) (by omega) (by omega)
          rw [hwh _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
          exact hs21_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by decide))
        have hrec := ih (ctr + 1) (Nat.succ_pos k') (by omega) s27 hs27_pc
          (by rw [hs27_reg, hs26_reg rGp (by decide) (by decide) (by decide), hgp])
          (by rw [hs27_reg, hs26_reg rT0 (by decide) (by decide) (by decide), ht0])
          (by rw [hs27_reg, hs26_reg rA0 (by decide) (by decide) (by decide), ha0])
          (by rw [hs27_reg, hs26_reg rA1 (by decide) (by decide) (by decide), ha1])
          (by rw [hs27_reg, hs26_reg rA2 (by decide) (by decide) (by decide), ha2])
          (by rw [hs27_reg, hs26_s9])
          (by rw [hs27_reg, hs26_s10])
          (by rw [hq_pres 0x2008 (by decide) (by decide), hm1])
          (by rw [hq_pres 0x2010 (by decide) (by decide), hm2])
          (by rw [hq_pres 0x2018 (by decide) (by decide), hm3])
          (by rw [hq_pres 0x2020 (by decide) (by decide), hm4])
          (by rw [hq_pres 0x2028 (by decide) (by decide), hm5])
          (by rw [hq_pres 0x2030 (by decide) (by decide), hm6])
          (by rw [hq_pres 0x2038 (by decide) (by decide), hm7])
        refine hrec.conseq_post fun res s' hs' => ?_
        cases res with
        | none => exact hs'
        | some p =>
          rcases hs' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, fun a ha => (h9 a ha).trans ((hs27_mem a).trans (hs22_out a ha))⟩
          intro r hr1 hr2 hr3; rw [h8 r hr1 hr2 hr3, hs27_reg, hs26_reg r hr1 hr2 hr3]

/-! ### 6. `sign_fors_pair_loop` (`signPhase3b[0..57]`, base `0x11c8`) -/

def SIGN_FORS_PAIR_STEPS : Nat := 16 + 6 + 12 + 9 + 6 + 13 + 6 + 8
def SIGN_FORS_PAIR_CYCS  : Nat := 16 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 12 + 9 +
  (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8

set_option maxHeartbeats 1200000 in
private theorem sign_fors_pair_tail
    (tree0 leaf0 t p : Nat) (sk0 sk1 : Node)
    (hl0 : leaf0 < 512) (ht : t < FORS_TREES) (hp4096 : p < 4096) (s28 : MachineState)
    (hs28_pc : s28.pc = BitVec.ofNat 64 (0x11c8 + 4 * 28))
    (hs28_gp : s28.getReg rGp = BitVec.ofNat 64 GP_BASE)
    (hs28_s7 : s28.getReg rS7 = BitVec.ofNat 64 p)
    (hs28_s8 : s28.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p))
    (hs28_s9 : s28.getReg rS9 = (BitVec.ofNat 64 (t * 512 + leaf0) <<< 16))
    (hs28_t2 : s28.getReg rT2 = nodeLo sk0) (hs28_t3 : s28.getReg rT3 = nodeHi sk0)
    (hs28_t4 : s28.getReg rT4 = nodeLo sk1) (hs28_t5 : s28.getReg rT5 = nodeHi sk1)
    (hs28_q1 : s28.getMem 0x2008#64 = BitVec.ofNat 64 tree0)
    (hs28_q6 : s28.getMem 0x2030#64 = 0#64) (hs28_q7 : s28.getMem 0x2038#64 = 0#64) :
    RunsP signImage s28
      (queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
        queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
          pure (hashLoNode ans0, hashLoNode ans1))
      (fun res s58 =>
        s58.pc = BitVec.ofNat 64 (if p + 1 = 4096 then 0x12b0 else 0x11c8) ∧
        s58.getReg rS7 = BitVec.ofNat 64 (p + 1) ∧
        s58.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * (p + 1)) ∧
        (∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT6 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 → r ≠ rS7 → r ≠ rS8 →
          s58.getReg r = s28.getReg r) ∧
        s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p)) = nodeLo res.1 ∧
        s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8)) = nodeHi res.1 ∧
        s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16)) = nodeLo res.2 ∧
        s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24)) = nodeHi res.2 ∧
        MemAgree (fun a => OutsideScratch a ∧ Outside (MERKLE_BUF_BASE + 32 * p) (MERKLE_BUF_BASE + 32 * p + 32) a) s28 s58)
      (9 + 6 + 13 + 6 + 8)
      (9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8) := by
  have hbd : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2010 + 8 ≤ MEMORY_BYTES ∧
      0x2018 + 8 ≤ MEMORY_BYTES ∧ 0x2020 + 8 ≤ MEMORY_BYTES ∧
      0x2028 + 8 ≤ MEMORY_BYTES ∧ 0x2040 + 8 ≤ MEMORY_BYTES ∧
      0x2048 + 8 ≤ MEMORY_BYTES ∧
      MERKLE_BUF_BASE + 32 * p + 8 ≤ MEMORY_BYTES ∧
      MERKLE_BUF_BASE + 32 * p + 8 + 8 ≤ MEMORY_BYTES ∧
      MERKLE_BUF_BASE + 32 * p + 16 + 8 ≤ MEMORY_BYTES ∧
      MERKLE_BUF_BASE + 32 * p + 24 + 8 ≤ MEMORY_BYTES := by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega
  set rem2S := 13 + 6 + 8
  set rem2C := 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8
  rw [show 9 + 6 + 13 + 6 + 8 = ((((((((((6 + rem2S) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by decide,
      show 9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 =
        (((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + rem2C) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by dsimp [rem2C]; omega]
  refine RunsP.step_alu codeAt_sign_p3b (k := 28) rfl hs28_pc (by decide) trivial (by decide) rfl ?_
  set s29 := execInstrBr s28 (.SLLI rT6 rS7 33#6)
  have hs29_pc : s29.pc = BitVec.ofNat 64 (0x11c8 + 4 * 29) := by simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul 0x11c8 28 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 29) rfl hs29_pc (by decide) trivial (by decide) rfl ?_
  set s30 := execInstrBr s29 (.OR rT1 rS9 rT6)
  have hs30_pc : s30.pc = BitVec.ofNat 64 (0x11c8 + 4 * 30) := by simp only [s30, execInstrBr, hs29_pc, pc_setPC, bv64_add_4_mul 0x11c8 29 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 30) rfl hs30_pc (by decide) trivial (by decide) rfl ?_
  set s31 := execInstrBr s30 (.ORI rT1 rT1 (imm12 6))
  have hs31_pc : s31.pc = BitVec.ofNat 64 (0x11c8 + 4 * 31) := by simp only [s31, execInstrBr, hs30_pc, pc_setPC, bv64_add_4_mul 0x11c8 30 (by decide)]
  have hs31_t1 : s31.getReg rT1 = hdr0 6 0 (t * 512 + leaf0) (2 * p) := by
    simp only [s31, s30, s29, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      reg_eq_get (show rT6 ≠ .x0 by decide), reg_ne_get (show rT6 ≠ rS9 by decide),
      hs28_s9, hs28_s7, show (33#6 : BitVec 6).toNat = 33 by decide, sext12_nat 6 (by decide)]
    exact hdr0_forsLeaf_even_eq leaf0 t p hl0 ht hp4096
  have hs31_reg : ∀ r, r ≠ rT1 → r ≠ rT6 → s31.getReg r = s28.getReg r := fun r h1 h2 => by
    simp only [s31, s30, s29, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm]
  have hs31_mem : ∀ a, s31.getMem a = s28.getMem a := fun a => by
    simp only [s31, s30, s29, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs31_gp : s31.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs31_reg rGp (by decide) (by decide), hs28_gp]
  refine RunsP.step_sd codeAt_sign_p3b (k := 31) (addr := 0x2000) rfl hs31_pc (by decide)
    (by rw [hs31_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
  set s32 := (s31.setMem 0x2000#64 (s31.getReg rT1)).setPC (s31.pc + 4)
  have hs32_pc : s32.pc = BitVec.ofNat 64 (0x11c8 + 4 * 32) := by simp only [s32, hs31_pc, pc_setPC, bv64_add_4_mul 0x11c8 31 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 32) (addr := 0x2010) rfl hs32_pc (by decide)
    (by simp only [s32, MachineState.getReg_setPC, getReg_setMem, hs31_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.1 ?_
  set s33 := (s32.setMem 0x2010#64 (s32.getReg rT2)).setPC (s32.pc + 4)
  have hs33_pc : s33.pc = BitVec.ofNat 64 (0x11c8 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x11c8 32 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 33) (addr := 0x2018) rfl hs33_pc (by decide)
    (by simp only [s33, s32, MachineState.getReg_setPC, getReg_setMem, hs31_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s34 := (s33.setMem 0x2018#64 (s33.getReg rT3)).setPC (s33.pc + 4)
  have hs34_pc : s34.pc = BitVec.ofNat 64 (0x11c8 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x11c8 33 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 34) (addr := 0x2020) rfl hs34_pc (by decide)
    (by simp only [s34, s33, s32, MachineState.getReg_setPC, getReg_setMem, hs31_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)]) (by decide) hbd.2.2.2.1 ?_
  set s35 := (s34.setMem 0x2020#64 (s34.getReg rZero)).setPC (s34.pc + 4)
  have hs35_pc : s35.pc = BitVec.ofNat 64 (0x11c8 + 4 * 35) := by simp only [s35, hs34_pc, pc_setPC, bv64_add_4_mul 0x11c8 34 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 35) (addr := 0x2028) rfl hs35_pc (by decide)
    (by simp only [s35, s34, s33, s32, MachineState.getReg_setPC, getReg_setMem, hs31_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
  set s36 := (s35.setMem 0x2028#64 (s35.getReg rZero)).setPC (s35.pc + 4)
  have hs36_pc : s36.pc = BitVec.ofNat 64 (0x11c8 + 4 * 36) := by simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul 0x11c8 35 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 36) rfl hs36_pc (by decide)
    (supported_of_codeAt codeAt_sign_p3b (k := 36) rfl) (by decide) rfl ?_
  set s37_call := execInstrBr s36 (.JAL rRa (imm21 616))
  have hs37c_pc : s37_call.pc = BitVec.ofNat 64 0x14c0 := by
    simp only [s37_call, execInstrBr, pc_setPC, hs36_pc]
    rw [bv64_add_sext21 (0x11c8 + 4 * 36) 616 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs37c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rT6 → s37_call.getReg r = s28.getReg r := fun r h1 h2 h3 => by
    simp only [s37_call, s36, s35, s34, s33, s32, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h1.symm, hs31_reg r h2 h3]
  have hs37c_mem_ne : ∀ a, a ≠ 0x2000#64 → a ≠ 0x2010#64 → a ≠ 0x2018#64 → a ≠ 0x2020#64 → a ≠ 0x2028#64 →
      s37_call.getMem a = s28.getMem a := fun a h1 h2 h3 h4 h5 => by
    simp only [s37_call, s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne h5, MachineState.getMem_setMem_ne h4, MachineState.getMem_setMem_ne h3,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, hs31_mem]
  have hs37c_q : qbuf1Query s37_call = qForsLeaf tree0 leaf0 t (2 * p) sk0 := by
    unfold qbuf1Query qForsLeaf
    have hw0 : s37_call.getMem 0x2000#64 = hdr0 6 0 (t * 512 + leaf0) (2 * p) := by
      simp only [s37_call, s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64), MachineState.getMem_setMem_eq, hs31_t1]
    have hw2 : s37_call.getMem 0x2010#64 = nodeLo sk0 := by
      simp only [s37_call, s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, getReg_setMem, hs31_reg rT2 (by decide) (by decide), hs28_t2]
    have hw3 : s37_call.getMem 0x2018#64 = nodeHi sk0 := by
      simp only [s37_call, s36, s35, s34, s33, s32, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, getReg_setMem, hs31_reg rT3 (by decide) (by decide), hs28_t3]
    have hw4 : s37_call.getMem 0x2020#64 = 0#64 := by
      simp only [s37_call, s36, s35, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64), MachineState.getMem_setMem_eq, getReg_x0]
    have hw5 : s37_call.getMem 0x2028#64 = 0#64 := by
      simp only [s37_call, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, getReg_x0]
    rw [hw0, hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q1,
        hw2, hw3, hw4, hw5,
        hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q6,
        hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q7]; rfl
  refine RunsP.bind (subHash1_runs (retPC := 0x11c8 + 4 * 37) codeAt_sign_hash1 (by decide) hs37c_pc
    (by rw [hs37c_reg rGp (by decide) (by decide) (by decide), hs28_gp])
    (by simp only [s37_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs36_pc, bv64_add_4_mul 0x11c8 36 (by decide)])
    (by decide) (by decide) hs37c_q) ?_
  intro ans0 s37 hs37
  rcases hs37 with ⟨hs37_pc, hs37_h0, hs37_h1, _, _, hs37_reg, hs37_agree⟩
  have hs37_reg_s28 : ∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT6 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
      s37.getReg r = s28.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
    rw [hs37_reg r h2 h5 h6 h7, hs37c_reg r h1 h3 h4]
  have hs37_gp : s37.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs37_reg_s28 rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_gp]
  have hs37_s8 : s37.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) := by
    rw [hs37_reg_s28 rS8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_s8]
  have hs37_out28 : MemAgree OutsideScratch s28 s37 := fun a ha => by
    rw [hs37_agree a (by unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega)]
    have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      unfold OutsideScratch Outside QBUF1_BASE at ha; omega
    exact hs37c_mem_ne a (hne 0x2000 (by decide) (by decide)) (hne 0x2010 (by decide) (by decide))
      (hne 0x2018 (by decide) (by decide)) (hne 0x2020 (by decide) (by decide)) (hne 0x2028 (by decide) (by decide))
  have hs37_q_pres : ∀ m : Nat, (m = 0x2008 ∨ m = 0x2020 ∨ m = 0x2028 ∨ m = 0x2030 ∨ m = 0x2038) →
      s37.getMem (BitVec.ofNat 64 m) = s37_call.getMem (BitVec.ofNat 64 m) := fun m hm =>
    hs37_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)]
                     dsimp [Outside]; rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega)
  rw [show rem2S = ((((((((((((((6 + 8) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by decide,
      show rem2C = (((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + 8) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by dsimp [rem2C]; omega]
  refine RunsP.step_ld codeAt_sign_p3b (k := 37) (addr := 0x2040) rfl hs37_pc (by decide)
    (by rw [hs37_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s38 := (s37.setReg rT1 (s37.getMem 0x2040#64)).setPC (s37.pc + 4)
  have hs38_pc : s38.pc = BitVec.ofNat 64 (0x11c8 + 4 * 38) := by simp only [s38, hs37_pc, pc_setPC, bv64_add_4_mul 0x11c8 37 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 38) (addr := MERKLE_BUF_BASE + 32 * p) rfl hs38_pc (by decide)
    (by simp only [s38, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS8 by decide), hs37_s8,
          sext12_nat 0 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 32 * p) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
    (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.2.2.2.2.2.1 ?_
  set s39 := (s38.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p)) (s38.getReg rT1)).setPC (s38.pc + 4)
  have hs39_pc : s39.pc = BitVec.ofNat 64 (0x11c8 + 4 * 39) := by simp only [s39, hs38_pc, pc_setPC, bv64_add_4_mul 0x11c8 38 (by decide)]
  refine RunsP.step_ld codeAt_sign_p3b (k := 39) (addr := 0x2048) rfl hs39_pc (by decide)
    (by simp only [s39, s38, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs37_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s40 := (s39.setReg rT1 (s39.getMem 0x2048#64)).setPC (s39.pc + 4)
  have hs40_pc : s40.pc = BitVec.ofNat 64 (0x11c8 + 4 * 40) := by simp only [s40, hs39_pc, pc_setPC, bv64_add_4_mul 0x11c8 39 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 40) (addr := MERKLE_BUF_BASE + 32 * p + 8) rfl hs40_pc (by decide)
    (by simp only [s40, s39, s38, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rS8 by decide),
          hs37_s8, sext12_nat 8 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 32 * p) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
    (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.2.2.2.2.2.2.1 ?_
  set s41 := (s40.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8)) (s40.getReg rT1)).setPC (s40.pc + 4)
  have hs41_pc : s41.pc = BitVec.ofNat 64 (0x11c8 + 4 * 41) := by simp only [s41, hs40_pc, pc_setPC, bv64_add_4_mul 0x11c8 40 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 41) rfl hs41_pc (by decide) trivial (by decide) rfl ?_
  set s42 := execInstrBr s41 (.SLLI rT6 rS7 1#6)
  have hs42_pc : s42.pc = BitVec.ofNat 64 (0x11c8 + 4 * 42) := by simp only [s42, execInstrBr, hs41_pc, pc_setPC, bv64_add_4_mul 0x11c8 41 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 42) rfl hs42_pc (by decide) trivial (by decide) rfl ?_
  set s43 := execInstrBr s42 (.ADDI rT6 rT6 (imm12 1))
  have hs43_pc : s43.pc = BitVec.ofNat 64 (0x11c8 + 4 * 43) := by simp only [s43, execInstrBr, hs42_pc, pc_setPC, bv64_add_4_mul 0x11c8 42 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 43) rfl hs43_pc (by decide) trivial (by decide) rfl ?_
  set s44 := execInstrBr s43 (.SLLI rT6 rT6 32#6)
  have hs44_pc : s44.pc = BitVec.ofNat 64 (0x11c8 + 4 * 44) := by simp only [s44, execInstrBr, hs43_pc, pc_setPC, bv64_add_4_mul 0x11c8 43 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 44) rfl hs44_pc (by decide) trivial (by decide) rfl ?_
  set s45 := execInstrBr s44 (.OR rT1 rS9 rT6)
  have hs45_pc : s45.pc = BitVec.ofNat 64 (0x11c8 + 4 * 45) := by simp only [s45, execInstrBr, hs44_pc, pc_setPC, bv64_add_4_mul 0x11c8 44 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 45) rfl hs45_pc (by decide) trivial (by decide) rfl ?_
  set s46 := execInstrBr s45 (.ORI rT1 rT1 (imm12 6))
  have hs46_pc : s46.pc = BitVec.ofNat 64 (0x11c8 + 4 * 46) := by simp only [s46, execInstrBr, hs45_pc, pc_setPC, bv64_add_4_mul 0x11c8 45 (by decide)]
  have hs46_t1 : s46.getReg rT1 = hdr0 6 0 (t * 512 + leaf0) (2 * p + 1) := by
    simp only [s46, s45, s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_eq_get (show rT1 ≠ .x0 by decide), reg_eq_get (show rT6 ≠ .x0 by decide),
      reg_ne_get (show rT6 ≠ rS9 by decide), reg_ne_get (show rT1 ≠ rS9 by decide),
      reg_ne_get (show rT1 ≠ rS7 by decide),
      hs37_reg_s28 rS9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_s9,
      hs37_reg_s28 rS7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_s7,
      show (1#6 : BitVec 6).toNat = 1 by decide, show (32#6 : BitVec 6).toNat = 32 by decide,
      bv64_shl_ofNat p 1 (by omega), show p * 2 ^ 1 = 2 * p by omega,
      sext12_nat 1 (by decide), bv64_add_ofNat (2 * p) 1 (by omega), sext12_nat 6 (by decide)]
    exact hdr0_forsLeaf_odd_eq leaf0 t p hl0 ht hp4096
  have hs46_reg : ∀ r, r ≠ rT1 → r ≠ rT6 → s46.getReg r = s37.getReg r := fun r h1 h2 => by
    simp only [s46, s45, s44, s43, s42, s41, s40, s39, s38, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h1.symm, reg_ne_get h2.symm]
  have hs46_gp : s46.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs46_reg rGp (by decide) (by decide), hs37_gp]
  refine RunsP.step_sd codeAt_sign_p3b (k := 46) (addr := 0x2000) rfl hs46_pc (by decide)
    (by rw [hs46_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
  set s47 := (s46.setMem 0x2000#64 (s46.getReg rT1)).setPC (s46.pc + 4)
  have hs47_pc : s47.pc = BitVec.ofNat 64 (0x11c8 + 4 * 47) := by simp only [s47, hs46_pc, pc_setPC, bv64_add_4_mul 0x11c8 46 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 47) (addr := 0x2010) rfl hs47_pc (by decide)
    (by simp only [s47, MachineState.getReg_setPC, getReg_setMem, hs46_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.1 ?_
  set s48 := (s47.setMem 0x2010#64 (s47.getReg rT4)).setPC (s47.pc + 4)
  have hs48_pc : s48.pc = BitVec.ofNat 64 (0x11c8 + 4 * 48) := by simp only [s48, hs47_pc, pc_setPC, bv64_add_4_mul 0x11c8 47 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 48) (addr := 0x2018) rfl hs48_pc (by decide)
    (by simp only [s48, s47, MachineState.getReg_setPC, getReg_setMem, hs46_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.1 ?_
  set s49 := (s48.setMem 0x2018#64 (s48.getReg rT5)).setPC (s48.pc + 4)
  have hs49_pc : s49.pc = BitVec.ofNat 64 (0x11c8 + 4 * 49) := by simp only [s49, hs48_pc, pc_setPC, bv64_add_4_mul 0x11c8 48 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 49) rfl hs49_pc (by decide)
    (supported_of_codeAt codeAt_sign_p3b (k := 49) rfl) (by decide) rfl ?_
  set s50_call := execInstrBr s49 (.JAL rRa (imm21 564))
  have hs50c_pc : s50_call.pc = BitVec.ofNat 64 0x14c0 := by
    simp only [s50_call, execInstrBr, pc_setPC, hs49_pc]
    rw [bv64_add_sext21 (0x11c8 + 4 * 49) 564 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
  have hs50c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rT6 → s50_call.getReg r = s37.getReg r := fun r h1 h2 h3 => by
    simp only [s50_call, s49, s48, s47, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h1.symm, hs46_reg r h2 h3]
  have hs50c_mem_ne : ∀ a, a ≠ 0x2000#64 → a ≠ 0x2010#64 → a ≠ 0x2018#64 →
      a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) →
      a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) →
      s50_call.getMem a = s37.getMem a := fun a h1 h2 h3 h4 h5 => by
    simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1,
      MachineState.getMem_setMem_ne h5, MachineState.getMem_setMem_ne h4]
  have hs50c_q : qbuf1Query s50_call = qForsLeaf tree0 leaf0 t (2 * p + 1) sk1 := by
    unfold qbuf1Query qForsLeaf
    have hne_mb : ∀ m : Nat, m < 0x2040 → BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) ∧
        BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) := fun m hm =>
      ⟨bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega),
       bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)⟩
    have hw0 : s50_call.getMem 0x2000#64 = hdr0 6 0 (t * 512 + leaf0) (2 * p + 1) := by
      simp only [s50_call, s49, s48, s47, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64), MachineState.getMem_setMem_eq, hs46_t1]
    have hw2 : s50_call.getMem 0x2010#64 = nodeLo sk1 := by
      simp only [s50_call, s49, s48, s47, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64), MachineState.getMem_setMem_eq,
        MachineState.getReg_setPC, getReg_setMem, hs46_reg rT4 (by decide) (by decide),
        hs37_reg_s28 rT4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_t4]
    have hw3 : s50_call.getMem 0x2018#64 = nodeHi sk1 := by
      simp only [s50_call, s49, s48, s47, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs46_reg rT5 (by decide) (by decide),
        hs37_reg_s28 rT5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_t5]
    have hw4 : s50_call.getMem 0x2020#64 = 0#64 := by
      rw [hs50c_mem_ne _ (by decide) (by decide) (by decide) (hne_mb 0x2020 (by decide)).1 (hne_mb 0x2020 (by decide)).2,
          hs37_q_pres 0x2020 (by decide)]
      simp only [s37_call, s36, s35, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64), MachineState.getMem_setMem_eq, getReg_x0]
    have hw5 : s50_call.getMem 0x2028#64 = 0#64 := by
      rw [hs50c_mem_ne _ (by decide) (by decide) (by decide) (hne_mb 0x2028 (by decide)).1 (hne_mb 0x2028 (by decide)).2,
          hs37_q_pres 0x2028 (by decide)]
      simp only [s37_call, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, getReg_x0]
    rw [hw0,
        hs50c_mem_ne _ (by decide) (by decide) (by decide) (hne_mb 0x2008 (by decide)).1 (hne_mb 0x2008 (by decide)).2,
        hs37_q_pres 0x2008 (by decide), hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q1,
        hw2, hw3, hw4, hw5,
        hs50c_mem_ne _ (by decide) (by decide) (by decide) (hne_mb 0x2030 (by decide)).1 (hne_mb 0x2030 (by decide)).2,
        hs37_q_pres 0x2030 (by decide), hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q6,
        hs50c_mem_ne _ (by decide) (by decide) (by decide) (hne_mb 0x2038 (by decide)).1 (hne_mb 0x2038 (by decide)).2,
        hs37_q_pres 0x2038 (by decide), hs37c_mem_ne _ (by decide) (by decide) (by decide) (by decide) (by decide), hs28_q7]; rfl
  refine RunsP.bind (subHash1_runs (retPC := 0x11c8 + 4 * 50) codeAt_sign_hash1 (by decide) hs50c_pc
    (by rw [hs50c_reg rGp (by decide) (by decide) (by decide), hs37_gp])
    (by simp only [s50_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
          hs49_pc, bv64_add_4_mul 0x11c8 49 (by decide)])
    (by decide) (by decide) hs50c_q) ?_
  intro ans1 s50 hs50
  rcases hs50 with ⟨hs50_pc, hs50_h0, hs50_h1, _, _, hs50_reg, hs50_agree⟩
  have hs50_reg_s28 : ∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT6 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
      s50.getReg r = s28.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
    rw [hs50_reg r h2 h5 h6 h7, hs50c_reg r h1 h3 h4, hs37_reg_s28 r h1 h2 h3 h4 h5 h6 h7]
  have hs50_gp : s50.getReg rGp = BitVec.ofNat 64 GP_BASE := by
    rw [hs50_reg_s28 rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_gp]
  have hs50_s8 : s50.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) := by
    rw [hs50_reg_s28 rS8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_s8]
  rw [show (8 : Nat) = (((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by decide]
  refine RunsP.step_ld codeAt_sign_p3b (k := 50) (addr := 0x2040) rfl hs50_pc (by decide)
    (by rw [hs50_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
  set s51 := (s50.setReg rT1 (s50.getMem 0x2040#64)).setPC (s50.pc + 4)
  have hs51_pc : s51.pc = BitVec.ofNat 64 (0x11c8 + 4 * 51) := by simp only [s51, hs50_pc, pc_setPC, bv64_add_4_mul 0x11c8 50 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 51) (addr := MERKLE_BUF_BASE + 32 * p + 16) rfl hs51_pc (by decide)
    (by simp only [s51, MachineState.getReg_setPC, reg_ne_get (show rT1 ≠ rS8 by decide), hs50_s8,
          sext12_nat 16 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 32 * p) 16 (by dsimp [MERKLE_BUF_BASE]; omega)])
    (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.2.2.2.2.2.2.2.1 ?_
  set s52 := (s51.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16)) (s51.getReg rT1)).setPC (s51.pc + 4)
  have hs52_pc : s52.pc = BitVec.ofNat 64 (0x11c8 + 4 * 52) := by simp only [s52, hs51_pc, pc_setPC, bv64_add_4_mul 0x11c8 51 (by decide)]
  refine RunsP.step_ld codeAt_sign_p3b (k := 52) (addr := 0x2048) rfl hs52_pc (by decide)
    (by simp only [s52, s51, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
          hs50_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
  set s53 := (s52.setReg rT1 (s52.getMem 0x2048#64)).setPC (s52.pc + 4)
  have hs53_pc : s53.pc = BitVec.ofNat 64 (0x11c8 + 4 * 53) := by simp only [s53, hs52_pc, pc_setPC, bv64_add_4_mul 0x11c8 52 (by decide)]
  refine RunsP.step_sd codeAt_sign_p3b (k := 53) (addr := MERKLE_BUF_BASE + 32 * p + 24) rfl hs53_pc (by decide)
    (by simp only [s53, s52, s51, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rS8 by decide),
          hs50_s8, sext12_nat 24 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 32 * p) 24 (by dsimp [MERKLE_BUF_BASE]; omega)])
    (by dsimp [MERKLE_BUF_BASE]; omega) hbd.2.2.2.2.2.2.2.2.2.2 ?_
  set s54 := (s53.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24)) (s53.getReg rT1)).setPC (s53.pc + 4)
  have hs54_pc : s54.pc = BitVec.ofNat 64 (0x11c8 + 4 * 54) := by simp only [s54, hs53_pc, pc_setPC, bv64_add_4_mul 0x11c8 53 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 54) rfl hs54_pc (by decide) trivial (by decide) rfl ?_
  set s55 := execInstrBr s54 (.ADDI rS8 rS8 (imm12 32))
  have hs55_pc : s55.pc = BitVec.ofNat 64 (0x11c8 + 4 * 55) := by simp only [s55, execInstrBr, hs54_pc, pc_setPC, bv64_add_4_mul 0x11c8 54 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 55) rfl hs55_pc (by decide) trivial (by decide) rfl ?_
  set s56 := execInstrBr s55 (.ADDI rS7 rS7 (imm12 1))
  have hs56_pc : s56.pc = BitVec.ofNat 64 (0x11c8 + 4 * 56) := by simp only [s56, execInstrBr, hs55_pc, pc_setPC, bv64_add_4_mul 0x11c8 55 (by decide)]
  refine RunsP.step_alu codeAt_sign_p3b (k := 56) rfl hs56_pc (by decide) trivial (by decide) rfl ?_
  set s57 := execInstrBr s56 (.LUI rT1 1#20)
  have hs57_pc : s57.pc = BitVec.ofNat 64 (0x11c8 + 4 * 57) := by simp only [s57, execInstrBr, hs56_pc, pc_setPC, bv64_add_4_mul 0x11c8 56 (by decide)]
  have hs57_s7 : s57.getReg rS7 = BitVec.ofNat 64 (p + 1) := by
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rT1 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
      reg_ne_get (show rS8 ≠ rS7 by decide),
      hs50_reg_s28 rS7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs28_s7,
      sext12_nat 1 (by decide), bv64_add_ofNat p 1 (by omega)]
  have hs57_s8 : s57.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * (p + 1)) := by
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get (show rT1 ≠ rS8 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
      reg_eq_get (show rS8 ≠ .x0 by decide), hs50_s8, sext12_nat 32 (by decide),
      bv64_add_ofNat (MERKLE_BUF_BASE + 32 * p) 32 (by dsimp [MERKLE_BUF_BASE]; omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs57_t1 : s57.getReg rT1 = BitVec.ofNat 64 4096 := by
    simp only [s57, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      lui_val 1 (by decide)]
  have hs57_reg : ∀ r, r ≠ rT1 → r ≠ rS7 → r ≠ rS8 → s57.getReg r = s50.getReg r := fun r h1 h2 h3 => by
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
      reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
  have hs57_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16) →
      a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24) → s57.getMem a = s50.getMem a := fun a h1 h2 => by
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
  have hs57_out : MemAgree (fun a => OutsideScratch a ∧ Outside (MERKLE_BUF_BASE + 32 * p) (MERKLE_BUF_BASE + 32 * p + 32) a) s28 s57 := by
    intro a ha
    have hne_mb : ∀ d : Nat, d < 32 → a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + d) := fun d hd he => by
      have h1 := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at h1
      have h2 := ha.2; dsimp [Outside, MERKLE_BUF_BASE] at h1 h2; omega
    have hne_q : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
      have h3 := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3
      have h4 := ha.1; unfold OutsideScratch Outside QBUF1_BASE at h4; omega
    rw [hs57_mem_ne a (hne_mb 16 (by decide)) (hne_mb 24 (by decide)),
        hs50_agree a (by have h4 := ha.1; unfold OutsideScratch Outside QBUF1_BASE at h4; unfold Outside; omega),
        hs50c_mem_ne a (hne_q 0x2000 (by decide) (by decide)) (hne_q 0x2010 (by decide) (by decide))
          (hne_q 0x2018 (by decide) (by decide))
          (by simpa [Nat.add_zero] using hne_mb 0 (by decide)) (hne_mb 8 (by decide)),
        hs37_out28 a ha.1]
  have hs57_m0 : s57.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p)) = nodeLo (hashLoNode ans0) := by
    have hne_0_16 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    have hne_0_24 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    have hne_0_8 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    have hne_0_q : ∀ m : Nat, m < 0x2040 → BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) ≠ BitVec.ofNat 64 m := fun m hm =>
      bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega)
    rw [hs57_mem_ne _ hne_0_16 hne_0_24,
        hs50_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)]; dsimp [Outside, MERKLE_BUF_BASE]; omega)]
    simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne_0_q 0x2018 (by decide)),
      MachineState.getMem_setMem_ne (hne_0_q 0x2010 (by decide)),
      MachineState.getMem_setMem_ne (hne_0_q 0x2000 (by decide)),
      MachineState.getMem_setMem_ne hne_0_8,
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hs37_h0]
    exact wordOf256_0_eq_nodeLo ans0
  have hs57_m1 : s57.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8)) = nodeHi (hashLoNode ans0) := by
    have hne_8_16 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    have hne_8_24 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    have hne_8_q : ∀ m : Nat, m < 0x2040 → BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 8) ≠ BitVec.ofNat 64 m := fun m hm =>
      bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by omega)
    have hne_h1_0 : 0x2048#64 ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) :=
      bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)
    rw [hs57_mem_ne _ hne_8_16 hne_8_24,
        hs50_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)]; dsimp [Outside, MERKLE_BUF_BASE]; omega)]
    simp only [s50_call, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne (hne_8_q 0x2018 (by decide)),
      MachineState.getMem_setMem_ne (hne_8_q 0x2010 (by decide)),
      MachineState.getMem_setMem_ne (hne_8_q 0x2000 (by decide)),
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne hne_h1_0, hs37_h1]
    exact wordOf256_1_eq_nodeHi ans0
  have hs57_m2 : s57.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16)) = nodeLo (hashLoNode ans1) := by
    have hne_16_24 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24) :=
      bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_ne hne_16_24, MachineState.getMem_setMem_eq,
      MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide), hs50_h0]
    exact wordOf256_0_eq_nodeLo ans1
  have hs57_m3 : s57.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 24)) = nodeHi (hashLoNode ans1) := by
    have hne_h1_16 : 0x2048#64 ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p + 16) :=
      bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by decide) (by dsimp [MERKLE_BUF_BASE]; omega)
    simp only [s57, s56, s55, s54, s53, s52, s51, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
      MachineState.getMem_setMem_ne hne_h1_16, hs50_h1]
    exact wordOf256_1_eq_nodeHi ans1
  refine RunsP.step_alu codeAt_sign_p3b (k := 57) rfl hs57_pc (by decide)
    (supported_of_codeAt codeAt_sign_p3b (k := 57) rfl) (by decide) rfl ?_
  set s58 := execInstrBr s57 (.BNE rS7 rT1 (imm13 (-228)))
  have hs58_reg : ∀ r, s58.getReg r = s57.getReg r := fun r => by
    simp only [s58, execInstrBr]; split_ifs <;> simp only [MachineState.getReg_setPC]
  have hs58_mem : ∀ a, s58.getMem a = s57.getMem a := fun a => by
    simp only [s58, execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]
  refine RunsP.ret ⟨?_, by rw [hs58_reg, hs57_s7], by rw [hs58_reg, hs57_s8],
    fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 => by rw [hs58_reg, hs57_reg r h3 h8 h9, hs50_reg_s28 r h1 h2 h3 h4 h5 h6 h7],
    by rw [hs58_mem, hs57_m0], by rw [hs58_mem, hs57_m1], by rw [hs58_mem, hs57_m2], by rw [hs58_mem, hs57_m3],
    fun a ha => (hs58_mem a).trans (hs57_out a ha)⟩
  by_cases h4096 : p + 1 = 4096
  · rw [if_pos h4096]
    have hbne : (BitVec.ofNat 64 (p + 1) != BitVec.ofNat 64 4096) = false := by rw [h4096]; decide
    simp only [s58, execInstrBr, hs57_s7, hs57_t1, hbne, Bool.false_eq_true, ↓reduceIte,
      pc_setPC, hs57_pc, bv64_add_4_mul 0x11c8 57 (by decide)]
  · rw [if_neg h4096]
    have hbne : (BitVec.ofNat 64 (p + 1) != BitVec.ofNat 64 4096) = true := by
      rw [bv64_bne_iff (p + 1) 4096 (by omega) (by decide)]; simp [h4096]
    simp only [s58, execInstrBr, hs57_s7, hs57_t1, hbne, ↓reduceIte, pc_setPC, hs57_pc]
    rw [bv64_add_sext13 (0x11c8 + 4 * 57) (-228) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl

set_option maxHeartbeats 1200000 in
theorem sign_fors_pair_loop (sk : SecretKey) (msg : Message)
    (tree0 leaf0 t target : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512)
    (ht : t < FORS_TREES) (htgt : target < 2 ^ FORS_HEIGHT) :
    ∀ (rem p : Nat) (_hrem : 0 < rem) (_hsum : p + rem = 2 ^ (FORS_HEIGHT - 1))
      (leaves : Fin (2 ^ FORS_HEIGHT) → Node) (chosenSk : Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x11c8 + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rS3 = BitVec.ofNat 64 tree0 →
      s.getReg rS7 = BitVec.ofNat 64 p →
      s.getReg rS8 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 32 * p) →
      s.getReg rS9 = (BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) →
      s.getReg rS10 = BitVec.ofNat 64 target →
      s.getReg rS11 = BitVec.ofNat 64 (96 + 224 * t) →
      SignInputsMem sk msg s →
      (∀ i : Fin (2 ^ FORS_HEIGHT), i.val < 2 * p →
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (leaves i)) →
      (target < 2 * p →
        s.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo chosenSk ∧
        s.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi chosenSk) →
      RunsP signImage s
        (forsPairsLoop tree0 leaf0 t target sk rem p leaves chosenSk)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x12b0 + 4 * 0) ∧
          (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
            s'.getReg r = s.getReg r) ∧
          (∀ i : Fin (2 ^ FORS_HEIGHT),
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
          s'.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo res.2 ∧
          s'.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi res.2 ∧
          MemAgree (fun a => OutsideScratchMerkle a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s')
        (rem * SIGN_FORS_PAIR_STEPS) (rem * SIGN_FORS_PAIR_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro p _ hsum leaves chosenSk s hpc hgp hs3 hs7 hs8 hs9 hs10 hs11 hsin hleaves hchosen
    have hp_lt : p < 2 ^ (FORS_HEIGHT - 1) := by omega
    have hp4096 : p < 4096 := by dsimp [FORS_HEIGHT] at hp_lt; omega
    have h0_lt : 2 * p < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT]; omega
    have h1_lt : 2 * p + 1 < 2 ^ FORS_HEIGHT := by dsimp [FORS_HEIGHT]; omega
    have hbd : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
        0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
        0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
        0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
        0x2050 + 8 ≤ MEMORY_BYTES ∧ 0x2058 + 8 ≤ MEMORY_BYTES ∧
        0 + 8 ≤ MEMORY_BYTES ∧ 8 + 8 ≤ MEMORY_BYTES ∧
        16 + 8 ≤ MEMORY_BYTES ∧ 24 + 8 ≤ MEMORY_BYTES ∧
        96 + 224 * t + 8 ≤ MEMORY_BYTES ∧ 96 + 224 * t + 8 + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 32 * p + 8 ≤ MEMORY_BYTES ∧ MERKLE_BUF_BASE + 32 * p + 8 + 8 ≤ MEMORY_BYTES ∧
        MERKLE_BUF_BASE + 32 * p + 16 + 8 ≤ MEMORY_BYTES ∧ MERKLE_BUF_BASE + 32 * p + 24 + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES, MERKLE_BUF_BASE, FORS_TREES] at ht ⊢; omega
    have hspec :
        forsPairsLoop tree0 leaf0 t target sk (k + 1) p leaves chosenSk =
        (queryH (qPrfFors tree0 leaf0 t p sk) >>= fun ans =>
          let sk0 := hashLoNode ans
          let sk1 := hashHiNode ans
          queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
            queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
              forsPairsLoop tree0 leaf0 t target sk k (p + 1)
                (Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ (hashLoNode ans0))
                  ⟨2 * p + 1, h1_lt⟩ (hashLoNode ans1))
                (if 2 * p = target then sk0 else if 2 * p + 1 = target then sk1 else chosenSk)) := by
      conv_lhs => unfold forsPairsLoop
      rw [dif_pos hp_lt]
      simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [hspec]
    set rem1S := 12 + 9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS
    set rem1C := 12 + 9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS
    have hiterS : SIGN_FORS_PAIR_STEPS = 16 + 6 + (12 + 9 + 6 + 13 + 6 + 8) := rfl
    have hiterC : SIGN_FORS_PAIR_CYCS = 16 + (5 + ORACLE_QUERY_RISCV_CYCLES) +
        (12 + 9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8) := rfl
    have hstep16 : ∀ n : Nat, 16 + n =
        (((((((((((((((n + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := fun n => by omega
    have hS16 : (k + 1) * SIGN_FORS_PAIR_STEPS = 16 + (6 + rem1S) := by
      rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterS]
      dsimp only [rem1S]; ac_rfl
    have hC16 : (k + 1) * SIGN_FORS_PAIR_CYCS = 16 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + rem1C) := by
      rw [Nat.add_mul, Nat.one_mul]; conv_lhs => rhs; rw [hiterC]
      dsimp only [rem1C]; ac_rfl
    rw [hS16, hC16, hstep16 (6 + rem1S), hstep16 ((5 + ORACLE_QUERY_RISCV_CYCLES) + rem1C)]
    -- [0..15] Build qPrfFors -> JAL subHash1 (`0x14c0`)
    refine RunsP.step_alu codeAt_sign_p3b (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
    set s1 := execInstrBr s (.ORI rT1 rS9 (imm12 1))
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x11c8 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x11c8 0 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3b (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
    set s2 := execInstrBr s1 (.SLLI rT2 rS7 32#6)
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x11c8 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x11c8 1 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3b (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
    set s3 := execInstrBr s2 (.OR rT1 rT1 rT2)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x11c8 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x11c8 2 (by decide)]
    have hs3_t1 : s3.getReg rT1 = hdr0 1 0 (t * 512 + leaf0) p := by
      simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        reg_eq_get (show rT2 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_ne_get (show rT1 ≠ rS7 by decide), hs9, hs7, sext12_nat 1 (by decide),
        show (32#6 : BitVec 6).toNat = 32 by decide]
      exact hdr0_prfFors_eq leaf0 t p hl0 ht (by omega)
    have hs3_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → s3.getReg r = s.getReg r := fun r h1 h2 => by
      simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h2.symm]
    have hs3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => by
      simp only [s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs3_gp : s3.getReg rGp = BitVec.ofNat 64 GP_BASE := by rw [hs3_reg rGp (by decide) (by decide), hgp]
    refine RunsP.step_sd codeAt_sign_p3b (k := 3) (addr := 0x2000) rfl hs3_pc (by decide)
      (by rw [hs3_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd.1 ?_
    set s4 := (s3.setMem 0x2000#64 (s3.getReg rT1)).setPC (s3.pc + 4)
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x11c8 + 4 * 4) := by simp only [s4, hs3_pc, pc_setPC, bv64_add_4_mul 0x11c8 3 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 4) (addr := 0x2008) rfl hs4_pc (by decide)
      (by simp only [s4, MachineState.getReg_setPC, getReg_setMem, hs3_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
      (by decide) hbd.2.1 ?_
    set s5 := (s4.setMem 0x2008#64 (s4.getReg rS3)).setPC (s4.pc + 4)
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x11c8 + 4 * 5) := by simp only [s5, hs4_pc, pc_setPC, bv64_add_4_mul 0x11c8 4 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 5) (addr := 0) rfl hs5_pc (by decide)
      (by simp only [getReg_x0, sext12_nat 0 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s6 := (s5.setReg rT1 (s5.getMem 0#64)).setPC (s5.pc + 4)
    have hs6_pc : s6.pc = BitVec.ofNat 64 (0x11c8 + 4 * 6) := by simp only [s6, hs5_pc, pc_setPC, bv64_add_4_mul 0x11c8 5 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 6) (addr := 0x2010) rfl hs6_pc (by decide)
      (by simp only [s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)]) (by decide) hbd.2.2.1 ?_
    set s7 := (s6.setMem 0x2010#64 (s6.getReg rT1)).setPC (s6.pc + 4)
    have hs7_pc : s7.pc = BitVec.ofNat 64 (0x11c8 + 4 * 7) := by simp only [s7, hs6_pc, pc_setPC, bv64_add_4_mul 0x11c8 6 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 7) (addr := 8) rfl hs7_pc (by decide)
      (by simp only [getReg_x0, sext12_nat 8 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s8 := (s7.setReg rT1 (s7.getMem 8#64)).setPC (s7.pc + 4)
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x11c8 + 4 * 8) := by simp only [s8, hs7_pc, pc_setPC, bv64_add_4_mul 0x11c8 7 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 8) (addr := 0x2018) rfl hs8_pc (by decide)
      (by simp only [s8, s7, s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)]) (by decide) hbd.2.2.2.1 ?_
    set s9 := (s8.setMem 0x2018#64 (s8.getReg rT1)).setPC (s8.pc + 4)
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x11c8 + 4 * 9) := by simp only [s9, hs8_pc, pc_setPC, bv64_add_4_mul 0x11c8 8 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 9) (addr := 16) rfl hs9_pc (by decide)
      (by simp only [getReg_x0, sext12_nat 16 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s10 := (s9.setReg rT1 (s9.getMem 16#64)).setPC (s9.pc + 4)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x11c8 + 4 * 10) := by simp only [s10, hs9_pc, pc_setPC, bv64_add_4_mul 0x11c8 9 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 10) (addr := 0x2020) rfl hs10_pc (by decide)
      (by simp only [s10, s9, s8, s7, s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)]) (by decide) hbd.2.2.2.2.1 ?_
    set s11 := (s10.setMem 0x2020#64 (s10.getReg rT1)).setPC (s10.pc + 4)
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x11c8 + 4 * 11) := by simp only [s11, hs10_pc, pc_setPC, bv64_add_4_mul 0x11c8 10 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 11) (addr := 24) rfl hs11_pc (by decide)
      (by simp only [getReg_x0, sext12_nat 24 (by decide), BitVec.zero_add]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s12 := (s11.setReg rT1 (s11.getMem 24#64)).setPC (s11.pc + 4)
    have hs12_pc : s12.pc = BitVec.ofNat 64 (0x11c8 + 4 * 12) := by simp only [s12, hs11_pc, pc_setPC, bv64_add_4_mul 0x11c8 11 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 12) (addr := 0x2028) rfl hs12_pc (by decide)
      (by simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)]) (by decide) hbd.2.2.2.2.2.1 ?_
    set s13 := (s12.setMem 0x2028#64 (s12.getReg rT1)).setPC (s12.pc + 4)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (0x11c8 + 4 * 13) := by simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul 0x11c8 12 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 13) (addr := 0x2030) rfl hs13_pc (by decide)
      (by simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)]) (by decide) hbd.2.2.2.2.2.2.1 ?_
    set s14 := (s13.setMem 0x2030#64 (s13.getReg rZero)).setPC (s13.pc + 4)
    have hs14_pc : s14.pc = BitVec.ofNat 64 (0x11c8 + 4 * 14) := by simp only [s14, hs13_pc, pc_setPC, bv64_add_4_mul 0x11c8 13 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3b (k := 14) (addr := 0x2038) rfl hs14_pc (by decide)
      (by simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT1 ≠ rGp by decide),
            hs3_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.1 ?_
    set s15 := (s14.setMem 0x2038#64 (s14.getReg rZero)).setPC (s14.pc + 4)
    have hs15_pc : s15.pc = BitVec.ofNat 64 (0x11c8 + 4 * 15) := by simp only [s15, hs14_pc, pc_setPC, bv64_add_4_mul 0x11c8 14 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3b (k := 15) rfl hs15_pc (by decide)
      (supported_of_codeAt codeAt_sign_p3b (k := 15) rfl) (by decide) rfl ?_
    set s16_call := execInstrBr s15 (.JAL rRa (imm21 700))
    have hs16c_pc : s16_call.pc = BitVec.ofNat 64 0x14c0 := by
      simp only [s16_call, execInstrBr, pc_setPC, hs15_pc]
      rw [bv64_add_sext21 (0x11c8 + 4 * 15) 700 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs16c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rT2 → s16_call.getReg r = s.getReg r := fun r h1 h2 h3 => by
      simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h2.symm, hs3_reg r h2 h3]
    have hs16c_out : MemAgree OutsideScratch s s16_call := by
      intro a ha
      have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        unfold OutsideScratch Outside QBUF1_BASE at ha; omega
      simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide)), hs3_mem]
    have hs16c_q : qbuf1Query s16_call = qPrfFors tree0 leaf0 t p sk := by
      unfold qbuf1Query qPrfFors
      have hw0 : s16_call.getMem 0x2000#64 = hdr0 1 0 (t * 512 + leaf0) p := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64), MachineState.getMem_setMem_eq, hs3_t1]
      have hw1 : s16_call.getMem 0x2008#64 = BitVec.ofNat 64 tree0 := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs3_reg rS3 (by decide) (by decide), hs3]
      have hw2 : s16_call.getMem 0x2010#64 = wordOf256 sk 0 := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 0#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 0#64 ≠ 0x2000#64), hs3_mem, hsin.sk0]
      have hw3 : s16_call.getMem 0x2018#64 = wordOf256 sk 1 := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 8#64 ≠ 0x2000#64), hs3_mem, hsin.sk1]
      have hw4 : s16_call.getMem 0x2020#64 = wordOf256 sk 2 := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 16#64 ≠ 0x2000#64), hs3_mem, hsin.sk2]
      have hw5 : s16_call.getMem 0x2028#64 = wordOf256 sk 3 := by
        simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_ne (by decide : 24#64 ≠ 0x2000#64), hs3_mem, hsin.sk3]
      have hw6 : s16_call.getMem 0x2030#64 = 0#64 := by
        simp only [s16_call, s15, s14, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64), MachineState.getMem_setMem_eq, getReg_x0]
      have hw7 : s16_call.getMem 0x2038#64 = 0#64 := by
        simp only [s16_call, s15, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, getReg_x0]
      rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; rfl
    refine RunsP.bind (subHash1_runs (retPC := 0x11c8 + 4 * 16) codeAt_sign_hash1 (by decide) hs16c_pc
      (by rw [hs16c_reg rGp (by decide) (by decide) (by decide), hgp])
      (by simp only [s16_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hs15_pc, bv64_add_4_mul 0x11c8 15 (by decide)])
      (by decide) (by decide) hs16c_q) ?_
    intro ans s16 hs16
    rcases hs16 with ⟨hs16_pc, hs16_h0, hs16_h1, hs16_h2, hs16_h3, hs16_reg, hs16_agree⟩
    set sk0 := hashLoNode ans
    set sk1 := hashHiNode ans
    set chosen1 := if 2 * p = target then sk0 else if 2 * p + 1 = target then sk1 else chosenSk
    have hs16_reg_s : ∀ r, r ≠ rRa → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rA0 → r ≠ rA1 → r ≠ rA2 →
        s16.getReg r = s.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
      rw [hs16_reg r h2 h5 h6 h7, hs16c_reg r h1 h3 h4]
    have hs16_gp : s16.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs16_reg_s rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
    have hs16_q1 : s16.getMem 0x2008#64 = BitVec.ofNat 64 tree0 := by
      rw [hs16_agree 0x2008#64 (by dsimp [Outside]; decide)]
      simp only [s16_call, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
        MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs3_reg rS3 (by decide) (by decide), hs3]
    have hs16_q6 : s16.getMem 0x2030#64 = 0#64 := by
      rw [hs16_agree 0x2030#64 (by dsimp [Outside]; decide)]
      simp only [s16_call, s15, s14, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64), MachineState.getMem_setMem_eq, getReg_x0]
    have hs16_q7 : s16.getMem 0x2038#64 = 0#64 := by
      rw [hs16_agree 0x2038#64 (by dsimp [Outside]; decide)]
      simp only [s16_call, s15, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, getReg_x0]
    have hs16_out : MemAgree OutsideScratch s s16 := hs16c_out.trans (hs16_agree.mono fun a ha => by
      unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega)
    -- Factor out common continuation from `[28]` (`0x11c8 + 4*28`) after conditional SK capture!
    have hfrom28 : ∀ s28 : MachineState,
        s28.pc = BitVec.ofNat 64 (0x11c8 + 4 * 28) →
        s28.getReg rT2 = nodeLo sk0 → s28.getReg rT3 = nodeHi sk0 →
        s28.getReg rT4 = nodeLo sk1 → s28.getReg rT5 = nodeHi sk1 →
        (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
          s28.getReg r = s.getReg r) →
        s28.getMem 0x2008#64 = BitVec.ofNat 64 tree0 →
        s28.getMem 0x2030#64 = 0#64 → s28.getMem 0x2038#64 = 0#64 →
        (target < 2 * (p + 1) →
          s28.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo chosen1 ∧
          s28.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi chosen1) →
        MemAgree (fun a => OutsideScratch a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s28 →
        RunsP signImage s28
          (queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
            queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
              forsPairsLoop tree0 leaf0 t target sk k (p + 1)
                (Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ (hashLoNode ans0))
                  ⟨2 * p + 1, h1_lt⟩ (hashLoNode ans1)) chosen1)
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 (0x12b0 + 4 * 0) ∧
            (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
              s'.getReg r = s.getReg r) ∧
            (∀ i : Fin (2 ^ FORS_HEIGHT),
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo res.2 ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi res.2 ∧
            MemAgree (fun a => OutsideScratchMerkle a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s')
          (9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS)
          (9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) := by
      intro s28 hs28_pc hs28_t2 hs28_t3 hs28_t4 hs28_t5 hs28_reg hs28_q1 hs28_q6 hs28_q7 hs28_ch hs28_out
      have hspec28 :
          (queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
            queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
              forsPairsLoop tree0 leaf0 t target sk k (p + 1)
                (Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ (hashLoNode ans0))
                  ⟨2 * p + 1, h1_lt⟩ (hashLoNode ans1)) chosen1) =
          ((queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
            queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
              pure (hashLoNode ans0, hashLoNode ans1)) >>= fun lp =>
            forsPairsLoop tree0 leaf0 t target sk k (p + 1)
              (Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ lp.1) ⟨2 * p + 1, h1_lt⟩ lp.2) chosen1) := by
        simp only [bind_assoc, pure_bind]
      rw [hspec28]
      have htail := sign_fors_pair_tail tree0 leaf0 t p sk0 sk1 hl0 ht hp4096 s28 hs28_pc
        (by rw [hs28_reg rGp (by decide), hgp])
        (by rw [hs28_reg rS7 (by decide), hs7])
        (by rw [hs28_reg rS8 (by decide), hs8])
        (by rw [hs28_reg rS9 (by decide), hs9])
        hs28_t2 hs28_t3 hs28_t4 hs28_t5 hs28_q1 hs28_q6 hs28_q7
      refine RunsP.bind htail ?_
      intro lp s58 hs58
      rcases hs58 with ⟨hs58_pc, hs58_s7, hs58_s8, hs58_reg, hs58_m0, hs58_m1, hs58_m2, hs58_m3, hs58_out28⟩
      have hs58_out : MemAgree (fun a => OutsideScratchMerkle a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s58 :=
        fun a ha =>
          (hs58_out28 a ⟨ha.1.1, by have h1 := ha.1.2; dsimp [Outside, MERKLE_BUF_BASE, FORS_HEIGHT] at h1 ⊢; omega⟩).trans
            (hs28_out a ⟨ha.1.1, ha.2⟩)
      have hs58_ch : target < 2 * (p + 1) →
          s58.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo chosen1 ∧
          s58.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi chosen1 := fun hlt => by
        have h_ok : ∀ m : Nat, m < 0x2000 → OutsideScratch m ∧ Outside (MERKLE_BUF_BASE + 32 * p) (MERKLE_BUF_BASE + 32 * p + 32) m :=
          fun m hm => ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩
        rw [hs58_out28 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)]; exact h_ok _ (by dsimp [FORS_TREES] at ht; omega)),
            hs58_out28 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)]; exact h_ok _ (by dsimp [FORS_TREES] at ht; omega))]
        exact hs28_ch hlt
      set leaves1 := Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ lp.1) ⟨2 * p + 1, h1_lt⟩ lp.2
      have hleaves_next : ∀ i : Fin (2 ^ FORS_HEIGHT), i.val < 2 * (p + 1) →
          s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (leaves1 i) ∧
          s58.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (leaves1 i) := by
        intro i hi
        by_cases hi1 : i.val = 2 * p + 1
        · have hf : i = ⟨2 * p + 1, h1_lt⟩ := Fin.ext hi1; subst hf
          simp only [leaves1, Function.update_self, show MERKLE_BUF_BASE + 16 * (2 * p + 1) = MERKLE_BUF_BASE + 32 * p + 16 by omega,
            show MERKLE_BUF_BASE + 32 * p + 16 + 8 = MERKLE_BUF_BASE + 32 * p + 24 by omega]
          exact ⟨hs58_m2, hs58_m3⟩
        · have hne1 : i ≠ ⟨2 * p + 1, h1_lt⟩ := fun h => hi1 (congrArg Fin.val h)
          simp only [leaves1, Function.update_of_ne hne1]
          by_cases hi0 : i.val = 2 * p
          · have hf : i = ⟨2 * p, h0_lt⟩ := Fin.ext hi0; subst hf
            simp only [Function.update_self, show MERKLE_BUF_BASE + 16 * (2 * p) = MERKLE_BUF_BASE + 32 * p by omega]
            exact ⟨hs58_m0, hs58_m1⟩
          · have hne0 : i ≠ ⟨2 * p, h0_lt⟩ := fun h => hi0 (congrArg Fin.val h)
            simp only [Function.update_of_ne hne0]
            have hilt : i.val < 2 * p := by omega
            have hmb_pres : ∀ m : Nat, MERKLE_BUF_BASE ≤ m → m < MERKLE_BUF_BASE + 32 * p →
                s58.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
              dsimp [MERKLE_BUF_BASE] at h1 h2
              rw [hs58_out28 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                   exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩),
                  hs28_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                 exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, FORS_TREES] at ht ⊢; omega⟩)]
            rw [hmb_pres _ (by omega) (by omega), hmb_pres _ (by omega) (by omega)]
            exact hleaves i hilt
      have hs58_reg_s : ∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
          s58.getReg r = s.getReg r := fun r hr => by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          rw [hs58_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs28_reg _ (by decide)]
      cases k with
      | zero =>
        have h4096 : p + 1 = 4096 := by dsimp [FORS_HEIGHT] at hsum; omega
        rw [if_pos h4096] at hs58_pc
        simp only [forsPairsLoop, Nat.zero_mul]
        have hch_all := hs58_ch (by dsimp [FORS_HEIGHT] at htgt ⊢; omega)
        exact RunsP.ret ⟨hs58_pc, hs58_reg_s,
          fun i => hleaves_next i (by have := i.isLt; dsimp [FORS_HEIGHT] at this ⊢; omega),
          hch_all.1, hch_all.2, hs58_out⟩
      | succ k' =>
        have hne4096 : p + 1 ≠ 4096 := by dsimp [FORS_HEIGHT] at hsum; omega
        rw [if_neg hne4096] at hs58_pc
        have hrec := ih (p + 1) (Nat.succ_pos k') (by omega) leaves1 chosen1 s58 hs58_pc
          (by rw [hs58_reg_s rGp (by decide), hgp])
          (by rw [hs58_reg_s rS3 (by decide), hs3])
          hs58_s7 hs58_s8
          (by rw [hs58_reg_s rS9 (by decide), hs9])
          (by rw [hs58_reg_s rS10 (by decide), hs10])
          (by rw [hs58_reg_s rS11 (by decide), hs11])
          (hsin.of_memAgree hs58_out (fun a ha =>
            ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega, by dsimp [Outside, MERKLE_BUF_BASE]; omega⟩,
             by dsimp [Outside]; omega⟩))
          hleaves_next hs58_ch
        exact hrec.conseq_post fun res s' ⟨h1, h2, h3, h4, h5, h6⟩ =>
          ⟨h1, fun r hr => (h2 r hr).trans (hs58_reg_s r hr), h3, h4, h5, hs58_out.trans h6⟩
    -- Now execute `[16..27]` (max 12 steps): load sk0/sk1 into (t2,t3)/(t4,t5), conditionally store to s11!
    rw [show rem1S = ((((((((9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 6) + 1) + 1) + 1) + 1) + 1) + 1) by
          dsimp [rem1S]; omega,
        show rem1C = ((((((((9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 6) + 1) + 1) + 1) + 1) + 1) + 1) by
          dsimp [rem1C]; omega]
    refine RunsP.step_ld codeAt_sign_p3b (k := 16) (addr := 0x2040) rfl hs16_pc (by decide)
      (by rw [hs16_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.1 ?_
    set s17 := (s16.setReg rT2 (s16.getMem 0x2040#64)).setPC (s16.pc + 4)
    have hs17_pc : s17.pc = BitVec.ofNat 64 (0x11c8 + 4 * 17) := by simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul 0x11c8 16 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 17) (addr := 0x2048) rfl hs17_pc (by decide)
      (by simp only [s17, MachineState.getReg_setPC, reg_ne_get (show rT2 ≠ rGp by decide),
            hs16_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.1 ?_
    set s18 := (s17.setReg rT3 (s17.getMem 0x2048#64)).setPC (s17.pc + 4)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (0x11c8 + 4 * 18) := by simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul 0x11c8 17 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 18) (addr := 0x2050) rfl hs18_pc (by decide)
      (by simp only [s18, s17, MachineState.getReg_setPC, reg_ne_get (show rT3 ≠ rGp by decide),
            reg_ne_get (show rT2 ≠ rGp by decide), hs16_gp, sext12_nat 80 (by decide), bv64_add_ofNat GP_BASE 80 (by decide)])
      (by decide) hbd.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s19 := (s18.setReg rT4 (s18.getMem 0x2050#64)).setPC (s18.pc + 4)
    have hs19_pc : s19.pc = BitVec.ofNat 64 (0x11c8 + 4 * 19) := by simp only [s19, hs18_pc, pc_setPC, bv64_add_4_mul 0x11c8 18 (by decide)]
    refine RunsP.step_ld codeAt_sign_p3b (k := 19) (addr := 0x2058) rfl hs19_pc (by decide)
      (by simp only [s19, s18, s17, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rGp by decide),
            reg_ne_get (show rT3 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            hs16_gp, sext12_nat 88 (by decide), bv64_add_ofNat GP_BASE 88 (by decide)]) (by decide) hbd.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s20 := (s19.setReg rT5 (s19.getMem 0x2058#64)).setPC (s19.pc + 4)
    have hs20_pc : s20.pc = BitVec.ofNat 64 (0x11c8 + 4 * 20) := by simp only [s20, hs19_pc, pc_setPC, bv64_add_4_mul 0x11c8 19 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3b (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
    set s21 := execInstrBr s20 (.SLLI rT6 rS7 1#6)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (0x11c8 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x11c8 20 (by decide)]
    have hs21_t2 : s21.getReg rT2 = nodeLo sk0 := by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT6 ≠ rT2 by decide), reg_ne_get (show rT5 ≠ rT2 by decide),
        reg_ne_get (show rT4 ≠ rT2 by decide), reg_ne_get (show rT3 ≠ rT2 by decide),
        reg_eq_get (show rT2 ≠ .x0 by decide), hs16_h0]; exact wordOf256_0_eq_nodeLo ans
    have hs21_t3 : s21.getReg rT3 = nodeHi sk0 := by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT6 ≠ rT3 by decide), reg_ne_get (show rT5 ≠ rT3 by decide),
        reg_ne_get (show rT4 ≠ rT3 by decide), reg_eq_get (show rT3 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs16_h1]; exact wordOf256_1_eq_nodeHi ans
    have hs21_t4 : s21.getReg rT4 = nodeLo sk1 := by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT6 ≠ rT4 by decide), reg_ne_get (show rT5 ≠ rT4 by decide),
        reg_eq_get (show rT4 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg, hs16_h2]
      exact wordOf256_2_eq_nodeLo_hi ans
    have hs21_t5 : s21.getReg rT5 = nodeHi sk1 := by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT6 ≠ rT5 by decide), reg_eq_get (show rT5 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hs16_h3]
      exact wordOf256_3_eq_nodeHi_hi ans
    have hs21_t6 : s21.getReg rT6 = BitVec.ofNat 64 (2 * p) := by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT6 ≠ .x0 by decide), reg_ne_get (show rT5 ≠ rS7 by decide),
        reg_ne_get (show rT4 ≠ rS7 by decide), reg_ne_get (show rT3 ≠ rS7 by decide),
        reg_ne_get (show rT2 ≠ rS7 by decide),
        hs16_reg_s rS7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs7,
        show (1#6 : BitVec 6).toNat = 1 by decide, bv64_shl_ofNat p 1 (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs21_reg : ∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
        s21.getReg r = s.getReg r := fun r hr => by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide : rT6 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide : rT5 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide : rT4 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide : rT3 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide : rT2 ≠ r)]
      exact hs16_reg_s r
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    have hs21_mem : ∀ a, s21.getMem a = s16.getMem a := fun a => by
      simp only [s21, s20, s19, s18, s17, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- Factor out `[24..27]` (checking `2*p+1 = target`)!
    have hfrom24 : ∀ s24 : MachineState,
        s24.pc = BitVec.ofNat 64 (0x11c8 + 4 * 24) →
        s24.getReg rT2 = nodeLo sk0 → s24.getReg rT3 = nodeHi sk0 →
        s24.getReg rT4 = nodeLo sk1 → s24.getReg rT5 = nodeHi sk1 →
        s24.getReg rT6 = BitVec.ofNat 64 (2 * p) →
        (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
          s24.getReg r = s.getReg r) →
        s24.getMem 0x2008#64 = BitVec.ofNat 64 tree0 →
        s24.getMem 0x2030#64 = 0#64 → s24.getMem 0x2038#64 = 0#64 →
        (2 * p = target →
          s24.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo sk0 ∧
          s24.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi sk0) →
        (target < 2 * p →
          s24.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo chosenSk ∧
          s24.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi chosenSk) →
        MemAgree (fun a => OutsideScratch a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s24 →
        RunsP signImage s24
          (queryH (qForsLeaf tree0 leaf0 t (2 * p) sk0) >>= fun ans0 =>
            queryH (qForsLeaf tree0 leaf0 t (2 * p + 1) sk1) >>= fun ans1 =>
              forsPairsLoop tree0 leaf0 t target sk k (p + 1)
                (Function.update (Function.update leaves ⟨2 * p, h0_lt⟩ (hashLoNode ans0))
                  ⟨2 * p + 1, h1_lt⟩ (hashLoNode ans1)) chosen1)
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 (0x12b0 + 4 * 0) ∧
            (∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
              s'.getReg r = s.getReg r) ∧
            (∀ i : Fin (2 ^ FORS_HEIGHT),
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * t)) = nodeLo res.2 ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)) = nodeHi res.2 ∧
            MemAgree (fun a => OutsideScratchMerkle a ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a) s s')
          ((9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 4)
          ((9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 4) := by
      intro s24 hs24_pc hs24_t2 hs24_t3 hs24_t4 hs24_t5 hs24_t6 hs24_reg hs24_q1 hs24_q6 hs24_q7 hs24_eq0 hs24_lt0 hs24_out
      rw [show (9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 4 =
            (((9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 2) + 1) + 1 by omega,
          show (9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 4 =
            (((9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 2) + 1) + 1 by omega]
      refine RunsP.step_alu codeAt_sign_p3b (k := 24) rfl hs24_pc (by decide) trivial (by decide) rfl ?_
      set s25 := execInstrBr s24 (.ADDI rT6 rT6 (imm12 1))
      have hs25_pc : s25.pc = BitVec.ofNat 64 (0x11c8 + 4 * 25) := by simp only [s25, execInstrBr, hs24_pc, pc_setPC, bv64_add_4_mul 0x11c8 24 (by decide)]
      have hs25_t6 : s25.getReg rT6 = BitVec.ofNat 64 (2 * p + 1) := by
        simp only [s25, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT6 ≠ .x0 by decide),
          hs24_t6, sext12_nat 1 (by decide), bv64_add_ofNat (2 * p) 1 (by omega)]
      have hs25_s10 : s25.getReg rS10 = BitVec.ofNat 64 target := by
        simp only [s25, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rT6 ≠ rS10 by decide), hs24_reg rS10 (by decide), hs10]
      refine RunsP.step_alu codeAt_sign_p3b (k := 25) rfl hs25_pc (by decide)
        (supported_of_codeAt codeAt_sign_p3b (k := 25) rfl) (by decide) rfl ?_
      set s26 := execInstrBr s25 (.BNE rT6 rS10 (imm13 12))
      by_cases heq1 : 2 * p + 1 = target
      · -- Store sk1 to s11!
        have hbne : (BitVec.ofNat 64 (2 * p + 1) != BitVec.ofNat 64 target) = false := by rw [heq1, bne_self_eq_false]
        have hs26_pc : s26.pc = BitVec.ofNat 64 (0x11c8 + 4 * 26) := by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs25_pc, bv64_add_4_mul 0x11c8 25 (by decide)]
        have hs26_reg : ∀ r, r ≠ rT6 → s26.getReg r = s24.getReg r := fun r hr => by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
          simp only [s25, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
        have hs26_mem : ∀ a, s26.getMem a = s24.getMem a := fun a => by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
          simp only [s25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hs26_s11 : s26.getReg rS11 = BitVec.ofNat 64 (96 + 224 * t) := by rw [hs26_reg rS11 (by decide), hs24_reg rS11 (by decide), hs11]
        rw [show (9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 2 =
              ((9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 1) + 1 by omega,
            show (9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 2 =
              ((9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 1) + 1 by omega]
        refine RunsP.step_sd codeAt_sign_p3b (k := 26) (addr := 96 + 224 * t) rfl hs26_pc (by decide)
          (by rw [hs26_s11, sext12_nat 0 (by decide), bv64_add_ofNat (96 + 224 * t) 0 (by dsimp [FORS_TREES] at ht; omega), Nat.add_zero])
          (by omega) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set s27 := (s26.setMem (BitVec.ofNat 64 (96 + 224 * t)) (s26.getReg rT4)).setPC (s26.pc + 4)
        have hs27_pc : s27.pc = BitVec.ofNat 64 (0x11c8 + 4 * 27) := by simp only [s27, hs26_pc, pc_setPC, bv64_add_4_mul 0x11c8 26 (by decide)]
        refine RunsP.step_sd codeAt_sign_p3b (k := 27) (addr := 96 + 224 * t + 8) rfl hs27_pc (by decide)
          (by simp only [s27, MachineState.getReg_setPC, getReg_setMem, hs26_s11, sext12_nat 8 (by decide),
                bv64_add_ofNat (96 + 224 * t) 8 (by dsimp [FORS_TREES] at ht; omega)])
          (by omega) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
        set s28 := (s27.setMem (BitVec.ofNat 64 (96 + 224 * t + 8)) (s27.getReg rT5)).setPC (s27.pc + 4)
        have hne_s11 : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 →
            BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (96 + 224 * t) ∧
            BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (96 + 224 * t + 8) := fun m h1 h2 =>
          ⟨bv64_ne_ofNat (by dsimp [FORS_TREES] at ht; omega) (by omega) (by dsimp [FORS_TREES] at ht; omega),
           bv64_ne_ofNat (by dsimp [FORS_TREES] at ht; omega) (by omega) (by dsimp [FORS_TREES] at ht; omega)⟩
        refine hfrom28 s28
          (by simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul 0x11c8 27 (by decide)])
          (by simp only [s28, s27, MachineState.getReg_setPC, getReg_setMem, hs26_reg rT2 (by decide), hs24_t2])
          (by simp only [s28, s27, MachineState.getReg_setPC, getReg_setMem, hs26_reg rT3 (by decide), hs24_t3])
          (by simp only [s28, s27, MachineState.getReg_setPC, getReg_setMem, hs26_reg rT4 (by decide), hs24_t4])
          (by simp only [s28, s27, MachineState.getReg_setPC, getReg_setMem, hs26_reg rT5 (by decide), hs24_t5])
          (fun r hr => by
            simp only [s28, s27, MachineState.getReg_setPC, getReg_setMem,
              hs26_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hs24_reg r hr])
          (by simp only [s28, s27, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2008 (by decide) (by decide)).2,
                MachineState.getMem_setMem_ne (hne_s11 0x2008 (by decide) (by decide)).1, hs26_mem, hs24_q1])
          (by simp only [s28, s27, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2030 (by decide) (by decide)).2,
                MachineState.getMem_setMem_ne (hne_s11 0x2030 (by decide) (by decide)).1, hs26_mem, hs24_q6])
          (by simp only [s28, s27, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2038 (by decide) (by decide)).2,
                MachineState.getMem_setMem_ne (hne_s11 0x2038 (by decide) (by decide)).1, hs26_mem, hs24_q7])
          (fun _ => by
            have hch1 : chosen1 = sk1 := by dsimp [chosen1]; rw [if_neg (by omega), if_pos heq1]
            rw [hch1]
            have hne_s11_0 : BitVec.ofNat 64 (96 + 224 * t) ≠ BitVec.ofNat 64 (96 + 224 * t + 8) :=
              bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht; omega) (by dsimp [FORS_TREES] at ht; omega)
            constructor
            · simp only [s28, s27, MachineState.getMem_setPC,
                MachineState.getMem_setMem_ne hne_s11_0,
                MachineState.getMem_setMem_eq, hs26_reg rT4 (by decide), hs24_t4]
            · simp only [s28, s27, MachineState.getMem_setPC, MachineState.getMem_setMem_eq,
                MachineState.getReg_setPC, getReg_setMem, hs26_reg rT5 (by decide), hs24_t5])
          (fun a ha => by
            have hne0 : a ≠ BitVec.ofNat 64 (96 + 224 * t) := fun h => by
              have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)] at this
              have := ha.2; dsimp [Outside] at this; omega
            have hne1 : a ≠ BitVec.ofNat 64 (96 + 224 * t + 8) := fun h => by
              have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)] at this
              have := ha.2; dsimp [Outside] at this; omega
            simp only [s28, s27, MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne1,
              MachineState.getMem_setMem_ne hne0, hs26_mem, hs24_out a ha])
      · -- Branch taken -> `0x11c8 + 4 * 28`!
        have hbne : (BitVec.ofNat 64 (2 * p + 1) != BitVec.ofNat 64 target) = true := by
          rw [bv64_bne_iff (2 * p + 1) target (by omega) (by dsimp [FORS_HEIGHT] at htgt; omega)]; simp; exact heq1
        have hs26_pc : s26.pc = BitVec.ofNat 64 (0x11c8 + 4 * 28) := by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, ↓reduceIte, pc_setPC, hs25_pc]
          rw [bv64_add_sext13 (0x11c8 + 4 * 25) 12 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs26_reg : ∀ r, r ≠ rT6 → s26.getReg r = s24.getReg r := fun r hr => by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, ↓reduceIte, MachineState.getReg_setPC]
          simp only [s25, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
        have hs26_mem : ∀ a, s26.getMem a = s24.getMem a := fun a => by
          simp only [s26, execInstrBr, hs25_t6, hs25_s10, hbne, ↓reduceIte, MachineState.getMem_setPC]
          simp only [s25, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        refine (hfrom28 s26 hs26_pc
          (by rw [hs26_reg rT2 (by decide), hs24_t2])
          (by rw [hs26_reg rT3 (by decide), hs24_t3])
          (by rw [hs26_reg rT4 (by decide), hs24_t4])
          (by rw [hs26_reg rT5 (by decide), hs24_t5])
          (fun r hr => by rw [hs26_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hs24_reg r hr])
          (by rw [hs26_mem, hs24_q1]) (by rw [hs26_mem, hs24_q6]) (by rw [hs26_mem, hs24_q7])
          (fun hlt => by
            rw [hs26_mem, hs26_mem]
            by_cases heq0 : 2 * p = target
            · have hch0 : chosen1 = sk0 := by dsimp [chosen1]; rw [if_pos heq0]
              rw [hch0]; exact hs24_eq0 heq0
            · have hch0 : chosen1 = chosenSk := by dsimp [chosen1]; rw [if_neg heq0, if_neg heq1]
              rw [hch0]; exact hs24_lt0 (by omega))
          (fun a ha => (hs26_mem a).trans (hs24_out a ha))).conseq (fun _ _ h => h) (by omega) (by omega)
    -- Now `[21..23]` (check `2*p = target`) -> call `hfrom24`!
    have hs21_s10 : s21.getReg rS10 = BitVec.ofNat 64 target := by rw [hs21_reg rS10 (by decide), hs10]
    refine RunsP.step_alu codeAt_sign_p3b (k := 21) rfl hs21_pc (by decide)
      (supported_of_codeAt codeAt_sign_p3b (k := 21) rfl) (by decide) rfl ?_
    set s22 := execInstrBr s21 (.BNE rT6 rS10 (imm13 12))
    by_cases heq0 : 2 * p = target
    · have hbne : (BitVec.ofNat 64 (2 * p) != BitVec.ofNat 64 target) = false := by rw [heq0, bne_self_eq_false]
      have hs22_pc : s22.pc = BitVec.ofNat 64 (0x11c8 + 4 * 22) := by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs21_pc, bv64_add_4_mul 0x11c8 21 (by decide)]
      have hs22_reg : ∀ r, s22.getReg r = s21.getReg r := fun r => by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs22_mem : ∀ a, s22.getMem a = s16.getMem a := fun a => by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs21_mem]
      have hs22_s11 : s22.getReg rS11 = BitVec.ofNat 64 (96 + 224 * t) := by rw [hs22_reg, hs21_reg rS11 (by decide), hs11]
      rw [show (9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 6 =
            (((9 + 6 + 13 + 6 + 8 + k * SIGN_FORS_PAIR_STEPS) + 4) + 1) + 1 by omega,
          show (9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 6 =
            (((9 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 13 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 8 + k * SIGN_FORS_PAIR_CYCS) + 4) + 1) + 1 by omega]
      refine RunsP.step_sd codeAt_sign_p3b (k := 22) (addr := 96 + 224 * t) rfl hs22_pc (by decide)
        (by rw [hs22_s11, sext12_nat 0 (by decide), bv64_add_ofNat (96 + 224 * t) 0 (by dsimp [FORS_TREES] at ht; omega), Nat.add_zero])
        (by omega) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
      set s23 := (s22.setMem (BitVec.ofNat 64 (96 + 224 * t)) (s22.getReg rT2)).setPC (s22.pc + 4)
      have hs23_pc : s23.pc = BitVec.ofNat 64 (0x11c8 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x11c8 22 (by decide)]
      refine RunsP.step_sd codeAt_sign_p3b (k := 23) (addr := 96 + 224 * t + 8) rfl hs23_pc (by decide)
        (by simp only [s23, MachineState.getReg_setPC, getReg_setMem, hs22_s11, sext12_nat 8 (by decide),
              bv64_add_ofNat (96 + 224 * t) 8 (by dsimp [FORS_TREES] at ht; omega)])
        (by omega) hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
      set s24 := (s23.setMem (BitVec.ofNat 64 (96 + 224 * t + 8)) (s23.getReg rT3)).setPC (s23.pc + 4)
      have hne_s11 : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 →
          BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (96 + 224 * t) ∧
          BitVec.ofNat 64 m ≠ BitVec.ofNat 64 (96 + 224 * t + 8) := fun m h1 h2 =>
        ⟨bv64_ne_ofNat (by dsimp [FORS_TREES] at ht; omega) (by omega) (by dsimp [FORS_TREES] at ht; omega),
         bv64_ne_ofNat (by dsimp [FORS_TREES] at ht; omega) (by omega) (by dsimp [FORS_TREES] at ht; omega)⟩
      refine hfrom24 s24
        (by simp only [s24, hs23_pc, pc_setPC, bv64_add_4_mul 0x11c8 23 (by decide)])
        (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t2])
        (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t3])
        (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t4])
        (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t5])
        (by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t6])
        (fun r hr => by simp only [s24, s23, MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_reg r hr])
        (by simp only [s24, s23, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2008 (by decide) (by decide)).2,
              MachineState.getMem_setMem_ne (hne_s11 0x2008 (by decide) (by decide)).1, hs22_mem, hs16_q1])
        (by simp only [s24, s23, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2030 (by decide) (by decide)).2,
              MachineState.getMem_setMem_ne (hne_s11 0x2030 (by decide) (by decide)).1, hs22_mem, hs16_q6])
        (by simp only [s24, s23, MachineState.getMem_setPC, MachineState.getMem_setMem_ne (hne_s11 0x2038 (by decide) (by decide)).2,
              MachineState.getMem_setMem_ne (hne_s11 0x2038 (by decide) (by decide)).1, hs22_mem, hs16_q7])
        (fun _ =>
          have hne_s11_0 : BitVec.ofNat 64 (96 + 224 * t) ≠ BitVec.ofNat 64 (96 + 224 * t + 8) :=
            bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht; omega) (by dsimp [FORS_TREES] at ht; omega)
          ⟨by simp only [s24, s23, MachineState.getMem_setPC,
                MachineState.getMem_setMem_ne hne_s11_0,
                MachineState.getMem_setMem_eq, hs22_reg, hs21_t2],
           by simp only [s24, s23, MachineState.getMem_setPC, MachineState.getMem_setMem_eq,
                MachineState.getReg_setPC, getReg_setMem, hs22_reg, hs21_t3]⟩)
        (fun hlt => by omega)
        (fun a ha => by
          have hne0 : a ≠ BitVec.ofNat 64 (96 + 224 * t) := fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)] at this
            have := ha.2; dsimp [Outside] at this; omega
          have hne1 : a ≠ BitVec.ofNat 64 (96 + 224 * t + 8) := fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)] at this
            have := ha.2; dsimp [Outside] at this; omega
          simp only [s24, s23, MachineState.getMem_setPC, MachineState.getMem_setMem_ne hne1,
            MachineState.getMem_setMem_ne hne0, hs22_mem, hs16_out a ha.1])
    · have hbne : (BitVec.ofNat 64 (2 * p) != BitVec.ofNat 64 target) = true := by
        rw [bv64_bne_iff (2 * p) target (by omega) (by dsimp [FORS_HEIGHT] at htgt; omega)]; simp; exact heq0
      have hs22_pc : s22.pc = BitVec.ofNat 64 (0x11c8 + 4 * 24) := by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, ↓reduceIte, pc_setPC, hs21_pc]
        rw [bv64_add_sext13 (0x11c8 + 4 * 21) 12 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs22_reg : ∀ r, s22.getReg r = s21.getReg r := fun r => by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs22_mem : ∀ a, s22.getMem a = s16.getMem a := fun a => by
        simp only [s22, execInstrBr, hs21_t6, hs21_s10, hbne, ↓reduceIte, MachineState.getMem_setPC, hs21_mem]
      refine (hfrom24 s22 hs22_pc
        (by rw [hs22_reg, hs21_t2]) (by rw [hs22_reg, hs21_t3])
        (by rw [hs22_reg, hs21_t4]) (by rw [hs22_reg, hs21_t5])
        (by rw [hs22_reg, hs21_t6])
        (fun r hr => by rw [hs22_reg, hs21_reg r hr])
        (by rw [hs22_mem, hs16_q1]) (by rw [hs22_mem, hs16_q6]) (by rw [hs22_mem, hs16_q7])
        (fun h => absurd h heq0)
        (fun hlt => by
          rw [hs22_mem, hs22_mem,
              hs16_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)]; unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES] at ht; omega),
              hs16_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht; omega)]; unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES] at ht; omega)]
          exact hchosen hlt)
        (fun a ha => (hs22_mem a).trans (hs16_out a ha.1))).conseq (fun _ _ h => h) (by omega) (by omega)

/-! ### 7. `sign_fors_tree_loop` (`signPhase3a` + `signPhase3b` + `signPhase4[0..17]`) -/

def SIGN_FORS_TREE_STEPS : Nat :=
  15 + 2 ^ (FORS_HEIGHT - 1) * SIGN_FORS_PAIR_STEPS + 7 + (14 + 19 * FORS_HEIGHT + 20 * (2 ^ FORS_HEIGHT - 1)) + 11
def SIGN_FORS_TREE_CYCS  : Nat :=
  15 + 2 ^ (FORS_HEIGHT - 1) * SIGN_FORS_PAIR_CYCS + 7 + (14 + 19 * FORS_HEIGHT + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ FORS_HEIGHT - 1)) + 11

set_option maxHeartbeats 1200000 in
theorem sign_fors_tree_loop (sk : SecretKey) (msg : Message)
    (dig : BitVec 256) (tree0 leaf0 : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) :
    ∀ (rem t : Nat) (_hrem : 0 < rem) (_hsum : t + rem = FORS_TREES)
      (roots sks : Fin FORS_TREES → Node) (auths : Fin FORS_TREES → Fin FORS_HEIGHT → Node)
      (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x118c + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES →
      s.getReg rS3 = BitVec.ofNat 64 tree0 →
      s.getReg rS4 = BitVec.ofNat 64 leaf0 →
      s.getReg rS5 = BitVec.ofNat 64 t →
      s.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * t) →
      s.getReg rS7 = nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) →
      s.getReg rS8 = nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) →
      s.getReg rS11 = BitVec.ofNat 64 (96 + 224 * t) →
      SignInputsMem sk msg s →
      (∀ i : Fin FORS_TREES, i.val < t →
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (roots i) ∧
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (roots i) ∧
        s.getMem (BitVec.ofNat 64 (96 + 224 * i.val)) = nodeLo (sks i) ∧
        s.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 8)) = nodeHi (sks i) ∧
        (∀ h : Fin FORS_HEIGHT,
          s.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val)) = nodeLo (auths i h) ∧
          s.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val + 8)) = nodeHi (auths i h))) →
      RunsP signImage s
        (forsTreesLoop tree0 leaf0 (fun i => digestForsIdx dig i.val) sk rem t roots sks auths)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x12b0 + 4 * 18) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
          s'.getReg rS3 = BitVec.ofNat 64 tree0 ∧
          s'.getReg rS4 = BitVec.ofNat 64 leaf0 ∧
          s'.getReg rS9 = s.getReg rS9 ∧
          s'.getReg rS11 = BitVec.ofNat 64 2112 ∧
          (∀ i : Fin FORS_TREES,
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (res.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (res.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * i.val)) = nodeLo (res.2.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 8)) = nodeHi (res.2.1 i) ∧
            (∀ h : Fin FORS_HEIGHT,
              s'.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val)) = nodeLo (res.2.2 i h) ∧
              s'.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val + 8)) = nodeHi (res.2.2 i h))) ∧
          MemAgree (fun a => OutsideSignScratch a ∧ Outside 96 2112 a) s s')
        (rem * SIGN_FORS_TREE_STEPS) (rem * SIGN_FORS_TREE_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro t _ hsum roots sks auths s hpc hgp hsp hs3 hs4 hs5 hs6 hs7 hs8 hs11 hsin hprev
    have ht_lt : t < FORS_TREES := by dsimp [FORS_TREES] at hsum ⊢; omega
    set target := digestForsIdx dig t
    have htgt : target < 2 ^ FORS_HEIGHT := digestForsIdx_lt dig t
    have hspec :
        forsTreesLoop tree0 leaf0 (fun i => digestForsIdx dig i.val) sk (k + 1) t roots sks auths =
        (forsPairsLoop tree0 leaf0 t target sk (2 ^ (FORS_HEIGHT - 1)) 0 (fun _ => 0) 0 >>= fun pres =>
          merkleReduce (qForsNode tree0 leaf0 t) FORS_HEIGHT 0 pres.1 target >>= fun mres =>
            forsTreesLoop tree0 leaf0 (fun i => digestForsIdx dig i.val) sk k (t + 1)
              (Function.update roots ⟨t, ht_lt⟩ mres.1)
              (Function.update sks ⟨t, ht_lt⟩ pres.2)
              (Function.update auths ⟨t, ht_lt⟩ mres.2)) := by
      conv_lhs => unfold forsTreesLoop
      rw [dif_pos ht_lt]
    rw [hspec]
    set tailS := 2 ^ (FORS_HEIGHT - 1) * SIGN_FORS_PAIR_STEPS + (7 + ((14 + 19 * FORS_HEIGHT + 20 * (2 ^ FORS_HEIGHT - 1)) + (11 + k * SIGN_FORS_TREE_STEPS)))
    set tailC := 2 ^ (FORS_HEIGHT - 1) * SIGN_FORS_PAIR_CYCS + (7 + ((14 + 19 * FORS_HEIGHT + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ FORS_HEIGHT - 1)) + (11 + k * SIGN_FORS_TREE_CYCS)))
    rw [show (k + 1) * SIGN_FORS_TREE_STEPS =
          (((((((((((((((tailS + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_FORS_TREE_STEPS, tailS]; omega,
        show (k + 1) * SIGN_FORS_TREE_CYCS =
          (((((((((((((((tailC + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_FORS_TREE_CYCS, tailC]; omega]
    -- `signPhase3a[0..14]` (15 steps) -> `0x11c8`!
    refine RunsP.step_alu codeAt_sign_p3a (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
    set a1 := execInstrBr s (.SLLI rS10 rS7 51#6)
    have ha1_pc : a1.pc = BitVec.ofNat 64 (0x118c + 4 * 1) := by simp only [a1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x118c 0 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 1) rfl ha1_pc (by decide) trivial (by decide) rfl ?_
    set a2 := execInstrBr a1 (.SRLI rS10 rS10 51#6)
    have ha2_pc : a2.pc = BitVec.ofNat 64 (0x118c + 4 * 2) := by simp only [a2, execInstrBr, ha1_pc, pc_setPC, bv64_add_4_mul 0x118c 1 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 2) rfl ha2_pc (by decide) trivial (by decide) rfl ?_
    set a3 := execInstrBr a2 (.SRLI rS7 rS7 13#6)
    have ha3_pc : a3.pc = BitVec.ofNat 64 (0x118c + 4 * 3) := by simp only [a3, execInstrBr, ha2_pc, pc_setPC, bv64_add_4_mul 0x118c 2 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 3) rfl ha3_pc (by decide) trivial (by decide) rfl ?_
    set a4 := execInstrBr a3 (.SLLI rT1 rS8 51#6)
    have ha4_pc : a4.pc = BitVec.ofNat 64 (0x118c + 4 * 4) := by simp only [a4, execInstrBr, ha3_pc, pc_setPC, bv64_add_4_mul 0x118c 3 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 4) rfl ha4_pc (by decide) trivial (by decide) rfl ?_
    set a5 := execInstrBr a4 (.OR rS7 rS7 rT1)
    have ha5_pc : a5.pc = BitVec.ofNat 64 (0x118c + 4 * 5) := by simp only [a5, execInstrBr, ha4_pc, pc_setPC, bv64_add_4_mul 0x118c 4 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 5) rfl ha5_pc (by decide) trivial (by decide) rfl ?_
    set a6 := execInstrBr a5 (.SRLI rS8 rS8 13#6)
    have ha6_pc : a6.pc = BitVec.ofNat 64 (0x118c + 4 * 6) := by simp only [a6, execInstrBr, ha5_pc, pc_setPC, bv64_add_4_mul 0x118c 5 (by decide)]
    have ha6_s10 : a6.getReg rS10 = BitVec.ofNat 64 target := by
      simp only [a6, a5, a4, a3, a2, a1, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rS8 ≠ rS10 by decide), reg_ne_get (show rS7 ≠ rS10 by decide),
        reg_ne_get (show rT1 ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
        hs7, show (51#6 : BitVec 6).toNat = 51 by decide]
      exact forsIdx_from_shift dig t ht_lt
    have ha6_s78 : a6.getReg rS7 = nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) ∧
        a6.getReg rS8 = nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      have hsh := shift128_step (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) 13 (by decide) (by decide)
      have hcomb : (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) >>> 13 =
          ((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1)) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show 13 * t + (13 + i) = 13 * (t + 1) + i by omega]
      rw [hcomb] at hsh
      constructor
      · simp only [a6, a5, a4, a3, a2, a1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
          reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS7 by decide),
          reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rS10 ≠ rS8 by decide),
          reg_ne_get (show rS10 ≠ rS7 by decide), hs7, hs8,
          show (13#6 : BitVec 6).toNat = 13 by decide, show (51#6 : BitVec 6).toNat = 51 by decide]
        exact hsh.1
      · simp only [a6, a5, a4, a3, a2, a1, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
          reg_ne_get (show rT1 ≠ rS8 by decide), reg_ne_get (show rS10 ≠ rS8 by decide),
          hs8, show (13#6 : BitVec 6).toNat = 13 by decide]
        exact hsh.2
    have ha6_reg : ∀ r, r ≠ rS7 → r ≠ rS8 → r ≠ rS10 → r ≠ rT1 → a6.getReg r = s.getReg r := fun r h1 h2 h3 h4 => by
      simp only [a6, a5, a4, a3, a2, a1, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h2.symm, reg_ne_get h1.symm, reg_ne_get h4.symm, reg_ne_get h3.symm]
    have ha6_mem : ∀ a, a6.getMem a = s.getMem a := fun a => by
      simp only [a6, a5, a4, a3, a2, a1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine RunsP.step_alu codeAt_sign_p3a (k := 6) rfl ha6_pc (by decide) trivial (by decide) rfl ?_
    set a7 := execInstrBr a6 (.ADDI rSp rSp (imm12 (-24)))
    have ha7_pc : a7.pc = BitVec.ofNat 64 (0x118c + 4 * 7) := by simp only [a7, execInstrBr, ha6_pc, pc_setPC, bv64_add_4_mul 0x118c 6 (by decide)]
    have ha7_sp : a7.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) := by
      simp only [a7, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rSp ≠ .x0 by decide),
        ha6_reg rSp (by decide) (by decide) (by decide) (by decide), hsp]
      rw [bv64_add_sext12 MEMORY_BYTES (-24) (by dsimp [MEMORY_BYTES]; omega) (by omega) (by omega)
            (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)]; rfl
    refine RunsP.step_sd codeAt_sign_p3a (k := 7) (addr := MEMORY_BYTES - 24) rfl ha7_pc (by decide)
      (by rw [ha7_sp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set a8 := (a7.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) (a7.getReg rS7)).setPC (a7.pc + 4)
    have ha8_pc : a8.pc = BitVec.ofNat 64 (0x118c + 4 * 8) := by simp only [a8, ha7_pc, pc_setPC, bv64_add_4_mul 0x118c 7 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3a (k := 8) (addr := MEMORY_BYTES - 16) rfl ha8_pc (by decide)
      (by simp only [a8, MachineState.getReg_setPC, getReg_setMem, ha7_sp, sext12_nat 8 (by decide),
            bv64_add_ofNat (MEMORY_BYTES - 24) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set a9 := (a8.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) (a8.getReg rS8)).setPC (a8.pc + 4)
    have ha9_pc : a9.pc = BitVec.ofNat 64 (0x118c + 4 * 9) := by simp only [a9, ha8_pc, pc_setPC, bv64_add_4_mul 0x118c 8 (by decide)]
    refine RunsP.step_sd codeAt_sign_p3a (k := 9) (addr := MEMORY_BYTES - 8) rfl ha9_pc (by decide)
      (by simp only [a9, a8, MachineState.getReg_setPC, getReg_setMem, ha7_sp, sext12_nat 16 (by decide),
            bv64_add_ofNat (MEMORY_BYTES - 24) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set a10 := (a9.setMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) (a9.getReg rS9)).setPC (a9.pc + 4)
    have ha10_pc : a10.pc = BitVec.ofNat 64 (0x118c + 4 * 10) := by simp only [a10, ha9_pc, pc_setPC, bv64_add_4_mul 0x118c 9 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 10) rfl ha10_pc (by decide) trivial (by decide) rfl ?_
    set a11 := execInstrBr a10 (.ADDI rS7 rZero (imm12 0))
    have ha11_pc : a11.pc = BitVec.ofNat 64 (0x118c + 4 * 11) := by simp only [a11, execInstrBr, ha10_pc, pc_setPC, bv64_add_4_mul 0x118c 10 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 11) rfl ha11_pc (by decide) trivial (by decide) rfl ?_
    set a12 := execInstrBr a11 (.LUI rS8 16#20)
    have ha12_pc : a12.pc = BitVec.ofNat 64 (0x118c + 4 * 12) := by simp only [a12, execInstrBr, ha11_pc, pc_setPC, bv64_add_4_mul 0x118c 11 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 12) rfl ha12_pc (by decide) trivial (by decide) rfl ?_
    set a13 := execInstrBr a12 (.SLLI rS9 rS5 9#6)
    have ha13_pc : a13.pc = BitVec.ofNat 64 (0x118c + 4 * 13) := by simp only [a13, execInstrBr, ha12_pc, pc_setPC, bv64_add_4_mul 0x118c 12 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 13) rfl ha13_pc (by decide) trivial (by decide) rfl ?_
    set a14 := execInstrBr a13 (.ADD rS9 rS9 rS4)
    have ha14_pc : a14.pc = BitVec.ofNat 64 (0x118c + 4 * 14) := by simp only [a14, execInstrBr, ha13_pc, pc_setPC, bv64_add_4_mul 0x118c 13 (by decide)]
    refine RunsP.step_alu codeAt_sign_p3a (k := 14) rfl ha14_pc (by decide) trivial (by decide) rfl ?_
    set a15 := execInstrBr a14 (.SLLI rS9 rS9 16#6)
    have ha15_pc : a15.pc = BitVec.ofNat 64 (0x11c8 + 4 * 0) := by
      simp only [a15, execInstrBr, ha14_pc, pc_setPC, bv64_add_4_mul 0x118c 14 (by decide)]
    have ha15_reg : ∀ r, r ≠ rSp → r ≠ rS7 → r ≠ rS8 → r ≠ rS9 → a15.getReg r = a6.getReg r := fun r h1 h2 h3 h4 => by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm]
    have ha15_sp : a15.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) := by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rS9 ≠ rSp by decide), reg_ne_get (show rS8 ≠ rSp by decide),
        reg_ne_get (show rS7 ≠ rSp by decide), ha7_sp]
    have ha15_s9 : a15.getReg rS9 = (BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) := by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rS9 ≠ .x0 by decide), reg_ne_get (show rS9 ≠ rS4 by decide),
        reg_ne_get (show rS8 ≠ rS4 by decide), reg_ne_get (show rS7 ≠ rS4 by decide),
        reg_ne_get (show rSp ≠ rS4 by decide), reg_ne_get (show rS8 ≠ rS5 by decide),
        reg_ne_get (show rS7 ≠ rS5 by decide), reg_ne_get (show rSp ≠ rS5 by decide),
        ha6_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5,
        ha6_reg rS4 (by decide) (by decide) (by decide) (by decide), hs4,
        show (9#6 : BitVec 6).toNat = 9 by decide, show (16#6 : BitVec 6).toNat = 16 by decide,
        bv64_shl_ofNat t 9 (by dsimp [FORS_TREES] at ht_lt; omega),
        bv64_add_ofNat (t * 2 ^ 9) leaf0 (by dsimp [FORS_TREES] at ht_lt; omega)]
      rfl
    have ha15_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (MEMORY_BYTES - 24) →
        a ≠ BitVec.ofNat 64 (MEMORY_BYTES - 16) → a ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) →
        a15.getMem a = s.getMem a := fun a h1 h2 h3 => by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1, ha6_mem]
    have hne_stk24_8 : BitVec.ofNat 64 (MEMORY_BYTES - 24) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) :=
      bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
    have hne_stk24_16 : BitVec.ofNat 64 (MEMORY_BYTES - 24) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 16) :=
      bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
    have hne_stk16_8 : BitVec.ofNat 64 (MEMORY_BYTES - 16) ≠ BitVec.ofNat 64 (MEMORY_BYTES - 8) :=
      bv64_ne_ofNat (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
    have ha15_stk0 : a15.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) =
        nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne_stk24_8, MachineState.getMem_setMem_ne hne_stk24_16,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_ne_get (show rSp ≠ rS7 by decide), ha6_s78.1]
    have ha15_stk1 : a15.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) =
        nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne_stk16_8,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rSp ≠ rS8 by decide), ha6_s78.2]
    have ha15_stk2 : a15.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) = s.getReg rS9 := by
      simp only [a15, a14, a13, a12, a11, a10, a9, a8, a7, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rSp ≠ rS9 by decide), ha6_reg rS9 (by decide) (by decide) (by decide) (by decide)]
    have ha15_out : MemAgree (fun a => Outside (MEMORY_BYTES - 256) MEMORY_BYTES a) s a15 := fun a ha => by
      have hne : ∀ d : Nat, 0 < d → d ≤ 24 → a ≠ BitVec.ofNat 64 (MEMORY_BYTES - d) := fun d hd0 hd he => by
        have h1 := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)] at h1
        dsimp [Outside, MEMORY_BYTES] at ha h1; omega
      exact ha15_mem_ne a (hne 24 (by decide) (by decide)) (hne 16 (by decide) (by decide)) (hne 8 (by decide) (by decide))
    -- Run `sign_fors_pair_loop`!
    have hfp := sign_fors_pair_loop sk msg tree0 leaf0 t target ht0 hl0 ht_lt htgt
      (2 ^ (FORS_HEIGHT - 1)) 0 (by decide) (by decide) (fun _ => 0) 0 a15 ha15_pc
      (by rw [ha15_reg rGp (by decide) (by decide) (by decide) (by decide), ha6_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
      (by rw [ha15_reg rS3 (by decide) (by decide) (by decide) (by decide), ha6_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3])
      (by simp only [a15, a14, a13, a12, a11, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS9 ≠ rS7 by decide), reg_ne_get (show rS8 ≠ rS7 by decide),
            reg_eq_get (show rS7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 0 (by decide)])
      (by simp only [a15, a14, a13, a12, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rS9 ≠ rS8 by decide), reg_eq_get (show rS8 ≠ .x0 by decide),
            lui_val 16 (by decide)])
      ha15_s9
      (by rw [ha15_reg rS10 (by decide) (by decide) (by decide) (by decide), ha6_s10])
      (by rw [ha15_reg rS11 (by decide) (by decide) (by decide) (by decide), ha6_reg rS11 (by decide) (by decide) (by decide) (by decide), hs11])
      (hsin.of_memAgree ha15_out (fun a ha => by dsimp [Outside, MEMORY_BYTES]; omega))
      (fun i hi => absurd hi (Nat.not_lt_zero i.val))
      (fun h => absurd h (Nat.not_lt_zero target))
    refine RunsP.bind hfp ?_
    intro pres sp hsp_post
    rcases hsp_post with ⟨hsp_pc, hsp_reg, hsp_leaves, hsp_sk0, hsp_sk1, hsp_agree⟩
    -- `signPhase4[0..6]` (7 steps) -> JAL subMerkleReduce (`0x175c`)
    set mrS := (14 + 19 * FORS_HEIGHT + 20 * (2 ^ FORS_HEIGHT - 1)) + (11 + k * SIGN_FORS_TREE_STEPS)
    set mrC := (14 + 19 * FORS_HEIGHT + (19 + ORACLE_QUERY_RISCV_CYCLES) * (2 ^ FORS_HEIGHT - 1)) + (11 + k * SIGN_FORS_TREE_CYCS)
    rw [show 7 + mrS = ((((((mrS + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 7 + mrC = ((((((mrC + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_alu codeAt_sign_p4 (k := 0) rfl hsp_pc (by decide) trivial (by decide) rfl ?_
    set b1 := execInstrBr sp (.ORI rA3 rS9 (imm12 7))
    have hb1_pc : b1.pc = BitVec.ofNat 64 (0x12b0 + 4 * 1) := by simp only [b1, execInstrBr, hsp_pc, pc_setPC, bv64_add_4_mul 0x12b0 0 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 1) rfl hb1_pc (by decide) trivial (by decide) rfl ?_
    set b2 := execInstrBr b1 (.ADDI rA4 rS3 (imm12 0))
    have hb2_pc : b2.pc = BitVec.ofNat 64 (0x12b0 + 4 * 2) := by simp only [b2, execInstrBr, hb1_pc, pc_setPC, bv64_add_4_mul 0x12b0 1 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 2) rfl hb2_pc (by decide) trivial (by decide) rfl ?_
    set b3 := execInstrBr b2 (.ADDI rA5 rZero (imm12 13))
    have hb3_pc : b3.pc = BitVec.ofNat 64 (0x12b0 + 4 * 3) := by simp only [b3, execInstrBr, hb2_pc, pc_setPC, bv64_add_4_mul 0x12b0 2 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 3) rfl hb3_pc (by decide) trivial (by decide) rfl ?_
    set b4 := execInstrBr b3 (.ADDI rA6 rS10 (imm12 0))
    have hb4_pc : b4.pc = BitVec.ofNat 64 (0x12b0 + 4 * 4) := by simp only [b4, execInstrBr, hb3_pc, pc_setPC, bv64_add_4_mul 0x12b0 3 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 4) rfl hb4_pc (by decide) trivial (by decide) rfl ?_
    set b5 := execInstrBr b4 (.ADDI rA7 rZero (imm12 8))
    have hb5_pc : b5.pc = BitVec.ofNat 64 (0x12b0 + 4 * 5) := by simp only [b5, execInstrBr, hb4_pc, pc_setPC, bv64_add_4_mul 0x12b0 4 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 5) rfl hb5_pc (by decide) trivial (by decide) rfl ?_
    set b6 := execInstrBr b5 (.ADDI rS2 rS11 (imm12 16))
    have hb6_pc : b6.pc = BitVec.ofNat 64 (0x12b0 + 4 * 6) := by simp only [b6, execInstrBr, hb5_pc, pc_setPC, bv64_add_4_mul 0x12b0 5 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 6) rfl hb6_pc (by decide)
      (supported_of_codeAt codeAt_sign_p4 (k := 6) rfl) (by decide) rfl ?_
    set b7_call := execInstrBr b6 (.JAL rRa (imm21 1172))
    have hb7c_pc : b7_call.pc = BitVec.ofNat 64 0x175c := by
      simp only [b7_call, execInstrBr, pc_setPC, hb6_pc]
      rw [bv64_add_sext21 (0x12b0 + 4 * 6) 1172 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hb7c_reg : ∀ r, r ≠ rRa → r ≠ rS2 → r ≠ rA7 → r ≠ rA6 → r ≠ rA5 → r ≠ rA4 → r ≠ rA3 →
        b7_call.getReg r = sp.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 => by
      simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm, reg_ne_get h4.symm,
        reg_ne_get h5.symm, reg_ne_get h6.symm, reg_ne_get h7.symm]
    have hb7c_mem : ∀ a, b7_call.getMem a = sp.getMem a := fun a => by
      simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hmr := subMerkleReduce_runs (retPC := 0x12b0 + 4 * 7) (tree := tree0) (H := FORS_HEIGHT)
      (target := target) (hShift := 8) (authPtr := 96 + 224 * t + 16)
      (baseHdr := (BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| BitVec.ofNat 64 7)
      (nodes := pres.1) codeAt_sign_merkleReduce (by decide) (by decide) (by decide) ht0 htgt
      (by decide) (by decide) (by decide) (by omega)
      (Or.inr fun j hj => ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES, FORS_HEIGHT] at ht_lt hj; omega,
                             by dsimp [Outside, MERKLE_BUF_BASE, FORS_TREES, FORS_HEIGHT] at ht_lt hj ⊢; omega⟩,
                            ⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES, FORS_HEIGHT] at ht_lt hj; omega,
                             by dsimp [Outside, MERKLE_BUF_BASE, FORS_TREES, FORS_HEIGHT] at ht_lt hj ⊢; omega⟩,
                            by dsimp [MEMORY_BYTES, FORS_TREES, FORS_HEIGHT] at ht_lt ⊢; omega⟩)
      (qForsNode_hdr_bridge tree0 leaf0 t ht0 hl0 ht_lt) hb7c_pc
      (by rw [hb7c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hsp_reg rGp (by simp), ha15_reg rGp (by decide) (by decide) (by decide) (by decide),
            ha6_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
      (by simp only [b7_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hb6_pc, bv64_add_4_mul 0x12b0 6 (by decide)])
      (by simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA3 by decide), reg_ne_get (show rS2 ≠ rA3 by decide),
            reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
            reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
            reg_eq_get (show rA3 ≠ .x0 by decide), hsp_reg rS9 (by simp), ha15_s9, sext12_nat 7 (by decide)])
      (by simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA4 by decide), reg_ne_get (show rS2 ≠ rA4 by decide),
            reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
            reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
            reg_ne_get (show rA3 ≠ rS3 by decide), hsp_reg rS3 (by simp),
            ha15_reg rS3 (by decide) (by decide) (by decide) (by decide),
            ha6_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3, sext12_nat 0 (by decide), BitVec.add_zero])
      (by simp only [b7_call, b6, b5, b4, b3, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rS2 ≠ rA5 by decide),
            reg_ne_get (show rA7 ≠ rA5 by decide), reg_ne_get (show rA6 ≠ rA5 by decide),
            reg_eq_get (show rA5 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 13 (by decide)]; rfl)
      (by simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
            reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
            reg_ne_get (show rA5 ≠ rS10 by decide), reg_ne_get (show rA4 ≠ rS10 by decide),
            reg_ne_get (show rA3 ≠ rS10 by decide), hsp_reg rS10 (by simp),
            ha15_reg rS10 (by decide) (by decide) (by decide) (by decide), ha6_s10, sext12_nat 0 (by decide), BitVec.add_zero])
      (by simp only [b7_call, b6, b5, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA7 by decide), reg_ne_get (show rS2 ≠ rA7 by decide),
            reg_eq_get (show rA7 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 8 (by decide)])
      (by simp only [b7_call, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
            reg_ne_get (show rA7 ≠ rS11 by decide), reg_ne_get (show rA6 ≠ rS11 by decide),
            reg_ne_get (show rA5 ≠ rS11 by decide), reg_ne_get (show rA4 ≠ rS11 by decide),
            reg_ne_get (show rA3 ≠ rS11 by decide), hsp_reg rS11 (by simp),
            ha15_reg rS11 (by decide) (by decide) (by decide) (by decide),
            ha6_reg rS11 (by decide) (by decide) (by decide) (by decide), hs11,
            sext12_nat 16 (by decide), bv64_add_ofNat (96 + 224 * t) 16 (by dsimp [FORS_TREES] at ht_lt; omega)])
      (fun i => by rw [hb7c_mem, hb7c_mem]; exact hsp_leaves i)
    refine RunsP.bind hmr ?_
    intro mres b7 hb7
    rcases hb7 with ⟨hb7_pc, hb7_s0, hb7_s1, hb7_s2, hb7_auth, hb7_reg, hb7_agree⟩
    have hb7_reg_s : ∀ r, r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS6 → b7.getReg r = s.getReg r := fun r hr => by
      rw [hb7_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          hb7c_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          hsp_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp),
          ha15_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          ha6_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
            (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)]
    have hb7_sp : b7.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) := by
      rw [hb7_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hb7c_reg rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hsp_reg rSp (by simp), ha15_sp]
    have hb7_s6 : b7.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * t) := by rw [hb7_reg_s rS6 (by simp), hs6]
    have hb7_s2_eq : b7.getReg rS2 = BitVec.ofNat 64 (96 + 224 * (t + 1)) := by
      rw [hb7_s2, if_neg (by omega)]; exact congrArg (BitVec.ofNat 64) (by dsimp [FORS_HEIGHT]; omega)
    have hb7_out_a15 : MemAgree (fun a => OutsideScratchMerkle a ∧ Outside (96 + 224 * t) (96 + 224 * (t + 1)) a) a15 b7 := fun a ha => by
      have ha_mr : OutsideScratchMerkle a.toNat ∧
          (96 + 224 * t + 16 = 0 ∨ Outside (96 + 224 * t + 16) (96 + 224 * t + 16 + 16 * FORS_HEIGHT) a.toNat) :=
        ⟨ha.1, Or.inr (by have := ha.2; dsimp [Outside, FORS_HEIGHT] at this ⊢; omega)⟩
      have ha_fp : OutsideScratchMerkle a.toNat ∧ Outside (96 + 224 * t) (96 + 224 * t + 16) a.toNat :=
        ⟨ha.1, by have := ha.2; dsimp [Outside] at this ⊢; omega⟩
      rw [hb7_agree a ha_mr, hb7c_mem, hsp_agree a ha_fp]
    -- `signPhase4[7..17]` (11 steps): s11=s2, store root at s6, s6+=16, pop s7,s8,s9, sp+=24, s5+=1, BNE 9
    set nS := k * SIGN_FORS_TREE_STEPS
    set nC := k * SIGN_FORS_TREE_CYCS
    rw [show 11 + nS = ((((((((((nS + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 11 + nC = ((((((((((nC + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_alu codeAt_sign_p4 (k := 7) rfl hb7_pc (by decide) trivial (by decide) rfl ?_
    set b8 := execInstrBr b7 (.ADDI rS11 rS2 (imm12 0))
    have hb8_pc : b8.pc = BitVec.ofNat 64 (0x12b0 + 4 * 8) := by simp only [b8, execInstrBr, hb7_pc, pc_setPC, bv64_add_4_mul 0x12b0 7 (by decide)]
    refine RunsP.step_sd codeAt_sign_p4 (k := 8) (addr := 0x2410 + 16 * t) rfl hb8_pc (by decide)
      (by simp only [b8, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS6 by decide), hb7_s6,
            sext12_nat 0 (by decide), bv64_add_ofNat (0x2410 + 16 * t) 0 (by dsimp [FORS_TREES] at ht_lt; omega), Nat.add_zero])
      (by omega) (by dsimp [MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega) ?_
    set b9 := (b8.setMem (BitVec.ofNat 64 (0x2410 + 16 * t)) (b8.getReg rS0)).setPC (b8.pc + 4)
    have hb9_pc : b9.pc = BitVec.ofNat 64 (0x12b0 + 4 * 9) := by simp only [b9, hb8_pc, pc_setPC, bv64_add_4_mul 0x12b0 8 (by decide)]
    refine RunsP.step_sd codeAt_sign_p4 (k := 9) (addr := 0x2410 + 16 * t + 8) rfl hb9_pc (by decide)
      (by simp only [b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rS11 ≠ rS6 by decide),
            hb7_s6, sext12_nat 8 (by decide), bv64_add_ofNat (0x2410 + 16 * t) 8 (by dsimp [FORS_TREES] at ht_lt; omega)])
      (by omega) (by dsimp [MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega) ?_
    set b10 := (b9.setMem (BitVec.ofNat 64 (0x2410 + 16 * t + 8)) (b9.getReg rS1)).setPC (b9.pc + 4)
    have hb10_pc : b10.pc = BitVec.ofNat 64 (0x12b0 + 4 * 10) := by simp only [b10, hb9_pc, pc_setPC, bv64_add_4_mul 0x12b0 9 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 10) rfl hb10_pc (by decide) trivial (by decide) rfl ?_
    set b11 := execInstrBr b10 (.ADDI rS6 rS6 (imm12 16))
    have hb11_pc : b11.pc = BitVec.ofNat 64 (0x12b0 + 4 * 11) := by simp only [b11, execInstrBr, hb10_pc, pc_setPC, bv64_add_4_mul 0x12b0 10 (by decide)]
    refine RunsP.step_ld codeAt_sign_p4 (k := 11) (addr := MEMORY_BYTES - 24) rfl hb11_pc (by decide)
      (by simp only [b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rS11 ≠ rSp by decide), hb7_sp,
            sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set b12 := (b11.setReg rS7 (b11.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)))).setPC (b11.pc + 4)
    have hb12_pc : b12.pc = BitVec.ofNat 64 (0x12b0 + 4 * 12) := by simp only [b12, hb11_pc, pc_setPC, bv64_add_4_mul 0x12b0 11 (by decide)]
    refine RunsP.step_ld codeAt_sign_p4 (k := 12) (addr := MEMORY_BYTES - 16) rfl hb12_pc (by decide)
      (by simp only [b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS7 ≠ rSp by decide), reg_ne_get (show rS6 ≠ rSp by decide),
            reg_ne_get (show rS11 ≠ rSp by decide), hb7_sp, sext12_nat 8 (by decide),
            bv64_add_ofNat (MEMORY_BYTES - 24) 8 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set b13 := (b12.setReg rS8 (b12.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)))).setPC (b12.pc + 4)
    have hb13_pc : b13.pc = BitVec.ofNat 64 (0x12b0 + 4 * 13) := by simp only [b13, hb12_pc, pc_setPC, bv64_add_4_mul 0x12b0 12 (by decide)]
    refine RunsP.step_ld codeAt_sign_p4 (k := 13) (addr := MEMORY_BYTES - 8) rfl hb13_pc (by decide)
      (by simp only [b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
            reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rS11 ≠ rSp by decide), hb7_sp,
            sext12_nat 16 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set b14 := (b13.setReg rS9 (b13.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)))).setPC (b13.pc + 4)
    have hb14_pc : b14.pc = BitVec.ofNat 64 (0x12b0 + 4 * 14) := by simp only [b14, hb13_pc, pc_setPC, bv64_add_4_mul 0x12b0 13 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 14) rfl hb14_pc (by decide) trivial (by decide) rfl ?_
    set b15 := execInstrBr b14 (.ADDI rSp rSp (imm12 24))
    have hb15_pc : b15.pc = BitVec.ofNat 64 (0x12b0 + 4 * 15) := by simp only [b15, execInstrBr, hb14_pc, pc_setPC, bv64_add_4_mul 0x12b0 14 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 15) rfl hb15_pc (by decide) trivial (by decide) rfl ?_
    set b16 := execInstrBr b15 (.ADDI rS5 rS5 (imm12 1))
    have hb16_pc : b16.pc = BitVec.ofNat 64 (0x12b0 + 4 * 16) := by simp only [b16, execInstrBr, hb15_pc, pc_setPC, bv64_add_4_mul 0x12b0 15 (by decide)]
    refine RunsP.step_alu codeAt_sign_p4 (k := 16) rfl hb16_pc (by decide) trivial (by decide) rfl ?_
    set b17 := execInstrBr b16 (.ADDI rT1 rZero (imm12 9))
    have hb17_pc : b17.pc = BitVec.ofNat 64 (0x12b0 + 4 * 17) := by simp only [b17, execInstrBr, hb16_pc, pc_setPC, bv64_add_4_mul 0x12b0 16 (by decide)]
    have hb17_s5 : b17.getReg rS5 = BitVec.ofNat 64 (t + 1) := by
      simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide),
        reg_ne_get (show rSp ≠ rS5 by decide), reg_ne_get (show rS9 ≠ rS5 by decide),
        reg_ne_get (show rS8 ≠ rS5 by decide), reg_ne_get (show rS7 ≠ rS5 by decide),
        reg_ne_get (show rS6 ≠ rS5 by decide), reg_ne_get (show rS11 ≠ rS5 by decide),
        hb7_reg_s rS5 (by simp), hs5, sext12_nat 1 (by decide), bv64_add_ofNat t 1 (by dsimp [FORS_TREES] at ht_lt; omega)]
    have hb17_t1 : b17.getReg rT1 = BitVec.ofNat 64 9 := by
      simp only [b17, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        getReg_x0, bv64_zero_imm12 9 (by decide)]
    have hb17_reg_s : ∀ r, r = rGp ∨ r = rS3 ∨ r = rS4 → b17.getReg r = s.getReg r := fun r hr => by
      simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rT1 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS5 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rSp ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS9 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS8 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS7 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS6 ≠ r),
        reg_ne_get (by rcases hr with rfl|rfl|rfl <;> decide : rS11 ≠ r)]
      exact hb7_reg_s r (by rcases hr with rfl|rfl|rfl <;> simp)
    have hb17_sp : b17.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES := by
      simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rSp by decide), reg_ne_get (show rS5 ≠ rSp by decide),
        reg_eq_get (show rSp ≠ .x0 by decide), reg_ne_get (show rS9 ≠ rSp by decide),
        reg_ne_get (show rS8 ≠ rSp by decide), reg_ne_get (show rS7 ≠ rSp by decide),
        reg_ne_get (show rS6 ≠ rSp by decide), reg_ne_get (show rS11 ≠ rSp by decide),
        hb7_sp, sext12_nat 24 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 24 (by dsimp [MEMORY_BYTES]; omega)]
      rfl
    have hb17_s11 : b17.getReg rS11 = BitVec.ofNat 64 (96 + 224 * (t + 1)) := by
      simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rS11 by decide), reg_ne_get (show rS5 ≠ rS11 by decide),
        reg_ne_get (show rSp ≠ rS11 by decide), reg_ne_get (show rS9 ≠ rS11 by decide),
        reg_ne_get (show rS8 ≠ rS11 by decide), reg_ne_get (show rS7 ≠ rS11 by decide),
        reg_ne_get (show rS6 ≠ rS11 by decide), reg_eq_get (show rS11 ≠ .x0 by decide),
        hb7_s2_eq, sext12_nat 0 (by decide), BitVec.add_zero]
    have hstk_b11 : ∀ d : Nat, d ≤ 24 → b11.getMem (BitVec.ofNat 64 (MEMORY_BYTES - d)) = a15.getMem (BitVec.ofNat 64 (MEMORY_BYTES - d)) := fun d hd => by
      have hne_r1 : BitVec.ofNat 64 (MEMORY_BYTES - d) ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) :=
        bv64_ne_ofNat (by dsimp [MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
      have hne_r0 : BitVec.ofNat 64 (MEMORY_BYTES - d) ≠ BitVec.ofNat 64 (0x2410 + 16 * t) :=
        bv64_ne_ofNat (by dsimp [MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
      simp only [b11, b10, b9, b8, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne_r1, MachineState.getMem_setMem_ne hne_r0]
      exact hb7_out_a15 _ (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)]
        exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [MEMORY_BYTES]; omega,
                by dsimp [Outside, MERKLE_BUF_BASE, MEMORY_BYTES]; omega⟩,
               by dsimp [Outside, MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega⟩)
    have hb17_s9 : b17.getReg rS9 = s.getReg rS9 := by
      simp only [b17, b16, b15, b14, b13, b12, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT1 ≠ rS9 by decide), reg_ne_get (show rS5 ≠ rS9 by decide),
        reg_ne_get (show rSp ≠ rS9 by decide), reg_eq_get (show rS9 ≠ .x0 by decide),
        MachineState.getMem_setPC, MachineState.getMem_setReg, hstk_b11 8 (by decide), ha15_stk2]
    have hb17_s7 : b17.getReg rS7 = nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      simp only [b17, b16, b15, b14, b13, b12, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT1 ≠ rS7 by decide), reg_ne_get (show rS5 ≠ rS7 by decide),
        reg_ne_get (show rSp ≠ rS7 by decide), reg_ne_get (show rS9 ≠ rS7 by decide),
        reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
        hstk_b11 24 (by decide), ha15_stk0]
    have hb17_s8 : b17.getReg rS8 = nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      simp only [b17, b16, b15, b14, b13, b12, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rT1 ≠ rS8 by decide), reg_ne_get (show rS5 ≠ rS8 by decide),
        reg_ne_get (show rSp ≠ rS8 by decide), reg_ne_get (show rS9 ≠ rS8 by decide),
        reg_eq_get (show rS8 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
        hstk_b11 16 (by decide), ha15_stk1]
    have hb17_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (0x2410 + 16 * t) → a ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) →
        b17.getMem a = b7.getMem a := fun a h1 h2 => by
      simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
    have hb17_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside 96 2112 a) s b17 := fun a ha => by
      have hne0 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * t) := fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)] at this
        have := ha.1.2.1; dsimp [Outside] at this; dsimp [FORS_TREES] at ht_lt; omega
      have hne1 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) := fun h => by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)] at this
        have := ha.1.2.1; dsimp [Outside] at this; dsimp [FORS_TREES] at ht_lt; omega
      rw [hb17_mem_ne a hne0 hne1,
          hb7_out_a15 a ⟨⟨ha.1.1, ha.1.2.2.1⟩, by have := ha.2; dsimp [Outside, FORS_TREES] at this ht_lt ⊢; omega⟩,
          ha15_out a ha.1.2.2.2]
    have hprev_next : ∀ i : Fin FORS_TREES, i.val < t + 1 →
        b17.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (Function.update roots ⟨t, ht_lt⟩ mres.1 i) ∧
        b17.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (Function.update roots ⟨t, ht_lt⟩ mres.1 i) ∧
        b17.getMem (BitVec.ofNat 64 (96 + 224 * i.val)) = nodeLo (Function.update sks ⟨t, ht_lt⟩ pres.2 i) ∧
        b17.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 8)) = nodeHi (Function.update sks ⟨t, ht_lt⟩ pres.2 i) ∧
        (∀ h : Fin FORS_HEIGHT,
          b17.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val)) = nodeLo (Function.update auths ⟨t, ht_lt⟩ mres.2 i h) ∧
          b17.getMem (BitVec.ofNat 64 (96 + 224 * i.val + 16 + 16 * h.val + 8)) = nodeHi (Function.update auths ⟨t, ht_lt⟩ mres.2 i h)) := by
      intro i hi
      by_cases heq : i.val = t
      · have hf : i = ⟨t, ht_lt⟩ := Fin.ext heq; subst hf; simp only [Function.update_self]
        have hne_rt : BitVec.ofNat 64 (0x2410 + 16 * t) ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        have hlt_mr : ∀ m : Nat, m < 0x2000 → b17.getMem (BitVec.ofNat 64 m) = b7.getMem (BitVec.ofNat 64 m) := fun m hm =>
          hb17_mem_ne _ (bv64_ne_ofNat (by omega) (by omega) (by dsimp [FORS_TREES] at ht_lt; omega))
            (bv64_ne_ofNat (by omega) (by omega) (by dsimp [FORS_TREES] at ht_lt; omega))
        have hsk_mr : ∀ m : Nat, 96 + 224 * t ≤ m → m < 96 + 224 * t + 16 →
            b7.getMem (BitVec.ofNat 64 m) = sp.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
          rw [hb7_agree _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]
                exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES] at ht_lt; omega,
                        by dsimp [Outside, MERKLE_BUF_BASE, FORS_TREES] at ht_lt ⊢; omega⟩,
                       Or.inr (by dsimp [Outside]; omega)⟩), hb7c_mem]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getMem_setPC,
            MachineState.getMem_setReg, MachineState.getMem_setMem_ne hne_rt, MachineState.getMem_setMem_eq,
            MachineState.getReg_setPC, reg_ne_get (show rS11 ≠ rS0 by decide), hb7_s0]
        · simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getMem_setPC,
            MachineState.getMem_setReg, MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS11 ≠ rS1 by decide), hb7_s1]
        · rw [hlt_mr _ (by dsimp [FORS_TREES] at ht_lt; omega), hsk_mr _ (by omega) (by omega), hsp_sk0]
        · rw [hlt_mr _ (by dsimp [FORS_TREES] at ht_lt; omega), hsk_mr _ (by omega) (by omega), hsp_sk1]
        · intro h
          have hh := h.isLt; dsimp [FORS_HEIGHT] at hh
          rw [hlt_mr _ (by dsimp [FORS_TREES] at ht_lt; omega), hlt_mr _ (by dsimp [FORS_TREES] at ht_lt; omega)]
          exact hb7_auth (by omega) h
      · have hne : i ≠ ⟨t, ht_lt⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hilt : i.val < t := by omega
        have hp := hprev i hilt
        have hpres_low : ∀ m : Nat, m < 96 + 224 * t → b17.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m hm => by
          rw [hb17_mem_ne _ (bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega))
                (bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)),
              hb7_out_a15 _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]
                exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES] at ht_lt; omega,
                        by dsimp [Outside, MERKLE_BUF_BASE, FORS_TREES] at ht_lt ⊢; omega⟩,
                       by dsimp [Outside]; omega⟩),
              ha15_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]; dsimp [Outside, MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega)]
        have hpres_rt : ∀ m : Nat, 0x2410 ≤ m → m < 0x2410 + 16 * t → b17.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
          rw [hb17_mem_ne _ (bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega))
                (bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)),
              hb7_out_a15 _ (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]
                exact ⟨⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                        by dsimp [Outside, MERKLE_BUF_BASE, FORS_TREES] at ht_lt ⊢; omega⟩,
                       by dsimp [Outside, FORS_TREES] at ht_lt ⊢; omega⟩),
              ha15_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]; dsimp [Outside, MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega)]
        refine ⟨by rw [hpres_rt _ (by omega) (by omega)]; exact hp.1,
                by rw [hpres_rt _ (by omega) (by omega)]; exact hp.2.1,
                by rw [hpres_low _ (by omega)]; exact hp.2.2.1,
                by rw [hpres_low _ (by omega)]; exact hp.2.2.2.1,
                fun h => by
                  have hh := h.isLt; dsimp [FORS_HEIGHT] at hh
                  rw [hpres_low _ (by omega), hpres_low _ (by omega)]
                  exact hp.2.2.2.2 h⟩
    refine RunsP.step_alu codeAt_sign_p4 (k := 17) rfl hb17_pc (by decide)
      (supported_of_codeAt codeAt_sign_p4 (k := 17) rfl) (by decide) rfl ?_
    set b18 := execInstrBr b17 (.BNE rS5 rT1 (imm13 (-360)))
    cases k with
    | zero =>
      have ht9 : t + 1 = 9 := by dsimp [FORS_TREES] at hsum; omega
      have hbne : (BitVec.ofNat 64 (t + 1) != BitVec.ofNat 64 9) = false := by rw [ht9]; decide
      have hb18_pc : b18.pc = BitVec.ofNat 64 (0x12b0 + 4 * 18) := by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hb17_pc, bv64_add_4_mul 0x12b0 17 (by decide)]
      have hb18_reg : ∀ r, b18.getReg r = b17.getReg r := fun r => by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hb18_mem : ∀ a, b18.getMem a = b17.getMem a := fun a => by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      simp only [forsTreesLoop, Nat.zero_mul]
      refine RunsP.ret ⟨hb18_pc,
        by rw [hb18_reg, hb17_reg_s rGp (by simp), hgp],
        by rw [hb18_reg, hb17_sp],
        by rw [hb18_reg, hb17_reg_s rS3 (by simp), hs3],
        by rw [hb18_reg, hb17_reg_s rS4 (by simp), hs4],
        by rw [hb18_reg, hb17_s9],
        by rw [hb18_reg, hb17_s11]; exact congrArg (BitVec.ofNat 64) (by omega),
        fun i => by
          have hi := i.isLt; dsimp [FORS_TREES] at hi
          have hpn := hprev_next i (by omega)
          exact ⟨by rw [hb18_mem]; exact hpn.1, by rw [hb18_mem]; exact hpn.2.1,
                 by rw [hb18_mem]; exact hpn.2.2.1, by rw [hb18_mem]; exact hpn.2.2.2.1,
                 fun h => by rw [hb18_mem, hb18_mem]; exact hpn.2.2.2.2 h⟩,
        fun a ha => (hb18_mem a).trans (hb17_out a ha)⟩
    | succ k' =>
      have hbne : (BitVec.ofNat 64 (t + 1) != BitVec.ofNat 64 9) = true := by
        rw [bv64_bne_iff (t + 1) 9 (by dsimp [FORS_TREES] at hsum; omega) (by decide)]; simp; dsimp [FORS_TREES] at hsum; omega
      have hb18_pc : b18.pc = BitVec.ofNat 64 (0x118c + 4 * 0) := by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, ↓reduceIte, pc_setPC, hb17_pc]
        rw [bv64_add_sext13 (0x12b0 + 4 * 17) (-360) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hb18_reg : ∀ r, b18.getReg r = b17.getReg r := fun r => by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hb18_mem : ∀ a, b18.getMem a = b17.getMem a := fun a => by
        simp only [b18, execInstrBr, hb17_s5, hb17_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
      have hb18_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside 96 2112 a) s b18 :=
        fun a ha => (hb18_mem a).trans (hb17_out a ha)
      have hrec := ih (t + 1) (Nat.succ_pos k') (by omega)
        (Function.update roots ⟨t, ht_lt⟩ mres.1) (Function.update sks ⟨t, ht_lt⟩ pres.2)
        (Function.update auths ⟨t, ht_lt⟩ mres.2) b18 hb18_pc
        (by rw [hb18_reg, hb17_reg_s rGp (by simp), hgp])
        (by rw [hb18_reg, hb17_sp])
        (by rw [hb18_reg, hb17_reg_s rS3 (by simp), hs3])
        (by rw [hb18_reg, hb17_reg_s rS4 (by simp), hs4])
        (by rw [hb18_reg, hb17_s5])
        (by rw [hb18_reg]
            simp only [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rT1 ≠ rS6 by decide), reg_ne_get (show rS5 ≠ rS6 by decide),
              reg_ne_get (show rSp ≠ rS6 by decide), reg_ne_get (show rS9 ≠ rS6 by decide),
              reg_ne_get (show rS8 ≠ rS6 by decide), reg_ne_get (show rS7 ≠ rS6 by decide),
              reg_eq_get (show rS6 ≠ .x0 by decide), reg_ne_get (show rS11 ≠ rS6 by decide),
              hb7_s6, sext12_nat 16 (by decide), bv64_add_ofNat (0x2410 + 16 * t) 16 (by dsimp [FORS_TREES] at ht_lt; omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hb18_reg, hb17_s7])
        (by rw [hb18_reg, hb17_s8])
        (by rw [hb18_reg, hb17_s11])
        (hsin.of_memAgree hb18_out (fun a ha => ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega⟩))
        (fun i hi => by
          have hpn := hprev_next i hi
          exact ⟨by rw [hb18_mem]; exact hpn.1, by rw [hb18_mem]; exact hpn.2.1,
                 by rw [hb18_mem]; exact hpn.2.2.1, by rw [hb18_mem]; exact hpn.2.2.2.1,
                 fun h => by rw [hb18_mem, hb18_mem]; exact hpn.2.2.2.2 h⟩)
      refine hrec.conseq_post fun res s' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        ⟨h1, h2, h3, h4, h5, by rw [h6, hb18_reg, hb17_s9], h7, h8, hb18_out.trans h9⟩

/-! ### 8. `sign_xmss_leaves_loop` (`signPhase5[27..37]`, base `0x1340`) -/

def SIGN_XMSS_LEAF_STEPS : Nat := 5 + WLG_MAX_STEPS + 6
def SIGN_XMSS_LEAF_CYCS  : Nat := 5 + WLG_MAX_CYCS + 6

set_option maxHeartbeats 1200000 in
theorem sign_xmss_leaves_loop (sk : SecretKey) (msg : Message)
    (l tree targetLeaf : Nat) (hl : l < 4) (htree : tree < 2 ^ 64) (htgt : targetLeaf < 512)
    (d : Node) (posSave : Word) :
    ∀ (rem idx : Nat) (_hrem : 0 < rem) (_hsum : idx + rem = 2 ^ layerHp l)
      (leaves : Fin (2 ^ layerHp l) → Node) (wsig : Fin WOTS_LEN → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1340 + 4 * 27) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) →
      s.getReg rS3 = BitVec.ofNat 64 l →
      s.getReg rS4 = BitVec.ofNat 64 tree →
      s.getReg rS5 = BitVec.ofNat 64 idx →
      s.getReg rS7 = nodeLo d →
      s.getReg rS8 = nodeHi d →
      s.getReg rS10 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
      s.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) = BitVec.ofNat 64 targetLeaf →
      s.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) = posSave →
      s.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) = BitVec.ofNat 64 (2112 + 480 * l) →
      SignInputsMem sk msg s →
      (∀ i : Fin (2 ^ layerHp l), i.val < idx →
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (leaves i) ∧
        s.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (leaves i)) →
      (targetLeaf < idx → ∀ j : Fin WOTS_LEN,
        s.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val)) = nodeLo (wsig j) ∧
        s.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val + 8)) = nodeHi (wsig j)) →
      RunsP signImage s
        (xmssLeavesLoop l tree targetLeaf d sk rem idx leaves wsig)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x1340 + 4 * 38) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) ∧
          s'.getReg rS3 = BitVec.ofNat 64 l ∧
          s'.getReg rS4 = BitVec.ofNat 64 tree ∧
          s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) = BitVec.ofNat 64 targetLeaf ∧
          s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) = posSave ∧
          s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) = BitVec.ofNat 64 (2112 + 480 * l) ∧
          (∀ i : Fin (2 ^ layerHp l),
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
          (∀ j : Fin WOTS_LEN,
            s'.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val)) = nodeLo (res.2 j) ∧
            s'.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val + 8)) = nodeHi (res.2 j)) ∧
          MemAgree (fun a => OutsideSignScratch a ∧ Outside (2112 + 480 * l) (2112 + 480 * l + 336) a) s s')
        (rem * SIGN_XMSS_LEAF_STEPS) (rem * SIGN_XMSS_LEAF_CYCS) := by
  have hhp : layerHp l = 9 := by unfold layerHp; rw [if_neg (by omega)]
  have hpow : 2 ^ layerHp l = 512 := by rw [hhp]; decide
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro idx _ hsum leaves wsig s hpc hgp hsp hs3 hs4 hs5 hs7 hs8 hs10 hst0 hst1 hst2 hsin hleaves hwsig
    have hi_lt : idx < 2 ^ layerHp l := by omega
    have hi512 : idx < 512 := by omega
    have hspec :
        xmssLeavesLoop l tree targetLeaf d sk (k + 1) idx leaves wsig =
        (wotsLeafGen l tree idx sk (if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0) >>= fun wres =>
          xmssLeavesLoop l tree targetLeaf d sk k (idx + 1)
            (Function.update leaves ⟨idx, hi_lt⟩ wres.1)
            (if idx = targetLeaf then wres.2 else wsig)) := by
      conv_lhs => unfold xmssLeavesLoop
      rw [dif_pos hi_lt]
    rw [hspec]
    -- Factor out common continuation from `[31]` (`JAL subWotsLeafGen`)!
    have hfrom31 : ∀ (capPtr : Nat) (s31 : MachineState),
        capPtr = (if idx = targetLeaf then 2112 + 480 * l else 0) →
        s31.pc = BitVec.ofNat 64 (0x1340 + 4 * 31) →
        s31.getReg rS6 = BitVec.ofNat 64 capPtr →
        (∀ r, r ≠ rT1 → r ≠ rS6 → s31.getReg r = s.getReg r) →
        (∀ a, s31.getMem a = s.getMem a) →
        RunsP signImage s31
          (wotsLeafGen l tree idx sk (if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0) >>= fun wres =>
            xmssLeavesLoop l tree targetLeaf d sk k (idx + 1)
              (Function.update leaves ⟨idx, hi_lt⟩ wres.1)
              (if idx = targetLeaf then wres.2 else wsig))
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 (0x1340 + 4 * 38) ∧
            s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
            s'.getReg rSp = BitVec.ofNat 64 (MEMORY_BYTES - 24) ∧
            s'.getReg rS3 = BitVec.ofNat 64 l ∧
            s'.getReg rS4 = BitVec.ofNat 64 tree ∧
            s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)) = BitVec.ofNat 64 targetLeaf ∧
            s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 16)) = posSave ∧
            s'.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)) = BitVec.ofNat 64 (2112 + 480 * l) ∧
            (∀ i : Fin (2 ^ layerHp l),
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (res.1 i) ∧
              s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (res.1 i)) ∧
            (∀ j : Fin WOTS_LEN,
              s'.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val)) = nodeLo (res.2 j) ∧
              s'.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val + 8)) = nodeHi (res.2 j)) ∧
            MemAgree (fun a => OutsideSignScratch a ∧ Outside (2112 + 480 * l) (2112 + 480 * l + 336) a) s s')
          (1 + WLG_MAX_STEPS + 6 + k * SIGN_XMSS_LEAF_STEPS)
          (1 + WLG_MAX_CYCS + 6 + k * SIGN_XMSS_LEAF_CYCS) := by
      intro capPtr s31 hcap_eq hs31_pc hs31_s6 hs31_reg hs31_mem
      have hcap_al : capPtr % 8 = 0 := by rw [hcap_eq]; split_ifs <;> omega
      have hcap_disj : capPtr = 0 ∨ (32 ≤ capPtr ∧ capPtr + 336 ≤ 0x2000) := by
        rw [hcap_eq]; split_ifs
        · exact Or.inr (by omega)
        · exact Or.inl rfl
      have hcap_fn : (if capPtr = 0 then (fun _ : Fin WOTS_LEN => 0) else fun j => wotsDigit d j.val) =
          (if idx = targetLeaf then fun j => wotsDigit d j.val else fun _ => 0) := by
        rw [hcap_eq]; by_cases h : idx = targetLeaf
        · rw [if_pos h, if_pos h, if_neg (by omega)]
        · rw [if_neg h, if_neg h, if_pos rfl]
      rw [show 1 + WLG_MAX_STEPS + 6 + k * SIGN_XMSS_LEAF_STEPS = (WLG_MAX_STEPS + (6 + k * SIGN_XMSS_LEAF_STEPS)) + 1 by omega,
          show 1 + WLG_MAX_CYCS + 6 + k * SIGN_XMSS_LEAF_CYCS = (WLG_MAX_CYCS + (6 + k * SIGN_XMSS_LEAF_CYCS)) + 1 by omega]
      refine RunsP.step_alu codeAt_sign_p5 (k := 31) rfl hs31_pc (by decide)
        (supported_of_codeAt codeAt_sign_p5 (k := 31) rfl) (by decide) rfl ?_
      set s32_call := execInstrBr s31 (.JAL rRa (imm21 464))
      have hs32c_pc : s32_call.pc = BitVec.ofNat 64 0x158c := by
        simp only [s32_call, execInstrBr, pc_setPC, hs31_pc]
        rw [bv64_add_sext21 (0x1340 + 4 * 31) 464 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs32c_reg : ∀ r, r ≠ rRa → s32_call.getReg r = s31.getReg r := fun r hr => by
        simp only [s32_call, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hs32c_mem : ∀ a, s32_call.getMem a = s.getMem a := fun a => by
        simp only [s32_call, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hs31_mem]
      have hwlg := subWotsLeafGen_runs (retPC := 0x1340 + 4 * 32) (layer := l) (tree := tree) (leaf := idx)
        (sp0 := MEMORY_BYTES - 24) (capPtr := capPtr) (d := d)
        codeAt_sign_wotsLeafGen codeAt_sign_hash1 codeAt_sign_wotsChain
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by omega) (by omega) htree
        (by decide) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MEMORY_BYTES]; omega)
        hcap_al hcap_disj hs32c_pc
        (by rw [hs32c_reg rGp (by decide), hs31_reg rGp (by decide) (by decide), hgp])
        (by simp only [s32_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
              hs31_pc, bv64_add_4_mul 0x1340 31 (by decide)])
        (by rw [hs32c_reg rSp (by decide), hs31_reg rSp (by decide) (by decide), hsp])
        (by rw [hs32c_reg rS3 (by decide), hs31_reg rS3 (by decide) (by decide), hs3])
        (by rw [hs32c_reg rS4 (by decide), hs31_reg rS4 (by decide) (by decide), hs4])
        (by rw [hs32c_reg rS5 (by decide), hs31_reg rS5 (by decide) (by decide), hs5])
        (by rw [hs32c_reg rS6 (by decide), hs31_s6])
        (fun _ => by rw [hs32c_reg rS7 (by decide), hs31_reg rS7 (by decide) (by decide), hs7])
        (fun _ => by rw [hs32c_reg rS8 (by decide), hs31_reg rS8 (by decide) (by decide), hs8])
        (by rw [hs32c_mem]; exact hsin.sk0) (by rw [hs32c_mem]; exact hsin.sk1)
        (by rw [hs32c_mem]; exact hsin.sk2) (by rw [hs32c_mem]; exact hsin.sk3)
      rw [hcap_fn] at hwlg
      refine RunsP.bind hwlg ?_
      intro wres s32 hs32
      rcases hs32 with ⟨hs32_pc, hs32_s0, hs32_s1, hs32_cap, hs32_reg, hs32_agree⟩
      have hs32_reg_s : ∀ r, r = rSp ∨ r = rGp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS7 ∨ r = rS8 ∨ r = rS10 →
          s32.getReg r = s.getReg r := fun r hr => by
        rw [hs32_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
            hs32c_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
            hs31_reg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      have hs32_s10 : s32.getReg rS10 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) := by rw [hs32_reg_s rS10 (by simp), hs10]
      -- [32..37] (6 steps): store leaf at s10, s10+=16, s5+=1, BNE 512
      rw [show 6 + k * SIGN_XMSS_LEAF_STEPS = ((((((k * SIGN_XMSS_LEAF_STEPS) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 6 + k * SIGN_XMSS_LEAF_CYCS = ((((((k * SIGN_XMSS_LEAF_CYCS) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_sd codeAt_sign_p5 (k := 32) (addr := MERKLE_BUF_BASE + 16 * idx) rfl hs32_pc (by decide)
        (by rw [hs32_s10, sext12_nat 0 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
        (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega) ?_
      set s33 := (s32.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx)) (s32.getReg rS0)).setPC (s32.pc + 4)
      have hs33_pc : s33.pc = BitVec.ofNat 64 (0x1340 + 4 * 33) := by simp only [s33, hs32_pc, pc_setPC, bv64_add_4_mul 0x1340 32 (by decide)]
      refine RunsP.step_sd codeAt_sign_p5 (k := 33) (addr := MERKLE_BUF_BASE + 16 * idx + 8) rfl hs33_pc (by decide)
        (by simp only [s33, MachineState.getReg_setPC, getReg_setMem, hs32_s10, sext12_nat 8 (by decide),
              bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 8 (by dsimp [MERKLE_BUF_BASE]; omega)])
        (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega) ?_
      set s34 := (s33.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8)) (s33.getReg rS1)).setPC (s33.pc + 4)
      have hs34_pc : s34.pc = BitVec.ofNat 64 (0x1340 + 4 * 34) := by simp only [s34, hs33_pc, pc_setPC, bv64_add_4_mul 0x1340 33 (by decide)]
      refine RunsP.step_alu codeAt_sign_p5 (k := 34) rfl hs34_pc (by decide) trivial (by decide) rfl ?_
      set s35 := execInstrBr s34 (.ADDI rS10 rS10 (imm12 16))
      have hs35_pc : s35.pc = BitVec.ofNat 64 (0x1340 + 4 * 35) := by simp only [s35, execInstrBr, hs34_pc, pc_setPC, bv64_add_4_mul 0x1340 34 (by decide)]
      refine RunsP.step_alu codeAt_sign_p5 (k := 35) rfl hs35_pc (by decide) trivial (by decide) rfl ?_
      set s36 := execInstrBr s35 (.ADDI rS5 rS5 (imm12 1))
      have hs36_pc : s36.pc = BitVec.ofNat 64 (0x1340 + 4 * 36) := by simp only [s36, execInstrBr, hs35_pc, pc_setPC, bv64_add_4_mul 0x1340 35 (by decide)]
      refine RunsP.step_alu codeAt_sign_p5 (k := 36) rfl hs36_pc (by decide) trivial (by decide) rfl ?_
      set s37 := execInstrBr s36 (.ADDI rT1 rZero (imm12 512))
      have hs37_pc : s37.pc = BitVec.ofNat 64 (0x1340 + 4 * 37) := by simp only [s37, execInstrBr, hs36_pc, pc_setPC, bv64_add_4_mul 0x1340 36 (by decide)]
      have hs37_s5 : s37.getReg rS5 = BitVec.ofNat 64 (idx + 1) := by
        simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide),
          reg_ne_get (show rS10 ≠ rS5 by decide), hs32_reg_s rS5 (by simp), hs5,
          sext12_nat 1 (by decide), bv64_add_ofNat idx 1 (by omega)]
      have hs37_t1 : s37.getReg rT1 = BitVec.ofNat 64 512 := by
        simp only [s37, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 512 (by decide)]
      have hs37_reg : ∀ r, r ≠ rT1 → r ≠ rS5 → r ≠ rS10 → s37.getReg r = s32.getReg r := fun r h1 h2 h3 => by
        simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
      have hs37_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) →
          a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) → s37.getMem a = s32.getMem a := fun a h1 h2 => by
        simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne h1]
      have hs37_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside (2112 + 480 * l) (2112 + 480 * l + 336) a) s s37 := fun a ha => by
        have hne0 : a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) := fun h => by
          have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at h1
          have h2 := ha.1.2.2.1; dsimp [Outside, MERKLE_BUF_BASE] at h1 h2; omega
        have hne1 : a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) := fun h => by
          have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at h1
          have h2 := ha.1.2.2.1; dsimp [Outside, MERKLE_BUF_BASE] at h1 h2; omega
        rw [hs37_mem_ne a hne0 hne1,
            hs32_agree a ⟨ha.1.1, ha.1.2.1,
              by have := ha.1.2.2.2; dsimp [Outside, MEMORY_BYTES] at this ⊢; omega,
              by rw [hcap_eq]; split_ifs
                 · exact Or.inr ha.2
                 · exact Or.inl rfl⟩, hs32c_mem]
      have hs37_stk : ∀ d' : Nat, d' ≤ 24 → s37.getMem (BitVec.ofNat 64 (MEMORY_BYTES - d')) = s.getMem (BitVec.ofNat 64 (MEMORY_BYTES - d')) := fun d' hd' => by
        rw [hs37_mem_ne _ (bv64_ne_ofNat (by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega) (by dsimp [MEMORY_BYTES]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs32_agree _ (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES]; omega)]
              refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; dsimp [MEMORY_BYTES]; omega,
                      by dsimp [Outside, MEMORY_BYTES]; omega,
                      by dsimp [Outside, MEMORY_BYTES]; omega, ?_⟩
              rw [hcap_eq]; split_ifs
              · exact Or.inr (by dsimp [Outside, MEMORY_BYTES]; omega)
              · exact Or.inl rfl), hs32c_mem]
      have hleaves_next : ∀ i : Fin (2 ^ layerHp l), i.val < idx + 1 →
          s37.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val)) = nodeLo (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) ∧
          s37.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * i.val + 8)) = nodeHi (Function.update leaves ⟨idx, hi_lt⟩ wres.1 i) := by
        intro i hi
        by_cases heq : i.val = idx
        · have hf : i = ⟨idx, hi_lt⟩ := Fin.ext heq; subst hf; simp only [Function.update_self]
          have hne_mb0 : BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx) ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 16 * idx + 8) :=
            bv64_ne_ofNat (by omega) (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MERKLE_BUF_BASE]; omega)
          constructor
          · simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne hne_mb0,
              MachineState.getMem_setMem_eq, hs32_s0]
          · simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs32_s1]
        · have hne : i ≠ ⟨idx, hi_lt⟩ := fun h => heq (congrArg Fin.val h)
          simp only [Function.update_of_ne hne]
          have hilt : i.val < idx := by omega
          have hmb_pres : ∀ m : Nat, MERKLE_BUF_BASE ≤ m → m < MERKLE_BUF_BASE + 16 * idx →
              s37.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m h1 h2 => by
            dsimp [MERKLE_BUF_BASE] at h1 h2
            rw [hs37_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
                  (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
                hs32_agree _ (by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                          by dsimp [Outside]; omega,
                          by dsimp [Outside, MEMORY_BYTES]; omega, ?_⟩
                  rw [hcap_eq]; split_ifs
                  · exact Or.inr (by dsimp [Outside]; omega)
                  · exact Or.inl rfl), hs32c_mem]
          rw [hmb_pres _ (by omega) (by omega), hmb_pres _ (by omega) (by omega)]
          exact hleaves i hilt
      have hwsig_next : targetLeaf < idx + 1 → ∀ j : Fin WOTS_LEN,
          s37.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val)) = nodeLo ((if idx = targetLeaf then wres.2 else wsig) j) ∧
          s37.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j.val + 8)) = nodeHi ((if idx = targetLeaf then wres.2 else wsig) j) := by
        intro hlt j
        have hj := j.isLt; dsimp [WOTS_LEN] at hj
        rw [hs37_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega)),
            hs37_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))
              (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))]
        by_cases heq : idx = targetLeaf
        · rw [if_pos heq]
          have hcp : capPtr = 2112 + 480 * l := by rw [hcap_eq, if_pos heq]
          have hcap := hs32_cap (by omega) j
          simpa only [hcp] using hcap
        · rw [if_neg heq]
          have hcp : capPtr = 0 := by rw [hcap_eq, if_neg heq]
          have hpres : ∀ m : Nat, m < 0x2000 → s32.getMem (BitVec.ofNat 64 m) = s.getMem (BitVec.ofNat 64 m) := fun m hm => by
            rw [hs32_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                 exact ⟨by unfold OutsideScratch Outside QBUF1_BASE; omega,
                                        by dsimp [Outside]; omega,
                                        by dsimp [Outside, MEMORY_BYTES]; omega, Or.inl hcp⟩), hs32c_mem]
          rw [hpres _ (by omega), hpres _ (by omega)]
          exact hwsig (by omega) j
      refine RunsP.step_alu codeAt_sign_p5 (k := 37) rfl hs37_pc (by decide)
        (supported_of_codeAt codeAt_sign_p5 (k := 37) rfl) (by decide) rfl ?_
      set s38 := execInstrBr s37 (.BNE rS5 rT1 (imm13 (-40)))
      cases k with
      | zero =>
        have h512 : idx + 1 = 512 := by omega
        have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 512) = false := by rw [h512]; decide
        have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1340 + 4 * 38) := by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs37_pc, bv64_add_4_mul 0x1340 37 (by decide)]
        have hs38_reg : ∀ r, s38.getReg r = s37.getReg r := fun r => by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        have hs38_mem : ∀ a, s38.getMem a = s37.getMem a := fun a => by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
        simp only [xmssLeavesLoop, Nat.zero_mul]
        refine RunsP.ret ⟨hs38_pc,
          by rw [hs38_reg, hs37_reg rGp (by decide) (by decide) (by decide), hs32_reg_s rGp (by simp), hgp],
          by rw [hs38_reg, hs37_reg rSp (by decide) (by decide) (by decide), hs32_reg_s rSp (by simp), hsp],
          by rw [hs38_reg, hs37_reg rS3 (by decide) (by decide) (by decide), hs32_reg_s rS3 (by simp), hs3],
          by rw [hs38_reg, hs37_reg rS4 (by decide) (by decide) (by decide), hs32_reg_s rS4 (by simp), hs4],
          by rw [hs38_mem, hs37_stk 24 (by decide), hst0],
          by rw [hs38_mem, hs37_stk 16 (by decide), hst1],
          by rw [hs38_mem, hs37_stk 8 (by decide), hst2],
          fun i => by rw [hs38_mem, hs38_mem]; exact hleaves_next i (by have := i.isLt; omega),
          fun j => by rw [hs38_mem, hs38_mem]; exact hwsig_next (by omega) j,
          fun a ha => (hs38_mem a).trans (hs37_out a ha)⟩
      | succ k' =>
        have hbne : (BitVec.ofNat 64 (idx + 1) != BitVec.ofNat 64 512) = true := by
          rw [bv64_bne_iff (idx + 1) 512 (by omega) (by decide)]; simp; omega
        have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1340 + 4 * 27) := by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, ↓reduceIte, pc_setPC, hs37_pc]
          rw [bv64_add_sext13 (0x1340 + 4 * 37) (-40) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs38_reg : ∀ r, s38.getReg r = s37.getReg r := fun r => by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs38_mem : ∀ a, s38.getMem a = s37.getMem a := fun a => by
          simp only [s38, execInstrBr, hs37_s5, hs37_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
        have hs38_out : MemAgree (fun a => OutsideSignScratch a ∧ Outside (2112 + 480 * l) (2112 + 480 * l + 336) a) s s38 :=
          fun a ha => (hs38_mem a).trans (hs37_out a ha)
        have hrec := ih (idx + 1) (Nat.succ_pos k') (by omega)
          (Function.update leaves ⟨idx, hi_lt⟩ wres.1) (if idx = targetLeaf then wres.2 else wsig) s38 hs38_pc
          (by rw [hs38_reg, hs37_reg rGp (by decide) (by decide) (by decide), hs32_reg_s rGp (by simp), hgp])
          (by rw [hs38_reg, hs37_reg rSp (by decide) (by decide) (by decide), hs32_reg_s rSp (by simp), hsp])
          (by rw [hs38_reg, hs37_reg rS3 (by decide) (by decide) (by decide), hs32_reg_s rS3 (by simp), hs3])
          (by rw [hs38_reg, hs37_reg rS4 (by decide) (by decide) (by decide), hs32_reg_s rS4 (by simp), hs4])
          (by rw [hs38_reg, hs37_s5])
          (by rw [hs38_reg, hs37_reg rS7 (by decide) (by decide) (by decide), hs32_reg_s rS7 (by simp), hs7])
          (by rw [hs38_reg, hs37_reg rS8 (by decide) (by decide) (by decide), hs32_reg_s rS8 (by simp), hs8])
          (by rw [hs38_reg]
              simp only [s37, s36, s35, s34, s33, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                reg_ne_get (show rT1 ≠ rS10 by decide), reg_ne_get (show rS5 ≠ rS10 by decide),
                reg_eq_get (show rS10 ≠ .x0 by decide), hs32_s10, sext12_nat 16 (by decide),
                bv64_add_ofNat (MERKLE_BUF_BASE + 16 * idx) 16 (by dsimp [MERKLE_BUF_BASE]; omega)]
              exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hs38_mem, hs37_stk 24 (by decide), hst0])
          (by rw [hs38_mem, hs37_stk 16 (by decide), hst1])
          (by rw [hs38_mem, hs37_stk 8 (by decide), hst2])
          (hsin.of_memAgree hs38_out (fun a ha => ⟨outsideSignScratch_of_lt_0x2000 (by omega), by dsimp [Outside]; omega⟩))
          (fun i hi => by rw [hs38_mem, hs38_mem]; exact hleaves_next i hi)
          (fun hlt j => by rw [hs38_mem, hs38_mem]; exact hwsig_next hlt j)
        exact hrec.conseq_post fun res s' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs38_out.trans h11⟩
    -- Execute `[27..30]` (3 or 4 steps) -> `hfrom31`!
    rw [show (k + 1) * SIGN_XMSS_LEAF_STEPS = ((((1 + WLG_MAX_STEPS + 6 + k * SIGN_XMSS_LEAF_STEPS) + 1) + 1) + 1) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_XMSS_LEAF_STEPS]; omega,
        show (k + 1) * SIGN_XMSS_LEAF_CYCS = ((((1 + WLG_MAX_CYCS + 6 + k * SIGN_XMSS_LEAF_CYCS) + 1) + 1) + 1) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [SIGN_XMSS_LEAF_CYCS]; omega]
    refine RunsP.step_ld codeAt_sign_p5 (k := 27) (addr := MEMORY_BYTES - 24) rfl hpc (by decide)
      (by rw [hsp, sext12_nat 0 (by decide), bv64_add_ofNat (MEMORY_BYTES - 24) 0 (by dsimp [MEMORY_BYTES]; omega), Nat.add_zero])
      (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s28 := (s.setReg rT1 (s.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 24)))).setPC (s.pc + 4)
    have hs28_pc : s28.pc = BitVec.ofNat 64 (0x1340 + 4 * 28) := by simp only [s28, hpc, pc_setPC, bv64_add_4_mul 0x1340 27 (by decide)]
    refine RunsP.step_alu codeAt_sign_p5 (k := 28) rfl hs28_pc (by decide) trivial (by decide) rfl ?_
    set s29 := execInstrBr s28 (.ADDI rS6 rZero (imm12 0))
    have hs29_pc : s29.pc = BitVec.ofNat 64 (0x1340 + 4 * 29) := by simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul 0x1340 28 (by decide)]
    have hs29_t1 : s29.getReg rT1 = BitVec.ofNat 64 targetLeaf := by
      simp only [s29, s28, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS6 ≠ rT1 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), hst0]
    have hs29_s5 : s29.getReg rS5 = BitVec.ofNat 64 idx := by
      simp only [s29, s28, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS6 ≠ rS5 by decide),
        reg_ne_get (show rT1 ≠ rS5 by decide), hs5]
    have hs29_reg : ∀ r, r ≠ rT1 → r ≠ rS6 → s29.getReg r = s.getReg r := fun r h1 h2 => by
      simp only [s29, s28, execInstrBr, MachineState.getReg_setPC, reg_ne_get h2.symm, reg_ne_get h1.symm]
    have hs29_mem : ∀ a, s29.getMem a = s.getMem a := fun a => by
      simp only [s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine RunsP.step_alu codeAt_sign_p5 (k := 29) rfl hs29_pc (by decide)
      (supported_of_codeAt codeAt_sign_p5 (k := 29) rfl) (by decide) rfl ?_
    set s30 := execInstrBr s29 (.BNE rS5 rT1 (imm13 8))
    by_cases heq : idx = targetLeaf
    · have hbne : (BitVec.ofNat 64 idx != BitVec.ofNat 64 targetLeaf) = false := by rw [heq, bne_self_eq_false]
      have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1340 + 4 * 30) := by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs29_pc, bv64_add_4_mul 0x1340 29 (by decide)]
      have hs30_reg : ∀ r, s30.getReg r = s29.getReg r := fun r => by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs30_mem : ∀ a, s30.getMem a = s.getMem a := fun a => by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC, hs29_mem]
      refine RunsP.step_ld codeAt_sign_p5 (k := 30) (addr := MEMORY_BYTES - 8) rfl hs30_pc (by decide)
        (by rw [hs30_reg, hs29_reg rSp (by decide) (by decide), hsp, sext12_nat 16 (by decide),
              bv64_add_ofNat (MEMORY_BYTES - 24) 16 (by dsimp [MEMORY_BYTES]; omega)]; rfl)
        (by decide) (by dsimp [MEMORY_BYTES]; omega) ?_
      set s31 := (s30.setReg rS6 (s30.getMem (BitVec.ofNat 64 (MEMORY_BYTES - 8)))).setPC (s30.pc + 4)
      exact hfrom31 (2112 + 480 * l) s31 (by rw [if_pos heq])
        (by simp only [s31, hs30_pc, pc_setPC, bv64_add_4_mul 0x1340 30 (by decide)])
        (by simp only [s31, MachineState.getReg_setPC, reg_eq_get (show rS6 ≠ .x0 by decide), hs30_mem, hst2])
        (fun r h1 h2 => by simp only [s31, MachineState.getReg_setPC, reg_ne_get h2.symm, hs30_reg, hs29_reg r h1 h2])
        (fun a => by simp only [s31, MachineState.getMem_setPC, MachineState.getMem_setReg, hs30_mem])
    · have hbne : (BitVec.ofNat 64 idx != BitVec.ofNat 64 targetLeaf) = true := by
        rw [bv64_bne_iff idx targetLeaf (by omega) (by omega)]; simp; exact heq
      have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1340 + 4 * 31) := by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, ↓reduceIte, pc_setPC, hs29_pc]
        rw [bv64_add_sext13 (0x1340 + 4 * 29) 8 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs30_reg : ∀ r, s30.getReg r = s29.getReg r := fun r => by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs30_mem : ∀ a, s30.getMem a = s.getMem a := fun a => by
        simp only [s30, execInstrBr, hs29_s5, hs29_t1, hbne, ↓reduceIte, MachineState.getMem_setPC, hs29_mem]
      exact (hfrom31 0 s30 (by rw [if_neg heq]) hs30_pc
        (by rw [hs30_reg]; simp only [s29, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rS6 ≠ .x0 by decide),
              getReg_x0, bv64_zero_imm12 0 (by decide)])
        (fun r h1 h2 => by rw [hs30_reg, hs29_reg r h1 h2]) hs30_mem).conseq (fun _ _ h => h) (by omega) (by omega)

/-! ### 9. `sign_copy_top_loop` (`signPhase6[20..25]`, base `0x1424`) -/

theorem sign_copy_top_loop :
    ∀ (rem i : Nat) (_hrem : 0 < rem) (_hsum : i + rem = 256) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1424 + 4 * 20) →
      s.getReg rT1 = BitVec.ofNat 64 (0x4000 + 8 * i) →
      s.getReg rT2 = BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i) →
      s.getReg rT3 = BitVec.ofNat 64 rem →
      RunsP signImage s (pure ())
        (fun _ s' =>
          s'.pc = BitVec.ofNat 64 (0x1424 + 4 * 26) ∧
          (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → s'.getReg r = s.getReg r) ∧
          (∀ j : Nat, i ≤ j → j < 256 →
            s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) ∧
          MemAgree (Outside (MERKLE_BUF_BASE + 8 * i) (MERKLE_BUF_BASE + 2048)) s s')
        (rem * 6) (rem * 6) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro i _ hsum s hpc ht1 ht2 ht3
    rw [show (k + 1) * 6 = ((((((k * 6) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_ld codeAt_sign_p6 (k := 20) (addr := 0x4000 + 8 * i) rfl hpc (by decide)
      (by rw [ht1, sext12_nat 0 (by decide), bv64_add_ofNat (0x4000 + 8 * i) 0 (by omega), Nat.add_zero])
      (by omega) (by dsimp [MEMORY_BYTES]; omega) ?_
    set s21 := (s.setReg rT4 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * i)))).setPC (s.pc + 4)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1424 + 4 * 21) := by simp only [s21, hpc, pc_setPC, bv64_add_4_mul 0x1424 20 (by decide)]
    refine RunsP.step_sd codeAt_sign_p6 (k := 21) (addr := MERKLE_BUF_BASE + 8 * i) rfl hs21_pc (by decide)
      (by simp only [s21, MachineState.getReg_setPC, reg_ne_get (show rT4 ≠ rT2 by decide), ht2,
            sext12_nat 0 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 8 * i) 0 (by dsimp [MERKLE_BUF_BASE]; omega), Nat.add_zero])
      (by dsimp [MERKLE_BUF_BASE]; omega) (by dsimp [MEMORY_BYTES, MERKLE_BUF_BASE]; omega) ?_
    set s22 := (s21.setMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i)) (s21.getReg rT4)).setPC (s21.pc + 4)
    have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1424 + 4 * 22) := by simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul 0x1424 21 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 22) rfl hs22_pc (by decide) trivial (by decide) rfl ?_
    set s23 := execInstrBr s22 (.ADDI rT1 rT1 (imm12 8))
    have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1424 + 4 * 23) := by simp only [s23, execInstrBr, hs22_pc, pc_setPC, bv64_add_4_mul 0x1424 22 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 23) rfl hs23_pc (by decide) trivial (by decide) rfl ?_
    set s24 := execInstrBr s23 (.ADDI rT2 rT2 (imm12 8))
    have hs24_pc : s24.pc = BitVec.ofNat 64 (0x1424 + 4 * 24) := by simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul 0x1424 23 (by decide)]
    refine RunsP.step_alu codeAt_sign_p6 (k := 24) rfl hs24_pc (by decide) trivial (by decide) rfl ?_
    set s25 := execInstrBr s24 (.ADDI rT3 rT3 (imm12 (-1)))
    have hs25_pc : s25.pc = BitVec.ofNat 64 (0x1424 + 4 * 25) := by simp only [s25, execInstrBr, hs24_pc, pc_setPC, bv64_add_4_mul 0x1424 24 (by decide)]
    have hs25_t3 : s25.getReg rT3 = BitVec.ofNat 64 k := by
      simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_eq_get (show rT3 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT3 by decide),
        reg_ne_get (show rT1 ≠ rT3 by decide), reg_ne_get (show rT4 ≠ rT3 by decide), ht3]
      rw [bv64_add_sext12 (k + 1) (-1) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs25_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → s25.getReg r = s.getReg r := fun r h1 h2 h3 h4 => by
      simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h3.symm, reg_ne_get h2.symm, reg_ne_get h1.symm, reg_ne_get h4.symm]
    have hs25_mem_eq : s25.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x4000 + 8 * i)) := by
      simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT4 ≠ .x0 by decide)]
    have hs25_mem_ne : ∀ a, a ≠ BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i) → s25.getMem a = s.getMem a := fun a hne => by
      simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne]
    refine RunsP.step_alu codeAt_sign_p6 (k := 25) rfl hs25_pc (by decide)
      (supported_of_codeAt codeAt_sign_p6 (k := 25) rfl) (by decide) rfl ?_
    set s26 := execInstrBr s25 (.BNE rT3 rZero (imm13 (-20)))
    cases k with
    | zero =>
      have hbne0 : (BitVec.ofNat 64 0 != 0#64) = false := bne_self_eq_false _
      have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1424 + 4 * 26) := by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne0,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs25_pc, bv64_add_4_mul 0x1424 25 (by decide)]
      have hs26_reg : ∀ r, s26.getReg r = s25.getReg r := fun r => by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne0,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs26_mem : ∀ a, s26.getMem a = s25.getMem a := fun a => by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne0,
          Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      have hi255 : i = 255 := Nat.add_right_cancel (m := 1) hsum
      simp only [Nat.zero_mul]
      refine RunsP.ret ⟨hs26_pc, fun r h1 h2 h3 h4 => by rw [hs26_reg, hs25_reg r h1 h2 h3 h4], ?_, ?_⟩
      · intro j hj1 hj2
        have hj : j = i := Nat.le_antisymm (Nat.le_of_lt_succ (by rw [← hsum] at hj2; exact hj2)) hj1
        rw [hj, hs26_mem, hs25_mem_eq]
      · intro a ha
        rw [hs26_mem, hs25_mem_ne a (fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [hi255] at ha h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)] at h1
          dsimp [Outside, MERKLE_BUF_BASE] at ha h1
          rw [h1] at ha
          rcases ha with hlt | hge
          · exact absurd hlt (by decide)
          · exact absurd hge (by decide))]
    | succ k' =>
      have hbne : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
        rw [bv64_bne_iff (k' + 1) 0 (by omega) (by decide)]; simp
      have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1424 + 4 * 20) := by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne, ↓reduceIte, pc_setPC, hs25_pc]
        rw [bv64_add_sext13 (0x1424 + 4 * 25) (-20) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs26_reg : ∀ r, s26.getReg r = s25.getReg r := fun r => by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs26_mem : ∀ a, s26.getMem a = s25.getMem a := fun a => by
        simp only [s26, execInstrBr, hs25_t3, getReg_x0, hbne, ↓reduceIte, MachineState.getMem_setPC]
      have hs26_out : MemAgree (Outside (MERKLE_BUF_BASE + 8 * i) (MERKLE_BUF_BASE + 2048)) s s26 := fun a ha => by
        rw [hs26_mem, hs25_mem_ne a (fun h => by
          have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)] at this
          dsimp [Outside, MERKLE_BUF_BASE] at ha this; omega)]
      have hrec := ih (i + 1) (Nat.succ_pos k') (by omega) s26 hs26_pc
        (by rw [hs26_reg]
            simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rT3 ≠ rT1 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
              reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT4 ≠ rT1 by decide), ht1,
              sext12_nat 8 (by decide), bv64_add_ofNat (0x4000 + 8 * i) 8 (by omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs26_reg]
            simp only [s25, s24, s23, s22, s21, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
              reg_ne_get (show rT1 ≠ rT2 by decide), reg_ne_get (show rT4 ≠ rT2 by decide), ht2,
              sext12_nat 8 (by decide), bv64_add_ofNat (MERKLE_BUF_BASE + 8 * i) 8 (by dsimp [MERKLE_BUF_BASE]; omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs26_reg, hs25_t3])
      refine hrec.conseq_post fun _ s' ⟨h1, h2, h3, h4⟩ => ⟨h1, fun r r1 r2 r3 r4 => by rw [h2 r r1 r2 r3 r4, hs26_reg, hs25_reg r r1 r2 r3 r4], ?_,
        hs26_out.trans (h4.mono fun a ha => by dsimp [Outside, MERKLE_BUF_BASE] at ha ⊢; omega)⟩
      intro j hj1 hj2
      by_cases hji : j = i
      · have hkeep : s'.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i)) = s26.getMem (BitVec.ofNat 64 (MERKLE_BUF_BASE + 8 * i)) :=
          h4 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MERKLE_BUF_BASE]; omega)]
                   dsimp [Outside, MERKLE_BUF_BASE]; omega)
        rw [hji, hkeep, hs26_mem, hs25_mem_eq]
      · rw [h3 j (by omega) hj2, hs26_mem, hs25_mem_ne _ (bv64_ne_ofNat (by dsimp [MERKLE_BUF_BASE]; omega) (by omega) (by dsimp [MERKLE_BUF_BASE]; omega))]

end ShrincsGolfCandidate.RiscvSignLoops
