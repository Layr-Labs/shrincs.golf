import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.WotsDpUnrank
import ShrincsGolfCandidate.Match.Machine.Dig

/-!
# Native Hot Routine Specifications on `emuSignImage` (`SgNat.lean`)

Instantiates all hot native routines embedded verbatim in `emuSignImage.code` (`[0x13dc, 0x26f8)`):
- `NAT_B_ms_search`, `searchAt_nat`, `srAt_nat`, `pro_spec_nat`, `frameIn_nat`, `leave_nat`,
  `ms_spec_nat : MsSpec3 emuSignImage NAT_PC_SG_ms_search`;
- `PC_NAT := 70`, `MsUSpecNat`, `MsUFSpecNat` (tightening `PC` from `100` to `70`, matching `tryC`);
- `foldAt_nat`, `runFoldLow_nat`, `runFoldHigh_nat`, `foldBuf_nat`, `foldOk_nat`;
- `polyAt_nat`, `unrankWots_nat` (for `NAT_CODE_unrank_wots` on `emuSignImage`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.S2769.Machine.Sr.TopE
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### `save` prologue helper on `emuSignImage` (`NAT_PC_save`) -/

private theorem save_step_nat (i : Nat) (hi : i < 13) (s : MachineState)
    (hpc : s.pc = NAT_PC_save + BitVec.ofNat 64 (4 * i))
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hhi : (s.getReg .x2).toNat + (104 - 8 * i) ≤ MEMORY_BYTES)
    (hsafe : SafeWord (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) :
    ∃ t, SafeSteps emuSignImage s 1 1 t ∧
      t.pc = NAT_PC_save + BitVec.ofNat 64 (4 * (i + 1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (SgSave.saveReg i) ∧
      (∀ a, a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i) → t.getMem a = s.getMem a) := by
  have hmb : MEMORY_BYTES = 0x1000000 := rfl
  have hlt : (s.getReg .x2).toNat < 2 ^ 64 := (s.getReg .x2).isLt
  have hword : ∃ w, CODE_save[i]? = some w ∧
      decodeInstruction w = some (.base (.SD .x2 (SgSave.saveReg i) (BitVec.ofNat 12 (96 - 8 * i)))) := by
    interval_cases i <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨w, hw, hd⟩ := hword
  have hf : fetch emuSignImage s = some (.base (.SD .x2 (SgSave.saveReg i) (BitVec.ofNat 12 (96 - 8 * i)))) := by
    rw [CodeAt.fetch_at codeAt_NAT_save i w hw s hpc, hd]
  have hse : signExtend12 (BitVec.ofNat 12 (96 - 8 * i)) = BitVec.ofNat 64 (96 - 8 * i) := by
    interval_cases i <;> decide
  have hval : accessValid (s.getReg .x2 + signExtend12 (BitVec.ofNat 12 (96 - 8 * i))) 8 = true := by
    rw [hse]
    apply accessValid_of_nat
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
  have hhs : ordinaryStep s (.base (.SD .x2 (SgSave.saveReg i) (BitVec.ofNat 12 (96 - 8 * i)))) =
      some ((s.setMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) (s.getReg (SgSave.saveReg i))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .store .d .x2 (SgSave.saveReg i) (signExtend12 (BitVec.ofNat 12 (96 - 8 * i)))) rfl s]
    rw [hse] at hval; simp [Micro.exec, hval, StoreKind.write, StoreKind.width, hse]
  have hsi : SafeInstr s (.base (.SD .x2 (SgSave.saveReg i) (BitVec.ofNat 12 (96 - 8 * i)))) := by
    simp [SafeInstr, memAccess, hse]; exact hsafe
  refine ⟨_, SafeSteps.step hf hhs hsi (SafeSteps.refl _), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro r; rfl
  · simp [MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
  · intro a ha; exact MachineState.getMem_setMem_ne ha

private theorem save_loop_nat : ∀ (n j : Nat), j + n = 13 → ∀ (s : MachineState),
    s.pc = NAT_PC_save + BitVec.ofNat 64 (4 * j) →
    (s.getReg .x2).toNat % 8 = 0 →
    (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES →
    (∀ i, j ≤ i → i < 13 → SafeWord (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) →
    ∃ t, SafeSteps emuSignImage s n n t ∧
      t.pc = NAT_PC_save + BitVec.ofNat 64 (4 * 13) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (SgSave.saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) → t.getMem a = s.getMem a)
  | 0, j, hjn, s, hpc, _, _, _ => by
    have hj : j = 13 := by omega
    subst hj
    exact ⟨s, SafeSteps.refl s, hpc, fun _ => rfl, fun i h1 h2 => by omega, fun _ _ => rfl⟩
  | n + 1, j, hjn, s, hpc, hsp8, hhi, hsafe => by
    obtain ⟨t1, st1, p1, r1, m1eq, m1ne⟩ := save_step_nat j (by omega) s hpc hsp8 hhi (hsafe j le_rfl (by omega))
    obtain ⟨t2, st2, p2, r2, m2eq, m2ne⟩ := save_loop_nat n (j + 1) (by omega) t1 p1
      (by rw [r1]; exact hsp8) (by rw [r1]; omega) (fun i h1 h2 => by rw [r1]; exact hsafe i (by omega) h2)
    refine ⟨t2, SafeSteps.of_eq (st1.trans st2) (by omega) (by omega), p2, fun r => (r2 r).trans (r1 r), ?_, ?_⟩
    · intro i hji hi
      by_cases hij : i = j
      · subst hij
        rw [m2ne _ (fun k hk1 hk2 heq => by
          rw [r1] at heq
          have hmb : MEMORY_BYTES = 0x1000000 := rfl
          have hto := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
          have hlt := (s.getReg .x2).isLt; omega), m1eq]
      · rw [← r1 .x2, m2eq i (by omega) hi, r1]
    · intro a ha
      rw [m2ne a (fun k hk1 hk2 => by rw [r1]; exact ha k (by omega) hk2), m1ne a (ha j le_rfl (by omega))]

theorem pro_spec_nat {B : Word} {code : List (BitVec 32)} (hc : CodeAt emuSignImage B code)
    (j : Nat) (hj : j ≤ 12) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 immN)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : B + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = NAT_PC_save + BitVec.ofNat 64 (4 * j))
    (s : MachineState) (hpc : s.pc = B) (F : Nat)
    (hF : s.getReg .x2 + signExtend12 immN = BitVec.ofNat 64 F) (hF8 : F % 8 = 0)
    (hFhi : F + (104 - 8 * j) ≤ MEMORY_BYTES)
    (hFsafe : ∀ i, j ≤ i → i < 13 → SafeWord (BitVec.ofNat 64 (F + (96 - 8 * i)))) :
    ∃ t, SafeSteps emuSignImage s (16 - j) (16 - j) t ∧
      t.pc = B + BitVec.ofNat 64 (4 * 2) ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch emuSignImage s = some (.base (.ADDI .x2 .x2 immN)) := by
    rw [CodeAt.fetch_at hc 0 w0 hw0 s (by rw [hpc]; simp), hd0]
  have hs0 : ordinaryStep s (.base (.ADDI .x2 .x2 immN)) =
      some ((s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  have hst0 := SafeSteps.step hf0 hs0 trivial (SafeSteps.refl _)
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = B + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have hs1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hF]
  have hf1 : fetch emuSignImage s1 = some (.base (.JAL .x29 offJ)) := by
    rw [CodeAt.fetch_at hc 1 w1 hw1 s1 hs1pc, hd1]
  have hs1step : ordinaryStep s1 (.base (.JAL .x29 offJ)) =
      some ((s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  have hst1 := SafeSteps.step hf1 hs1step trivial (SafeSteps.refl _)
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = NAT_PC_save + BitVec.ofNat 64 (4 * j) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2r : ∀ r, r ≠ .x29 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2t4 : s2.getReg .x29 = B + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc, BitVec.add_assoc]; rfl
  have hs2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by rw [hs2r _ (by decide), hs1sp]
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hFn : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have hadd : ∀ i, BitVec.ofNat 64 F + BitVec.ofNat 64 (96 - 8 * i) = BitVec.ofNat 64 (F + (96 - 8 * i)) := fun i => bv_ofNat_add _ _
  obtain ⟨s3, hstL, hs3pc, hs3r, hs3slot, hs3m⟩ :=
    save_loop_nat (13 - j) j (by omega) s2 hs2pc (by rw [hs2sp, hFn]; exact hF8) (by rw [hs2sp, hFn]; omega)
      (fun i h1 h2 => by rw [hs2sp, hadd]; exact hFsafe i h1 h2)
  have hfjr : fetch emuSignImage s3 = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_NAT_save 13 0x000e8067#32 rfl s3 hs3pc]; rfl
  have hsjr : ordinaryStep s3 (.base (.JALR .x0 .x29 0#12)) = some (s3.setPC (s3.getReg .x29 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  have hstJ := SafeSteps.step hfjr hsjr trivial (SafeSteps.refl _)
  refine ⟨s3.setPC (s3.getReg .x29 &&& ~~~1#64), SafeSteps.of_eq (((hst0.trans hst1).trans hstL).trans hstJ) (by omega) (by simp [instructionCycles]; omega), ?_, ?_, ?_, ?_, ?_⟩
  · change s3.getReg .x29 &&& ~~~1#64 = _; rw [hs3r, hs2t4]; exact bv_ret_align hc 2
  · rw [MachineState.getReg_setPC, hs3r, hs2sp]
  · intro r h2 h29; rw [MachineState.getReg_setPC, hs3r, hs2r r h29, hs1r r h2]
  · intro i hi hi'; rw [MachineState.getMem_setPC, ← hadd, ← hs2sp, hs3slot i hi hi', hs2r _ (SgSave.saveReg_ne_x29 i hi'), hs1r _ (SgSave.saveReg_ne_x2 i hi')]
  · intro a ha; rw [MachineState.getMem_setPC, hs3m a (fun i hi hi' => by rw [hs2sp, hadd]; exact ha i hi hi'), hs2m]

/-! ### `ms_search` on `emuSignImage` (`NAT_B_ms_search`, `srAt_nat`, `frameIn_nat`, `leave_nat`, `ms_spec_nat`) -/

abbrev NAT_B_ms_search : Word := NAT_PC_SG_ms_search - 76#64

theorem searchAt_nat : SearchAt emuSignImage NAT_B_ms_search := by
  have h := CodeAt.sub codeAt_NAT_SG_ms_search 20 282 (by decide +kernel)
  rw [show (NAT_CODE_SG_ms_search.drop 20).take 282 = (CODE_ms_search.drop 39).take 282 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad NAT_B_ms_search 39 = NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 20) from by decide]
  exact h

theorem srAt_nat : SrAt emuSignImage NAT_B_ms_search :=
  ⟨Or.inr ((by decide : NAT_PC_ms_go = NAT_B_ms_search - 44#64) ▸ (by rfl : NAT_CODE_ms_go = CODE_ms_go_nat) ▸ codeAt_NAT_ms_go), searchAt_nat, codeAt_NAT_ms_base, codeAt_NAT_ms_kids, codeAt_NAT_ms_hjoin,
   codeAt_NAT_ms_htip, codeAt_NAT_ms_append, codeAt_NAT_ms_link, codeAt_NAT_ms_mark,
   codeAt_NAT_ms_twins, codeAt_NAT_ms_pair, codeAt_NAT_ms_next_pair, codeAt_NAT_ms_read,
   codeAt_NAT_hash_merge_m, Or.inl codeAt_NAT_hout_nodem⟩

shrincs_block kXs_nat := symRun {} ((NAT_CODE_SG_ms_search.drop 302).take 2) 0x1000#64 2

private theorem tEs_nat (s : MachineState) (hpc : s.pc = ad NAT_B_ms_search 21) (h0 : Ok (s.getReg .x2 + 104#64)) :
    ∃ t, Stp emuSignImage NAT_B_ms_search 4 25 [.x9, .x18, .x19] s t ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 104#64 then s.getReg .x10 else s.getMem a := by
  have hc : CodeAt emuSignImage (ad NAT_B_ms_search 21) (bS 14 4) := by
    have h := CodeAt.sub codeAt_NAT_SG_ms_search 2 4 (by decide +kernel)
    rw [show (NAT_CODE_SG_ms_search.drop 2).take 4 = bS 14 4 from by decide +kernel,
      show NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 2) = ad NAT_B_ms_search 21 from by decide] at h
    exact h
  refine ⟨_, ⟨symRun_safe_reloc kEs rfl hc s hpc (by simp only [Result.obligsSafe, kEs.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    rfl, rfl, rfl, fun a => by simp only [SymState.toState_getMem, kEs.res, memEval, Addr.eval, E.eval, BitVec.add_zero]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEs.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem frameIn_nat : FrameIn id Pre emuSignImage NAT_B_ms_search NAT_PC_SG_ms_search := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  obtain ⟨t1, st1, p1, x2, r1, sl, ou⟩ := pro_spec_nat (CodeAt.sub codeAt_NAT_SG_ms_search 0 2 (by decide +kernel)) 0 (by decide) 0xf70#12 0x1fffc4#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)
    s (hpc.trans (by decide)) T.F (by rw [show signExtend12 0xf70#12 = 18446744073709551472#64 from by decide, k0, Nat.add_zero]) F8 (by omega)
    (fun i _ hi => Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  have q104 : t1.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by rw [x2, bv_ofNat_add]
  obtain ⟨s1, ⟨st2, tp, tr⟩, g9, g18, g19, m2⟩ := tEs_nat t1 (p1.trans (by decide)) (by rw [q104]; exact ok (by omega) (by omega) (Or.inr (by omega)))
  have h1 : Stp emuSignImage NAT_B_ms_search 20 25 ([.x2, .x9, .x18, .x19] ++ [.x29]) s s1 :=
    ⟨st1.trans st2, tp, fun r hr => by rw [tr r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)]⟩
  have m1 : ∀ a, s1.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (T.F + 96) then s.getReg .x27 else if a = BitVec.ofNat 64 (T.F + 88) then s.getReg .x26 else if a = BitVec.ofNat 64 (T.F + 80) then s.getReg .x25 else if a = BitVec.ofNat 64 (T.F + 72) then s.getReg .x24 else if a = BitVec.ofNat 64 (T.F + 64) then s.getReg .x23 else if a = BitVec.ofNat 64 (T.F + 56) then s.getReg .x22 else if a = BitVec.ofNat 64 (T.F + 48) then s.getReg .x21 else if a = BitVec.ofNat 64 (T.F + 40) then s.getReg .x20 else if a = BitVec.ofNat 64 (T.F + 32) then s.getReg .x19 else if a = BitVec.ofNat 64 (T.F + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (T.F + 16) then s.getReg .x9 else if a = BitVec.ofNat 64 (T.F + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 T.F then s.getReg .x1 else s.getMem a := fun a => by
    rw [m2 a, q104]; exact enter_mem a (r1 _ (by decide) (by decide)) sl ou
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s s1 := out_of (ws := [T.F + 0, T.F + 8, T.F + 16, T.F + 24, T.F + 32, T.F + 40, T.F + 48, T.F + 56, T.F + 64, T.F + 72, T.F + 80, T.F + 88, T.F + 96, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13⟩ := hx
      rw [m1, if_neg x13, if_neg x12, if_neg x11, if_neg x10, if_neg x9, if_neg x8, if_neg x7, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg (by simpa using x0)]) (by simp; omega)
  have sv : Sav T s s1 := by
    have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show s1.getMem _ = _; rw [m1, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s1.getMem _ = _; rw [m1, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_neg (g 0 96 (by decide) (by decide) (by decide)), if_neg (g 0 88 (by decide) (by decide) (by decide)), if_neg (g 0 80 (by decide) (by decide) (by decide)), if_neg (g 0 72 (by decide) (by decide) (by decide)), if_neg (g 0 64 (by decide) (by decide) (by decide)), if_neg (g 0 56 (by decide) (by decide) (by decide)), if_neg (g 0 48 (by decide) (by decide) (by decide)), if_neg (g 0 40 (by decide) (by decide) (by decide)), if_neg (g 0 32 (by decide) (by decide) (by decide)), if_neg (g 0 24 (by decide) (by decide) (by decide)), if_neg (g 0 16 (by decide) (by decide) (by decide)), if_neg (g 0 8 (by decide) (by decide) (by decide)), if_pos (by simp)]
      · show s1.getMem _ = _; rw [m1, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 96 (by decide) (by decide) (by decide)), if_neg (g 8 88 (by decide) (by decide) (by decide)), if_neg (g 8 80 (by decide) (by decide) (by decide)), if_neg (g 8 72 (by decide) (by decide) (by decide)), if_neg (g 8 64 (by decide) (by decide) (by decide)), if_neg (g 8 56 (by decide) (by decide) (by decide)), if_neg (g 8 48 (by decide) (by decide) (by decide)), if_neg (g 8 40 (by decide) (by decide) (by decide)), if_neg (g 8 32 (by decide) (by decide) (by decide)), if_neg (g 8 24 (by decide) (by decide) (by decide)), if_neg (g 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 96 (by decide) (by decide) (by decide)), if_neg (g 16 88 (by decide) (by decide) (by decide)), if_neg (g 16 80 (by decide) (by decide) (by decide)), if_neg (g 16 72 (by decide) (by decide) (by decide)), if_neg (g 16 64 (by decide) (by decide) (by decide)), if_neg (g 16 56 (by decide) (by decide) (by decide)), if_neg (g 16 48 (by decide) (by decide) (by decide)), if_neg (g 16 40 (by decide) (by decide) (by decide)), if_neg (g 16 32 (by decide) (by decide) (by decide)), if_neg (g 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 96 (by decide) (by decide) (by decide)), if_neg (g 24 88 (by decide) (by decide) (by decide)), if_neg (g 24 80 (by decide) (by decide) (by decide)), if_neg (g 24 72 (by decide) (by decide) (by decide)), if_neg (g 24 64 (by decide) (by decide) (by decide)), if_neg (g 24 56 (by decide) (by decide) (by decide)), if_neg (g 24 48 (by decide) (by decide) (by decide)), if_neg (g 24 40 (by decide) (by decide) (by decide)), if_neg (g 24 32 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 96 (by decide) (by decide) (by decide)), if_neg (g 32 88 (by decide) (by decide) (by decide)), if_neg (g 32 80 (by decide) (by decide) (by decide)), if_neg (g 32 72 (by decide) (by decide) (by decide)), if_neg (g 32 64 (by decide) (by decide) (by decide)), if_neg (g 32 56 (by decide) (by decide) (by decide)), if_neg (g 32 48 (by decide) (by decide) (by decide)), if_neg (g 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 96 (by decide) (by decide) (by decide)), if_neg (g 40 88 (by decide) (by decide) (by decide)), if_neg (g 40 80 (by decide) (by decide) (by decide)), if_neg (g 40 72 (by decide) (by decide) (by decide)), if_neg (g 40 64 (by decide) (by decide) (by decide)), if_neg (g 40 56 (by decide) (by decide) (by decide)), if_neg (g 40 48 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 96 (by decide) (by decide) (by decide)), if_neg (g 48 88 (by decide) (by decide) (by decide)), if_neg (g 48 80 (by decide) (by decide) (by decide)), if_neg (g 48 72 (by decide) (by decide) (by decide)), if_neg (g 48 64 (by decide) (by decide) (by decide)), if_neg (g 48 56 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 96 (by decide) (by decide) (by decide)), if_neg (g 56 88 (by decide) (by decide) (by decide)), if_neg (g 56 80 (by decide) (by decide) (by decide)), if_neg (g 56 72 (by decide) (by decide) (by decide)), if_neg (g 56 64 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 96 (by decide) (by decide) (by decide)), if_neg (g 64 88 (by decide) (by decide) (by decide)), if_neg (g 64 80 (by decide) (by decide) (by decide)), if_neg (g 64 72 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 96 (by decide) (by decide) (by decide)), if_neg (g 72 88 (by decide) (by decide) (by decide)), if_neg (g 72 80 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 96 (by decide) (by decide) (by decide)), if_neg (g 80 88 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 96 (by decide) (by decide) (by decide)), if_pos rfl]
      · show s1.getMem _ = _; rw [m1, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_pos rfl]
  have hE2 : CodeAt emuSignImage (ad NAT_B_ms_search 25) (bS 18 6) := by
    have h := CodeAt.sub codeAt_NAT_SG_ms_search 6 6 (by decide +kernel)
    rw [show (NAT_CODE_SG_ms_search.drop 6).take 6 = bS 18 6 from by decide +kernel,
      show NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 6) = ad NAT_B_ms_search 25 from by decide] at h; exact h
  have hZ1 : CodeAt emuSignImage (ad NAT_B_ms_search 31) (bS 24 3) := by
    have h := CodeAt.sub codeAt_NAT_SG_ms_search 12 3 (by decide +kernel)
    rw [show (NAT_CODE_SG_ms_search.drop 12).take 3 = bS 24 3 from by decide +kernel,
      show NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 12) = ad NAT_B_ms_search 31 from by decide] at h; exact h
  have hZ2 : CodeAt emuSignImage (ad NAT_B_ms_search 34) (bS 27 2) := by
    have h := CodeAt.sub codeAt_NAT_SG_ms_search 15 2 (by decide +kernel)
    rw [show (NAT_CODE_SG_ms_search.drop 15).take 2 = bS 27 2 from by decide +kernel,
      show NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 15) = ad NAT_B_ms_search 34 from by decide] at h; exact h
  have hZ3 : CodeAt emuSignImage (ad NAT_B_ms_search 36) (bS 24 3) := by
    have h := CodeAt.sub codeAt_NAT_SG_ms_search 17 3 (by decide +kernel)
    rw [show (NAT_CODE_SG_ms_search.drop 17).take 3 = bS 24 3 from by decide +kernel,
      show NAT_PC_SG_ms_search + BitVec.ofNat 64 (4 * 17) = ad NAT_B_ms_search 36 from by decide] at h; exact h
  obtain ⟨t, ht⟩ := entryR_sg searchAt_nat hE2 hZ1 hZ2 hZ3 hT P h1 ((tr .x2 (by decide)).trans x2)
    (g9.trans (r1 _ (by decide) (by decide))) (g18.trans (r1 _ (by decide) (by decide))) (g19.trans (r1 _ (by decide) (by decide))) o1 sv
  exact ⟨t, 20 + 3236363, le_rfl, ht⟩

theorem leave_nat : Leave emuSignImage NAT_B_ms_search 17 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
  have r1 := symRun_safe_reloc kXs_nat rfl (CodeAt.sub codeAt_NAT_SG_ms_search 302 2 (by decide +kernel)) s (hpc.trans (by decide)) (by trivial)
  set u := kXs_nat.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = s.getReg .x2 := ur .x2 (by decide)
  have u5 : u.getReg .x5 = s.getReg .x2 + 144#64 := by
    rw [hu, SymState.toState_getReg]; simp [kXs_nat.res, RegFile.get, E.eval, BinOp.eval]
  have up : u.pc = NAT_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [kXs_nat.res, E.eval]; rfl
  have r2 := symRun_safe_reloc kXr rfl (CodeAt.sub codeAt_NAT_restore 0 14 (by decide)) u up (by
    simp only [Result.obligsSafe, kXr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption)
  set v := kXr.res.st.toState u _ with hv
  have vr : RegsPreserved [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = NAT_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kXr.res, E.eval])
  have r3 := SafeSteps.of_ret codeAt_NAT_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (s.getReg .x2 + BitVec.ofNat 64 o) := by
    intro r o h; rw [h, u2, um]
  have g1 : v.getReg .x1 = s.getMem (s.getReg .x2) := by
    have h := ld .x1 0 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
    rwa [BitVec.add_zero] at h
  have g8 : v.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) := ld _ 8 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) := ld _ 16 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) := ld _ 24 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) := ld _ 32 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) := ld _ 40 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) := ld _ 48 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) := ld _ 56 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) := ld _ 64 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) := ld _ 72 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) := ld _ 80 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) := ld _ 88 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) := ld _ 96 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = s.getReg .x2 + 144#64 := by
    rw [← u5, hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s17 : SafeSteps emuSignImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, s17, ?_, fun r hr => ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _; rw [g1]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]
  · simp only [MachineState.getReg_setPC, MachineState.getMem_setPC]
    exact ⟨g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g2, fun a => (vm a).trans (um a)⟩

/-- Top-tree (`l = 3`) native `ms_search` on `emuSignImage`! -/
theorem ms_spec_nat : MsSpec3 emuSignImage NAT_PC_SG_ms_search :=
  MsSpecC.spec3 (MsSpecCSafe.toMsSpecC
    (ms_core (fk := id) (cl := callerClob) srAt_nat frameIn_nat (frameOut_of srAt_nat leave_nat)
      (by decide) (batch_all srAt_nat (by decide)) pos40))

/-! ### Tightened offer-search interfaces on `emuSignImage` (`PC_NAT := 70`) -/

def PC_NAT : Nat := 70

def MsUSpecNat : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word),
    s.pc = NAT_PC_SG_ms_search → s.getReg .x3 = 0x1000#64 → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 l ≤ MS_STATE →
    (∀ i, tip0 l ≤ i → i < 2 * tip0 l → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2) →
    StackMS s 192 → UopsAt s → s.getMem SG_CB_REGS = 0#64 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun emuSignImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC_NAT * mTop l + (mTop l + (htShape l).hard)) (fun u r cst =>
      Ret s u callerClob ((0xe08208, 0xe08320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc l + PC_NAT * mTop l) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

def MsUFSpecNat : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word),
    s.pc = NAT_PC_SG_ms_search → s.getReg .x3 = 0x1000#64 → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 u ≤ MS_STATE →
    (∀ i, tip0 u ≤ i → i < 2 * tip0 u → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2) →
    StackMS s 192 → UopsAt s → s.getMem SG_CB_REGS = 0#64 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun emuSignImage s (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (msCyc 4 + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard)) (fun t r cst =>
      Ret s t callerClob ((0xe08208, 0xe08320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc 4 + PC_NAT * mTop 4) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! ### `FoldAt`, `runFold*`, `foldBuf`, `foldOk` on `emuSignImage` -/

theorem foldAt_nat : FoldAt emuSignImage NAT_PC_run_fold NAT_PC_run_chain :=
  ⟨codeAt_NAT_run_fold, rfl, codeAt_NAT_run_chain⟩

theorem runFoldLow_nat : RunFoldLow emuSignImage NAT_PC_run_fold :=
  runFoldLow_of foldAt_nat

theorem runFoldHigh_nat : RunFoldHigh emuSignImage NAT_PC_run_fold :=
  runFoldHigh_of foldAt_nat

/-! ### `poly_at` on `emuSignImage` (`NAT_PC_poly_at`) -/

shrincs_block natPaEpi := symRun {} ((NAT_CODE_poly_at.drop 14).take 2) 0x1000#64 4
shrincs_block natPaRest := symRun {} ((CODE_restore.drop 10).take 4) 0x1000#64 10

theorem polyAt_nat (s : MachineState) (hpc : s.pc = NAT_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32) (hsafe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI ≤ (s.getReg .x2).toNat - 32)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 540 ∧ cyc ≤ 760 ∧ Steps emuSignImage s k cyc t ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hsp8, hspLo, hspHi⟩ := hsp
  set F := (s.getReg .x2).toNat - 32 with hFdef
  have hF8 : F % 8 = 0 := by omega
  have hsp_sub : s.getReg .x2 + signExtend12 0xfe0#12 = BitVec.ofNat 64 F := by
    rw [show signExtend12 0xfe0#12 = BitVec.ofNat 64 (2 ^ 64 - 32) from by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
  obtain ⟨s1, st1, p1, x2_1, r1, sl1, ou1⟩ :=
    pro_spec_nat (CodeAt.sub codeAt_NAT_poly_at 0 2 (by decide)) 10 (by decide) 0xfe0#12 0x1ffb2c#21
      ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F hsp_sub hF8 (by omega)
      (fun i h1 h2 => by
        unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hsafe with hlo | hhi
        · left; unfold VM_LO at *; omega
        · right; unfold VM_HI at *; omega)
  have hm_out1 : MemEqOutside [stk s 32] s s1 := by simpa only [stk, hFdef, Nat.sub_add_cancel (by omega : 32 ≤ (s.getReg .x2).toNat)] using SgSave.save_out (by omega) ou1 32 (by decide)
  have ha_lo : a.toNat + 300 ≤ F := by
    have : a.toNat ≤ 0x4700 := by rcases ha with rfl | rfl | rfl <;> decide
    omega
  have hk : ∀ o, o < 300 → s1.getMem (a + BitVec.ofNat 64 o) = s.getMem (a + BitVec.ofNat 64 o) := fun o ho =>
    hm_out1 _ (fun r hr => by
      rw [List.mem_singleton.1 hr]; left; simp only [stk]
      rw [FieldRun.add_nat (by omega)]; omega)
  have hcs1 : CoefAt s1 a cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
    have hlen := hcs.len
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [hk _ (by omega), h0]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1]
    · rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2],
    by rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, hk 288 (by omega)]; exact hcs.last⟩
  have hA : CodeAt emuSignImage (NAT_PC_poly_at + 8#64) paInitC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 2 6 (by decide)
    rw [show (NAT_CODE_poly_at.drop 2).take 6 = paInitC from by decide] at h; exact h
  have hB : CodeAt emuSignImage ((NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 6)) paLoadC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 8 3 (by decide)
    rw [show (NAT_CODE_poly_at.drop 8).take 3 = paLoadC from by decide,
        show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 8) = (NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 6) from by decide] at h; exact h
  have hJ : CallAt emuSignImage ((NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 9)) NAT_PC_mulmod := by
    refine ⟨0x46c000ef#32, 0x46c#21, ?_, rfl, by decide⟩
    have h := CodeAt.sub codeAt_NAT_poly_at 11 1 (by decide)
    rw [show (NAT_CODE_poly_at.drop 11).take 1 = [0x46c000ef#32] from by decide, show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 11) = (NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 9) from by decide] at h; exact h
  have hC : CodeAt emuSignImage ((NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 10)) paStepC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 12 2 (by decide)
    rw [show (NAT_CODE_poly_at.drop 12).take 2 = paStepC from by decide,
        show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 12) = (NAT_PC_poly_at + 8#64) + BitVec.ofNat 64 (4 * 10) from by decide] at h; exact h
  obtain ⟨s2, st2, p2, r2, m2, hn2⟩ :=
    FieldRun.pa_body_gen codeAt_NAT_mulmod hA hB hJ hC (by decide) s1 p1 x a cs hx ha hcs1
      ((r1 .x10 (by decide) (by decide)).trans ha0) ((r1 .x11 (by decide) (by decide)).trans ha1)
  have st3 := symRun_reloc natPaEpi rfl (CodeAt.sub codeAt_NAT_poly_at 14 2 (by decide)) s2 (p2.trans (by decide)) trivial
  set s3 := natPaEpi.res.st.toState s2 _ with hs3
  have p3 : s3.pc = NAT_PC_restore + BitVec.ofNat 64 (4 * 10) := by rw [hs3, SymState.toState_pc]; dsimp only [natPaEpi.res, E.eval]; decide
  have r3 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved rfl s2 _
  have m3 : ∀ w, s3.getMem w = s2.getMem w := SymState.memEq_of_nil rfl s2 _
  have sp3 : s3.getReg .x2 = BitVec.ofNat 64 F := (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans x2_1)
  have x5_3 : s3.getReg .x5 = s.getReg .x2 := by
    rw [hs3, SymState.toState_getReg]; simp only [natPaEpi.res, RegFile.get, E.eval, BinOp.eval, r2 .x2 (by decide), x2_1]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
  have avF : ∀ o, o % 8 = 0 → o < 32 → accessValid (BitVec.ofNat 64 F + BitVec.ofNat 64 o) 8 = true := fun o ho hlt => by
    rw [bv_ofNat_add]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have st4 := symRun_reloc natPaRest rfl (CodeAt.sub codeAt_NAT_restore 10 4 (by decide)) s3 p3 (by
    simp only [Result.obligs, natPaRest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, sp3]
    exact ⟨by simpa using avF 0 (by decide) (by decide), avF 8 (by decide) (by decide), avF 16 (by decide) (by decide)⟩)
  set s4 := natPaRest.res.st.toState s3 _ with hs4
  have p4 : s4.pc = NAT_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hs4, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [natPaRest.res, E.eval])
  have r4 : RegsPreserved [.x1, .x2, .x8, .x9] s3 s4 := SymState.regsPreserved rfl s3 _
  have m4 : ∀ w, s4.getMem w = s3.getMem w := SymState.memEq_of_nil rfl s3 _
  have st5 := Steps.of_ret codeAt_NAT_restore 14 rfl s4 p4
  set s5 := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  have ldF : ∀ (i o : Nat), 10 ≤ i → i < 13 → o = 96 - 8 * i → s3.getMem (BitVec.ofNat 64 F + BitVec.ofNat 64 o) = s.getReg (SgSave.saveReg i) := by
    intro i o hi1 hi2 ho; rw [bv_ofNat_add, m3, m2]; exact SgSave.slot_at sl1 i o hi1 hi2 ho
  have g1 : s4.getReg .x1 = s.getReg .x1 := by
    have h := ldF 12 0 (by decide) (by decide) rfl
    rw [BitVec.add_zero] at h
    rw [hs4, SymState.toState_getReg]; simp only [natPaRest.res, RegFile.get, E.eval, BinOp.eval, sp3, BitVec.add_zero]; exact h
  have g8 : s4.getReg .x8 = s.getReg .x8 := by
    rw [hs4, SymState.toState_getReg]; simp only [natPaRest.res, RegFile.get, E.eval, BinOp.eval, sp3]; exact ldF 11 8 (by decide) (by decide) rfl
  have g9 : s4.getReg .x9 = s.getReg .x9 := by
    rw [hs4, SymState.toState_getReg]; simp only [natPaRest.res, RegFile.get, E.eval, BinOp.eval, sp3]; exact ldF 10 16 (by decide) (by decide) rfl
  have g2 : s4.getReg .x2 = s.getReg .x2 := by
    rw [hs4, SymState.toState_getReg]; simp only [natPaRest.res, RegFile.get, E.eval, BinOp.eval, x5_3]
  have hlen := hcs.len
  refine ⟨s5, _, _, by simp only [natPaEpi.res, natPaRest.res]; omega, by simp only [natPaEpi.res, natPaRest.res]; omega,
    (((st1.toSteps.trans st2).trans st3).trans st4).trans st5, ?_, ?_, ?_, ?_⟩
  · refine FieldRun.nodeRegs_nat (polyAt_lt x cs) ?_
    exact ⟨by change s4.getReg .x10 = _; rw [r4 .x10 (by decide), r3 .x10 (by decide)]; exact hn2.1,
           by change s4.getReg .x11 = _; rw [r4 .x11 (by decide), r3 .x11 (by decide)]; exact hn2.2.1,
           by change s4.getReg .x12 = _; rw [r4 .x12 (by decide), r3 .x12 (by decide)]; exact hn2.2.2⟩
  · change s4.getReg .x1 &&& ~~~1#64 = _; rw [g1]
  · intro r hr
    change s4.getReg r = s.getReg r
    by_cases h1 : r = .x1; · subst h1; exact g1
    by_cases h2 : r = .x2; · subst h2; exact g2
    by_cases h8 : r = .x8; · subst h8; exact g8
    by_cases h9 : r = .x9; · subst h9; exact g9
    rw [r4 r (by revert h1 h2 h8 h9; cases r <;> decide),
        r3 r (by revert hr; cases r <;> decide),
        r2 r (by revert hr h8 h9; cases r <;> decide),
        r1 r h2 (by revert hr; cases r <;> decide)]
  · intro w hw; change s4.getMem w = s.getMem w; rw [m4, m3, m2]; exact hm_out1 w hw

end ShrincsGolfCandidate.S2769.Machine.SgNat
